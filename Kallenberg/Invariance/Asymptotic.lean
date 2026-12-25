/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Groups
public import Kallenberg.Kernel.Disintegration
public import Kallenberg.Measure.Localized
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.Real
public import Kallenberg.Internal.Measure.AsymptoticInvariance

/-! # Asymptotic and local invariance

[kallenberg2021], 3.17 to 3.19. -/

@[expose] public section

open scoped Classical ENNReal NNReal Topology MeasureTheory
open Set Filter Function
open MeasureTheory ProbabilityTheory
open ProbabilityTheory.Kernel

set_option linter.unusedSectionVars false

namespace MeasureTheory.Measure

/-- Uniform boundedness of a family of measures on an additive measurable group, used for the
asymptotic-invariance notions preceding [kallenberg2021], Lemma 3.17. -/
def IsUniformlyBounded {A ι : Type*} [MeasurableSpace A] (μ : ι → Measure A) : Prop :=
  ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, μ i Set.univ ≤ C

/-- Asymptotic invariance along a filter, for a uniformly bounded family of measures on an
additive group. This general form is also used for the dilations in [kallenberg2021],
Theorem 3.19 and later for sequences on compact tori in Chapter 27. -/
def IsAsymptoticallyInvariant {A ι : Type*} [AddGroup A] [MeasurableSpace A]
    [MeasurableAdd₂ A] (μ : ι → Measure A) (l : Filter ι) : Prop :=
  IsUniformlyBounded μ ∧ ∀ x : A,
    Tendsto (fun i ↦ etvDist (μ i) (μ i ∗ Measure.dirac x)) l (𝓝 0)

/-- Weak asymptotic invariance along a filter: convolving with every finite measure absolutely
continuous with respect to the supplied Haar measure gives an asymptotically invariant family.
This is the measurable-additive-group form of the notion before [kallenberg2021], Lemma 3.18. -/
def IsWeaklyAsymptoticallyInvariant {A ι : Type*} [AddGroup A] [MeasurableSpace A]
    [MeasurableAdd₂ A] (lam : Measure A) (μ : ι → Measure A) (l : Filter ι) : Prop :=
  IsUniformlyBounded μ ∧ ∀ ν : Measure A, IsFiniteMeasure ν → ν ≪ lam →
    IsAsymptoticallyInvariant (fun i ↦ μ i ∗ ν) l

/-- Strict local invariance of a finite measure on a finite-dimensional Euclidean space:
its dilates are asymptotically invariant as the scale tends to infinity, as in
[kallenberg2021], Theorem 3.19. -/
def IsStrictlyLocallyInvariant {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsAsymptoticallyInvariant (fun t : ℝ ↦ μ.map (t • ·)) atTop

/-- Local invariance of a finite measure on Euclidean space: its dilates are weakly
asymptotically invariant with respect to Lebesgue measure, as in [kallenberg2021],
Theorem 3.19. -/
def IsLocallyInvariant {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsWeaklyAsymptoticallyInvariant volume (fun t : ℝ ↦ μ.map (t • ·)) atTop

/-- The half-open coordinate cube used in the integral criterion of [kallenberg2021],
Lemma 3.18 (ii). -/
def _root_.Kallenberg.euclideanCube {d : ℕ} (h : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ico 0 h}

/-- The point indexed by an integer grid in the discrete form of [kallenberg2021],
Lemma 3.18 (ii). -/
noncomputable def _root_.Kallenberg.euclideanGridPoint {d : ℕ} (h : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, EuclideanSpace.single i (h * (z i : ℝ))

example {A ι : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A] (l : Filter ι) :
    IsAsymptoticallyInvariant (fun _ : ι ↦ (0 : Measure A)) l := by
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun x ↦ ?_⟩
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))

example : Kallenberg.euclideanCube (d := 1) 0 = ∅ := by
  ext x
  simp [Kallenberg.euclideanCube]

example {d : ℕ} (z : Fin d → ℤ) : Kallenberg.euclideanGridPoint 0 z = 0 := by
  ext i
  simp [Kallenberg.euclideanGridPoint]

example {A ι : Type*} [MeasurableSpace A] :
    IsUniformlyBounded (fun _ : ι ↦ (0 : Measure A)) := ⟨0, by simp, fun _ ↦ by simp⟩

example {A ι : Type*} [AddGroup A] [MeasurableSpace A] [MeasurableAdd₂ A]
    (lam : Measure A) (l : Filter ι) :
    IsWeaklyAsymptoticallyInvariant lam (fun _ : ι ↦ (0 : Measure A)) l := by
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun ν _ _ ↦ ?_⟩
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun x ↦ ?_⟩
  simp only [Measure.zero_conv, etvDist_self]
  simpa using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))

example {d : ℕ} : IsStrictlyLocallyInvariant (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun x ↦ ?_⟩
  simp only [Measure.map_zero, Measure.zero_conv, etvDist_self]
  simp

example {d : ℕ} : IsLocallyInvariant (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun ν _ _ ↦ ?_⟩
  refine ⟨⟨0, by simp, fun _ ↦ by simp⟩, fun x ↦ ?_⟩
  simp only [Measure.map_zero, Measure.zero_conv, etvDist_self]
  simp

end MeasureTheory.Measure

namespace Kallenberg

open MeasureTheory.Measure

section AsymptoticInvariance

variable {d : ℕ}

/-- [kallenberg2021], Lemma 3.17 (i): asymptotic translation invariance is uniform on every
bounded set of translations. -/
theorem _root_.MeasureTheory.Measure.IsAsymptoticallyInvariant.exists_forall_ge_etvDist_conv_dirac_lt_of_norm_le
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : IsAsymptoticallyInvariant μ atTop) :
    ∀ (R : ℝ≥0) (ε : ℝ≥0∞), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ R →
        etvDist (μ n) (μ n ∗ Measure.dirac x) < ε := by
  intro R ε hε
  obtain ⟨⟨C, hC, hCle⟩, hinv⟩ := hμ
  have : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hCle n).trans_lt hC⟩
  have hB0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hBtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hKtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 2)) ≠ ∞ :=
    measure_ball_lt_top.ne
  have : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 2))) :=
    isFiniteMeasure_restrict.2 hKtop
  have hI := Kallenberg.Internal.Measure.tendsto_lintegral_zero_of_le_const
    (ρ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((R : ℝ) + 2)))
    (F := fun n y ↦ etvDist (μ n) (μ n ∗ Measure.dirac y)) (C := 2 * C)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC.ne)
    (fun n y ↦ (Kallenberg.Internal.Measure.etvDist_conv_dirac_le (μ n) y).trans
      (by gcongr; exact hCle n)) hinv
  have h6 := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.const_mul hI (Or.inr (ENNReal.inv_ne_top.2 hB0)))
    (Or.inr (ENNReal.ofNat_ne_top (n := 6)))
  rw [mul_zero, mul_zero] at h6
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h6).2 ε hε)
  refine ⟨N, fun n hn x hx ↦ lt_of_le_of_lt ?_ (hN n hn)⟩
  refine Kallenberg.Internal.Measure.etvDist_conv_dirac_le_lintegral (μ n) volume
    (B := Metric.ball 0 1) (K := Metric.ball 0 ((R : ℝ) + 2)) measurableSet_ball hB0 hBtop
    (Metric.ball_subset_ball (by linarith [R.coe_nonneg])) x ?_
  intro y hy
  rw [Metric.mem_ball, dist_zero_right] at hy ⊢
  have := norm_add_le y (-x)
  rw [norm_neg] at this
  linarith

/-- [kallenberg2021], Lemma 3.17 (ii): asymptotically invariant measures are unchanged in the
limit by convolution with a probability measure. -/
theorem _root_.MeasureTheory.Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : IsAsymptoticallyInvariant μ atTop)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    Tendsto (fun n ↦ etvDist (μ n) (μ n ∗ ν)) atTop (𝓝 0) := by
  obtain ⟨⟨C, hC, hCle⟩, hinv⟩ := hμ
  have : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hCle n).trans_lt hC⟩
  exact Kallenberg.Internal.Measure.tendsto_etvDist_conv_of_tendsto μ hC.ne hCle hinv ν

/-- [kallenberg2021], Lemma 3.17 (iii): the total masses of the Lebesgue-singular components
tend to zero. -/
theorem _root_.MeasureTheory.Measure.IsAsymptoticallyInvariant.tendsto_singularPart_univ (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : IsAsymptoticallyInvariant μ atTop) :
    Tendsto (fun n ↦ (μ n).singularPart volume Set.univ) atTop (𝓝 0) := by
  have hμ' := hμ
  obtain ⟨⟨C, hC, hCle⟩, -⟩ := hμ'
  have : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hCle n).trans_lt hC⟩
  have hB0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume _ one_pos).ne'
  have hBtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ :=
    measure_ball_lt_top.ne
  have := cond_isProbabilityMeasure_of_finite hB0 hBtop
  have h2 := MeasureTheory.Measure.IsAsymptoticallyInvariant.tendsto_etvDist_conv μ hμ
    (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ zero_le)
    fun n ↦ ?_
  exact Kallenberg.Internal.Measure.singularPart_univ_le_etvDist
    (Kallenberg.Internal.Measure.conv_absolutelyContinuous cond_absolutelyContinuous)

/-- The real-valued coordinate-cube increment appearing in [kallenberg2021], Lemma 3.18 (ii).
Uniform boundedness makes both displayed measures finite, so the `Measure.real` conversion has
no infinite-measure junk value on the intended domain. -/
def cubeIncrement (μ : Measure (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  μ.real ((fun y ↦ x + y) '' euclideanCube h) -
    μ.real ((fun y ↦ x + EuclideanSpace.single i h + y) '' euclideanCube h)

/-- [kallenberg2021], Lemma 3.18, equivalence of (i) and (ii). The half-open cube fixes the
grid-boundary convention. -/
theorem _root_.MeasureTheory.Measure.isWeaklyAsymptoticallyInvariant_iff_tendsto_lintegral_abs_cubeIncrement
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hbound : IsUniformlyBounded μ) :
    IsWeaklyAsymptoticallyInvariant volume μ atTop ↔
      (∀ (h : ℝ), 0 < h → ∀ i : Fin d, Tendsto
        (fun n ↦ ∫⁻ x, ENNReal.ofReal (|cubeIncrement (μ n) h i x|) ∂volume) atTop (𝓝 0)) := by
  have hb := hbound
  obtain ⟨C, hC, hle⟩ := hb
  refine Iff.trans ?_ (Kallenberg.Internal.Measure.forall_tendsto_conv_dirac_iff_cube μ hC.ne hle)
  constructor
  · intro hw ν hν hac x
    exact (hw.2 ν hν hac).2 x
  · intro h
    refine ⟨hbound, fun ν hν hac ↦ ?_⟩
    have := hν
    refine ⟨⟨C * ν univ, ENNReal.mul_lt_top hC (measure_lt_top _ _), fun n ↦ ?_⟩, h ν hν hac⟩
    show (μ n ∗ ν) univ ≤ C * ν univ
    have : IsFiniteMeasure (μ n) := ⟨(hle n).trans_lt hC⟩
    rw [Kallenberg.Internal.Measure.conv_univ_eq_mul]
    exact mul_le_mul_of_nonneg_right (hle n) zero_le

/-- [kallenberg2021], Lemma 3.18, equivalence of (ii) and (iii): the probability-density
convolution criterion is equivalent to the coordinate-cube criterion. -/
theorem tendsto_etvDist_conv_iff_tendsto_lintegral_abs_cubeIncrement (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hbound : IsUniformlyBounded μ) :
    (∀ (ν ν' : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν → IsProbabilityMeasure ν' → ν ≪ volume → ν' ≪ volume →
      Tendsto (fun n ↦ etvDist (μ n ∗ ν) (μ n ∗ ν')) atTop (𝓝 0)) ↔
      (∀ (h : ℝ), 0 < h → ∀ i : Fin d, Tendsto
        (fun n ↦ ∫⁻ x, ENNReal.ofReal (|cubeIncrement (μ n) h i x|) ∂volume) atTop (𝓝 0)) := by
  obtain ⟨C, hC, hle⟩ := hbound
  exact (Kallenberg.Internal.Measure.forall_tendsto_conv_dirac_iff_forall_tendsto_conv volume μ
    hC.ne hle).symm.trans (Kallenberg.Internal.Measure.forall_tendsto_conv_dirac_iff_cube μ
      hC.ne hle)

/-- [kallenberg2021], Lemma 3.18, final assertion: in the cube criterion it suffices to use
negative powers of two and to replace Lebesgue integration by summation over the integer grid. -/
theorem tendsto_lintegral_abs_cubeIncrement_iff_tendsto_tsum_dyadic_grid
    (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))) (hbound : IsUniformlyBounded μ) :
    (∀ (h : ℝ), 0 < h → ∀ i : Fin d, Tendsto
      (fun n ↦ ∫⁻ x, ENNReal.ofReal (|cubeIncrement (μ n) h i x|) ∂volume) atTop (𝓝 0)) ↔
    (∀ k : ℕ, ∀ i : Fin d, Tendsto
      (fun n ↦ (∑' z : (Fin d → ℤ), ENNReal.ofReal (abs
        (cubeIncrement (μ n) ((2 : ℝ) ^ (-(k : ℤ))) i
          (euclideanGridPoint ((2 : ℝ) ^ (-(k : ℤ))) z)))))
      atTop (𝓝 0)) := by
  obtain ⟨C, hC, hle⟩ := hbound
  exact ⟨Kallenberg.Internal.Measure.tendsto_grid_of_cube μ hC.ne hle,
    Kallenberg.Internal.Measure.tendsto_cube_of_grid μ hC.ne hle⟩

/-- [kallenberg2021], Theorem 3.19 (i), finite-measure special case: strict local invariance is
equivalent to absolute continuity with respect to Lebesgue measure. -/
theorem _root_.MeasureTheory.Measure.isStrictlyLocallyInvariant_iff_absolutelyContinuous
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsStrictlyLocallyInvariant μ ↔ μ ≪ volume := by
  constructor
  · intro h
    obtain ⟨⟨C, hC, hCle⟩, hinv⟩ := h
    have hB0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume _ one_pos).ne'
    have hBtop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ∞ :=
      measure_ball_lt_top.ne
    have := cond_isProbabilityMeasure_of_finite hB0 hBtop
    have h2 := Kallenberg.Internal.Measure.tendsto_etvDist_conv_of_tendsto
      (fun n : ℕ ↦ μ.map (((n : ℝ)) • ·)) hC.ne (fun n ↦ hCle n)
      (fun x ↦ (hinv x).comp tendsto_natCast_atTop_atTop)
      (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ le_antisymm ?_ zero_le
    refine ge_of_tendsto h2 (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have ht : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hS : MeasurableSet ((fun y ↦ ((n : ℝ))⁻¹ • y) ⁻¹' A) := measurable_const_smul _ hA
    have hS0 : volume ((fun y ↦ ((n : ℝ))⁻¹ • y) ⁻¹' A) = 0 := by
      rw [Measure.addHaar_preimage_smul volume (inv_ne_zero ht), hA0, mul_zero]
    have hmS : μ.map (((n : ℝ)) • ·) ((fun y ↦ ((n : ℝ))⁻¹ • y) ⁻¹' A) = μ A := by
      rw [Measure.map_apply (measurable_const_smul _) hS]
      congr 1
      ext z
      simp [smul_smul, inv_mul_cancel₀ ht]
    calc μ A = μ.map (((n : ℝ)) • ·) ((fun y ↦ ((n : ℝ))⁻¹ • y) ⁻¹' A) := hmS.symm
      _ ≤ (μ.map (((n : ℝ)) • ·) ∗
            ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))
              ((fun y ↦ ((n : ℝ))⁻¹ • y) ⁻¹' A) +
            etvDist (μ.map (((n : ℝ)) • ·)) (μ.map (((n : ℝ)) • ·) ∗
              ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
          Kallenberg.Internal.Measure.apply_le_add_etvDist hS
      _ = etvDist (μ.map (((n : ℝ)) • ·)) (μ.map (((n : ℝ)) • ·) ∗
              ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
          rw [Kallenberg.Internal.Measure.conv_absolutelyContinuous cond_absolutelyContinuous
            hS0, zero_add]
  · intro hac
    refine ⟨⟨μ univ, measure_lt_top μ univ, fun t ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [Measure.map_apply (measurable_const_smul t) MeasurableSet.univ, preimage_univ]
    · have hK := Kallenberg.Internal.Measure.tendsto_etvDist_conv_dirac_nhds_zero μ volume hac
      have hx : Tendsto (fun t : ℝ ↦ t⁻¹ • x) atTop (𝓝 0) := by
        simpa using ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0)).smul_const
          x)
      have h2 := ENNReal.Tendsto.const_mul (hK.comp hx) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ ↦ zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact Kallenberg.Internal.Measure.etvDist_map_smul_conv_dirac_le μ ht.ne' x

/-- [kallenberg2021], Theorem 3.19 (ii), finite-measure special case: local invariance passes to
absolutely continuous finite measures. -/
theorem _root_.MeasureTheory.Measure.IsLocallyInvariant.of_absolutelyContinuous (μ μ' : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (hμ' : μ' ≪ μ) :
    IsLocallyInvariant μ → IsLocallyInvariant μ' := by
  intro hloc
  obtain ⟨-, hloc⟩ := hloc
  refine ⟨⟨μ' univ, measure_lt_top μ' univ, fun t ↦ ?_⟩, fun ν hνf hνac ↦ ?_⟩
  · rw [Measure.map_apply (measurable_const_smul t) MeasurableSet.univ, preimage_univ]
  · have := hνf
    refine ⟨⟨μ' univ * ν univ, ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _),
      fun t ↦ ?_⟩, fun x ↦ ?_⟩
    · rw [Kallenberg.Internal.Measure.conv_univ_eq_mul,
        Measure.map_apply (measurable_const_smul t) MeasurableSet.univ, preimage_univ]
    · exact Kallenberg.Internal.Measure.tendsto_etvDist_dilate_conv_of_absolutelyContinuous
        volume μ μ' hμ' (fun ν' hν'f hν'ac x' ↦ (hloc ν' hν'f hν'ac).2 x') ν hνac x

end AsymptoticInvariance

example {d : ℕ} (h : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    cubeIncrement (0 : Measure (EuclideanSpace ℝ (Fin d))) h i x = 0 := by
  simp [cubeIncrement]

end Kallenberg
