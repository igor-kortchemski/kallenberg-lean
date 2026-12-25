/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results for `Kallenberg.Invariance.Asymptotic`

The general total-variation and convolution estimates are in
`Kallenberg.Internal.Measure.TotalVariation`; this module holds the Euclidean cube lemmas behind
[kallenberg2021], Lemma 3.18, and the grid lemmas for its dyadic clause. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace Kallenberg.Internal.Measure

section Cube

variable {d : ℕ}

/-- `single i h = h • single i 1` in Euclidean space. -/
theorem euclideanSingle_eq_smul (i : Fin d) (h : ℝ) :
    EuclideanSpace.single i h = h • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single]

/-- Coordinate-projection measure preservation for Euclidean space. -/
theorem measurePreserving_ofLp_euclidean :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) volume volume :=
  PiLp.volume_preserving_ofLp _

/-- The half-open coordinate cube `[0, h)^d` is measurable. -/
theorem measurableSet_euclideanCube (h : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h} := by
  have : {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h} =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' (univ.pi fun _ ↦ Ico 0 h) := by
    ext x
    simp
  rw [this]
  exact measurePreserving_ofLp_euclidean.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

/-- Lebesgue measure of the reflected cube `-[0, h)^d`. -/
theorem volume_neg_euclideanCube {h : ℝ} (_hh : 0 ≤ h) :
    volume (Neg.neg ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h}) =
      ENNReal.ofReal h ^ d := by
  have hset : (Neg.neg ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h}) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp) ⁻¹' (univ.pi fun _ ↦ Ioc (-h) 0) := by
    ext x
    change (∀ j, (-x) j ∈ Ico 0 h) ↔ x.ofLp ∈ univ.pi fun _ ↦ Ioc (-h) 0
    simp only [Set.mem_pi, mem_univ, true_implies, mem_Ico, mem_Ioc, PiLp.neg_apply]
    exact forall_congr' fun j ↦ ⟨fun h1 ↦ ⟨by linarith [h1.2], by linarith [h1.1]⟩,
      fun h1 ↦ ⟨by linarith [h1.2], by linarith [h1.1]⟩⟩
  rw [hset, measurePreserving_ofLp_euclidean.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).nullMeasurableSet, Real.volume_pi_Ioc]
  simp

/-- Points of the reflected cube `-[0, h)^d` have norm at most `√d h`. -/
theorem norm_lt_of_mem_neg_euclideanCube {h r : ℝ} (hr : 0 < r) (hdr : (d : ℝ) * h ^ 2 < r ^ 2)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Neg.neg ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h}) : ‖z‖ < r := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_lt' hr]
  refine lt_of_le_of_lt ?_ hdr
  have hz' : ∀ j, (-z) j ∈ Ico 0 h := hz
  calc ∑ j, ‖z.ofLp j‖ ^ 2 ≤ ∑ _j : Fin d, h ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hj := hz' j
        simp only [PiLp.neg_apply, mem_Ico] at hj
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hj.1, hj.2]
    _ = d * h ^ 2 := by simp

/-- From the cube criterion of [kallenberg2021], Lemma 3.18 (ii), for one side `h` and one
direction `i`: the smoothed measures `μ_n ∗ λ|₋[0,h)^d` are asymptotically invariant under the
translations by `k h e_i`. -/
theorem tendsto_cube_conv_dirac_nsmul_single (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    (hfin : ∀ n, IsFiniteMeasure (μ n)) {h : ℝ} (hh : 0 < h) (i : Fin d)
    (hii : Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal |(μ n).real ((fun y ↦ x + y) ''
        {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}) -
      (μ n).real ((fun y ↦ x + EuclideanSpace.single i h + y) ''
        {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})| ∂volume) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n ↦ etvDist (μ n ∗ volume.restrict
        (Neg.neg ⁻¹' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}))
      ((μ n ∗ volume.restrict
        (Neg.neg ⁻¹' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})) ∗
        Measure.dirac (k • EuclideanSpace.single i h))) atTop (𝓝 0) := by
  set C : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ j, z j ∈ Ico 0 h} with hCdef
  have hCm : MeasurableSet C := measurableSet_euclideanCube h
  have : IsFiniteMeasure (volume.restrict (Neg.neg ⁻¹' C)) :=
    isFiniteMeasure_restrict.2 (by
      rw [hCdef, volume_neg_euclideanCube hh.le]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hA : ∀ n, IsFiniteMeasure (μ n ∗ volume.restrict (Neg.neg ⁻¹' C)) := fun n ↦ by
    have := hfin n
    infer_instance
  have h1 : Tendsto (fun n ↦ etvDist (μ n ∗ volume.restrict (Neg.neg ⁻¹' C))
      ((μ n ∗ volume.restrict (Neg.neg ⁻¹' C)) ∗ Measure.dirac (-EuclideanSpace.single i h)))
      atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul hii (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have := hfin n
    have hb := etvDist_conv_restrict_neg_le (μ n) volume hCm (EuclideanSpace.single i h)
    simpa only [measureReal_def] using hb
  have h2 := tendsto_etvDist_conv_dirac_neg _ hA h1
  simp only [neg_neg] at h2
  exact tendsto_etvDist_conv_dirac_nsmul _ hA h2 k

/-- The cube criterion of [kallenberg2021], Lemma 3.18 (ii), gives asymptotic invariance of
`μ_n ∗ ν` under the translations by `c e_i`, for every finite `ν ≪ λ`: smoothing by normalized
reflected cubes of side `c / (m + 1)`, which tend to `δ_0` in total variation after
convolution with `ν`. -/
theorem tendsto_conv_dirac_smul_single_one (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0)
    (hii : ∀ h : ℝ, 0 < h → ∀ i : Fin d, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal
      |(μ n).real ((fun y ↦ x + y) '' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}) -
        (μ n).real ((fun y ↦ x + EuclideanSpace.single i h + y) ''
          {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})| ∂volume) atTop (𝓝 0))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (hν : ν ≪ volume) (i : Fin d)
    (c : ℝ) :
    Tendsto (fun n ↦ etvDist (μ n ∗ ν)
      ((μ n ∗ ν) ∗ Measure.dirac (c • EuclideanSpace.single i (1 : ℝ)))) atTop (𝓝 0) := by
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hle n).trans_lt hC0.lt_top⟩
  have hA : ∀ n, IsFiniteMeasure (μ n ∗ ν) := fun n ↦ inferInstance
  suffices hpos : ∀ c : ℝ, 0 < c → Tendsto (fun n ↦ etvDist (μ n ∗ ν)
      ((μ n ∗ ν) ∗ Measure.dirac (c • EuclideanSpace.single i (1 : ℝ)))) atTop (𝓝 0) by
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have := tendsto_etvDist_conv_dirac_neg _ hA (hpos (-c) (neg_pos.2 hc))
      simpa [neg_smul] using this
    · subst hc
      simp
    · exact hpos c hc
  intro c hc
  set hm : ℕ → ℝ := fun m ↦ c / ((m : ℝ) + 1) with hhm
  have hmpos : ∀ m, 0 < hm m := fun m ↦ by simp only [hhm]; positivity
  set K : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ Neg.neg ⁻¹' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 (hm m)} with hK
  have hKvol : ∀ m, volume (K m) = ENNReal.ofReal (hm m) ^ d := fun m ↦
    volume_neg_euclideanCube (hmpos m).le
  have hK0 : ∀ m, volume (K m) ≠ 0 := fun m ↦ by
    rw [hKvol]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 (hmpos m)).ne'
  have hKtop : ∀ m, volume (K m) ≠ ∞ := fun m ↦ by
    rw [hKvol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hKm : ∀ m, MeasurableSet (K m) := fun m ↦
    measurable_neg (measurableSet_euclideanCube (hm m))
  have hVfin : ∀ m, IsFiniteMeasure (volume.restrict (K m)) := fun m ↦
    isFiniteMeasure_restrict.2 (hKtop m)
  set U : ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun m ↦ (volume (K m))⁻¹ • volume.restrict (K m) with hU
  have hUprob : ∀ m, IsProbabilityMeasure (U m) := fun m ↦ by
    constructor
    show ((volume (K m))⁻¹ • volume.restrict (K m)) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hK0 m) (hKtop m)
  -- the normalized cubes act as an approximate identity on `ν`
  have herr0 : Tendsto (fun m ↦ etvDist ν (U m ∗ ν)) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hT := tendsto_etvDist_conv_dirac_nhds_zero ν volume hν
    obtain ⟨r, hr, hrε⟩ := Metric.eventually_nhds_iff.1
      ((ENNReal.tendsto_nhds_zero.1 hT) (ε / 2) (ENNReal.half_pos hε.ne'))
    have h0 : Tendsto hm atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
      simpa [hhm, div_eq_mul_inv] using this
    have hsmall : ∀ᶠ m in atTop, (d : ℝ) * hm m ^ 2 < r ^ 2 := by
      have h3 : Tendsto (fun m ↦ (d : ℝ) * hm m ^ 2) atTop (𝓝 0) := by
        simpa using (h0.pow 2).const_mul (d : ℝ)
      exact h3.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hsmall] with m hm2
    have := hUprob m
    rw [Measure.conv_comm]
    have hae : ∀ᵐ z ∂(U m), z ∈ K m :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (hKm m))
    calc etvDist ν (ν ∗ U m) ≤ 2 * ∫⁻ z, etvDist ν (ν ∗ Measure.dirac z) ∂(U m) :=
          etvDist_conv_le_lintegral ν (U m)
      _ ≤ 2 * ∫⁻ _, ε / 2 ∂(U m) := by
          refine mul_le_mul_of_nonneg_left (lintegral_mono_ae ?_) zero_le
          filter_upwards [hae] with z hz
          exact hrε (by rw [dist_zero_right]; exact norm_lt_of_mem_neg_euclideanCube hr hm2 hz)
      _ = ε := by rw [lintegral_const, measure_univ, mul_one, two_mul, ENNReal.add_halves]
  refine tendsto_etvDist_conv_dirac_of_approx (fun n ↦ μ n ∗ ν) hA _
    (fun m n ↦ μ n ∗ (U m ∗ ν)) (fun m n ↦ by have := hfin n; have := hUprob m; infer_instance)
    (fun m ↦ 2 * (C0 * (2 * etvDist ν (U m ∗ ν)))) ?_ ?_ ?_
  · have h1 := ENNReal.Tendsto.const_mul herr0 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hC0)
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using h3
  · intro m n
    have := hUprob m
    refine (etvDist_conv_conv_le _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hle n) zero_le) zero_le
  · intro m
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hx : c • EuclideanSpace.single i (1 : ℝ) =
        (m + 1) • EuclideanSpace.single i (hm m) := by
      rw [euclideanSingle_eq_smul i (hm m), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      congr 1
      simp only [hhm]
      push_cast
      field_simp
    rw [hx]
    have hT := tendsto_cube_conv_dirac_nsmul_single μ hfin (hmpos m) i (hii _ (hmpos m) i) (m + 1)
    have h1 := ENNReal.Tendsto.const_mul hT (Or.inr (ENNReal.inv_ne_top.2 (hK0 m)))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (measure_ne_top ν univ))
    have h5 := ENNReal.Tendsto.const_mul h4 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simp only [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have := hfin n
    exact etvDist_conv_smul_conv_le (μ n) (volume.restrict (K m)) ν
      (ENNReal.inv_ne_top.2 (hK0 m)) _

/-- [kallenberg2021], Lemma 3.18, the core equivalence between weak asymptotic invariance
(convolutions with all finite `ν ≪ λ` asymptotically invariant) and the cube criterion (ii),
with half-open cubes, for uniformly bounded measures on `ℝ^d`. -/
theorem forall_tendsto_conv_dirac_iff_cube (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0) :
    (∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure ν → ν ≪ volume →
        ∀ x, Tendsto (fun n ↦ etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0)) ↔
      (∀ h : ℝ, 0 < h → ∀ i : Fin d, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal
        |(μ n).real ((fun y ↦ x + y) '' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}) -
          (μ n).real ((fun y ↦ x + EuclideanSpace.single i h + y) ''
            {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})| ∂volume) atTop (𝓝 0)) := by
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hle n).trans_lt hC0.lt_top⟩
  constructor
  · intro hw h hh i
    set C : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ j, z j ∈ Ico 0 h} with hCdef
    have hCm : MeasurableSet C := measurableSet_euclideanCube h
    have hV : IsFiniteMeasure (volume.restrict (Neg.neg ⁻¹' C)) :=
      isFiniteMeasure_restrict.2 (by
        rw [hCdef, volume_neg_euclideanCube hh.le]
        exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hT := hw (volume.restrict (Neg.neg ⁻¹' C)) hV
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (-EuclideanSpace.single i h)
    have h2 := ENNReal.Tendsto.const_mul hT (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have := hfin n
    have hDm := measurable_measure_image_add_left (μ n) hCm
    have hb := lintegral_ofReal_abs_sub_le_etvDist
      (α := μ n ∗ volume.restrict (Neg.neg ⁻¹' C))
      (β := (μ n ∗ volume.restrict (Neg.neg ⁻¹' C)) ∗ Measure.dirac (-EuclideanSpace.single i h))
      (lam := volume) (f := fun w ↦ μ n ((fun b ↦ w + b) '' C))
      (g := fun w ↦ μ n ((fun b ↦ w + EuclideanSpace.single i h + b) '' C))
      hDm (hDm.comp (measurable_add_const _)) (fun _ ↦ measure_ne_top _ _)
      (fun _ ↦ measure_ne_top _ _) (fun s hs ↦ conv_restrict_neg_apply (μ n) volume hCm hs)
      (fun s hs ↦ conv_restrict_neg_conv_dirac_apply (μ n) volume hCm _ hs)
    rw [etvDist_comm ((μ n ∗ volume.restrict (Neg.neg ⁻¹' C)) ∗
      Measure.dirac (-EuclideanSpace.single i h)), ← two_mul] at hb
    simpa only [measureReal_def] using hb
  · intro hii ν hνf hνa x
    have := hνf
    have hA : ∀ n, IsFiniteMeasure (μ n ∗ ν) := fun n ↦ inferInstance
    have hx : x = ∑ i, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at this
      exact this.symm
    rw [hx]
    refine Finset.sum_induction _
      (fun a ↦ Tendsto (fun n ↦ etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac a)) atTop (𝓝 0))
      (fun a b ha hb ↦ tendsto_etvDist_conv_dirac_add _ hA ha hb) ?_
      (fun i _ ↦ tendsto_conv_dirac_smul_single_one μ hC0 hle hii ν hνa i _)
    have h0 : ∀ n, etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac 0) = 0 := fun n ↦ by
      rw [Measure.conv_dirac]
      simp
    simp only [h0]
    exact tendsto_const_nhds

end Cube

section Grid

variable {d : ℕ}

/-- The point `h z` of the grid `h ℤ^d` (same expression as `Kallenberg.euclideanGridPoint`). -/
noncomputable def gridPoint (h : ℝ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, EuclideanSpace.single i (h * (z i : ℝ))

/-- The index `⌊w / h⌋` of the half-open grid cell of side `h` containing `w`. -/
noncomputable def gridIndex (h : ℝ) (w : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun j ↦ ⌊w j / h⌋

/-- Coordinates of a grid point. -/
theorem gridPoint_apply (h : ℝ) (z : Fin d → ℤ) (j : Fin d) : (gridPoint h z) j = h * z j := by
  simp [gridPoint, EuclideanSpace.single, Pi.single_apply]

/-- A grid point is the integer combination `∑ zᵢ • (h eᵢ)`. -/
theorem gridPoint_eq_sum_zsmul (h : ℝ) (z : Fin d → ℤ) :
    gridPoint h z = ∑ i, (z i) • EuclideanSpace.single i h := by
  unfold gridPoint
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, euclideanSingle_eq_smul i h,
    euclideanSingle_eq_smul i (h * _), smul_smul, mul_comm]

/-- Shifting the index by `eᵢ` shifts the grid point by `h eᵢ`. -/
theorem gridPoint_add_single (h : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    gridPoint h (z + Pi.single i 1) = gridPoint h z + EuclideanSpace.single i h := by
  ext j
  rw [PiLp.add_apply, gridPoint_apply, gridPoint_apply]
  by_cases hj : j = i
  · subst hj
    simp [EuclideanSpace.single]
    ring
  · simp [EuclideanSpace.single, hj]

/-- The translated cube `h z + [0, h)^d` is the cell of index `z`. -/
theorem image_add_cube_eq_preimage_gridIndex {h : ℝ} (hh : 0 < h) (z : Fin d → ℤ) :
    (fun y ↦ gridPoint h z + y) '' {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h} =
      gridIndex h ⁻¹' {z} := by
  ext w
  rw [Set.image_add_left]
  change (∀ j, (-gridPoint h z + w) j ∈ Ico 0 h) ↔ gridIndex h w = z
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [PiLp.add_apply, PiLp.neg_apply, gridPoint_apply, gridIndex, mem_Ico,
    Int.floor_eq_iff]
  rw [le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- Measurability of the cell index (its fibres are translated cubes). -/
theorem measurable_gridIndex {h : ℝ} (hh : 0 < h) : Measurable (gridIndex (d := d) h) := by
  refine measurable_to_countable' fun z ↦ ?_
  rw [← image_add_cube_eq_preimage_gridIndex hh z, Set.image_add_left]
  exact measurable_const_add _ (measurableSet_euclideanCube h)

/-- Measurability of the grid points (countable domain). -/
theorem measurable_gridPoint (h : ℝ) : Measurable (gridPoint (d := d) h) :=
  measurable_of_countable _

/-- Rounding down to the grid moves a point into the reflected cube: `⌊w⌋_h - w ∈ -[0, h)^d`. -/
theorem gridPoint_gridIndex_sub_mem {h : ℝ} (hh : 0 < h) (w : EuclideanSpace ℝ (Fin d)) :
    gridPoint h (gridIndex h w) - w ∈
      Neg.neg ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h} := by
  show ∀ j, (-(gridPoint h (gridIndex h w) - w)) j ∈ Ico 0 h
  intro j
  simp only [PiLp.neg_apply, PiLp.sub_apply, gridPoint_apply, gridIndex, mem_Ico]
  have h1 := Int.floor_le (w j / h)
  have h2 := Int.lt_floor_add_one (w j / h)
  rw [le_div_iff₀ hh] at h1
  rw [div_lt_iff₀ hh] at h2
  constructor <;> nlinarith

/-- The distance between the grid-rounded measure `μ ∘ ⌊·⌋_h⁻¹` and its translate by `h eᵢ` is
bounded by the discrete sum of [kallenberg2021], Lemma 3.18 (final assertion), evaluated at
grid corners. -/
theorem etvDist_map_round_conv_dirac_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) (i : Fin d) :
    etvDist (μ.map fun w ↦ gridPoint h (gridIndex h w))
        ((μ.map fun w ↦ gridPoint h (gridIndex h w)) ∗
          Measure.dirac (EuclideanSpace.single i h)) ≤
      2 * ∑' z : Fin d → ℤ, ENNReal.ofReal |μ.real ((fun y ↦ gridPoint h z + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h}) -
        μ.real ((fun y ↦ gridPoint h z + EuclideanSpace.single i h + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 h})| := by
  set R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ gridPoint h (gridIndex h w) with hRdef
  set e' : Fin d → ℤ := Pi.single i 1 with he'
  set a : (Fin d → ℤ) → ℝ≥0∞ := fun z ↦ μ (gridIndex h ⁻¹' {z}) with hadef
  have hR : Measurable R := (measurable_gridPoint h).comp (measurable_gridIndex hh)
  have hcell : ∀ z, MeasurableSet (gridIndex (d := d) h ⁻¹' {z}) := fun z ↦
    measurable_gridIndex hh (measurableSet_singleton z)
  have hmap : ∀ S, MeasurableSet S →
      (μ.map R) S = ∑' z, {z | gridPoint h z ∈ S}.indicator a z := by
    intro S hS
    rw [Measure.map_apply hR hS]
    have hpre : R ⁻¹' S = gridIndex h ⁻¹' {z | gridPoint h z ∈ S} := rfl
    rw [hpre, ← tsum_measure_preimage_singleton (Set.to_countable _) (fun z _ ↦ hcell z)]
    exact tsum_subtype {z | gridPoint h z ∈ S} a
  have hshift : ∀ S, MeasurableSet S → ((μ.map R) ∗ Measure.dirac (EuclideanSpace.single i h)) S =
      ∑' z, {z | gridPoint h z ∈ S}.indicator (fun z ↦ a (z - e')) z := by
    intro S hS
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const _) hS,
      hmap _ (measurable_add_const _ hS)]
    refine Eq.trans ?_ ((Equiv.addRight e').tsum_eq
      (fun w ↦ {z | gridPoint h z ∈ S}.indicator (fun z ↦ a (z - e')) w))
    refine tsum_congr fun z ↦ ?_
    simp only [Equiv.coe_addRight]
    by_cases hz : gridPoint h z + EuclideanSpace.single i h ∈ S
    · rw [Set.indicator_of_mem (show z ∈ {z | gridPoint h z ∈ (· + EuclideanSpace.single i h) ⁻¹' S}
        from hz), Set.indicator_of_mem (show z + e' ∈ {z | gridPoint h z ∈ S} by
          show gridPoint h (z + e') ∈ S
          rw [he', gridPoint_add_single]; exact hz), add_sub_cancel_right]
    · rw [Set.indicator_of_notMem (show z ∉ {z | gridPoint h z ∈ (· + EuclideanSpace.single i h) ⁻¹' S}
        from hz), Set.indicator_of_notMem (show z + e' ∉ {z | gridPoint h z ∈ S} by
          show gridPoint h (z + e') ∉ S
          rw [he', gridPoint_add_single]; exact hz)]
  have hfin : ∀ z, a z ≠ ∞ := fun z ↦ measure_ne_top _ _
  set T := ∑' w, ENNReal.ofReal |(a w).toReal - (a (w - e')).toReal| with hT
  have hbound : etvDist (μ.map R) ((μ.map R) ∗ Measure.dirac (EuclideanSpace.single i h)) ≤
      2 * T := by
    apply etvDist_le_two_mul_of_forall_le
    · intro S hS
      rw [hmap S hS, hshift S hS, hT, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun w ↦ ?_
      by_cases hw : w ∈ {z | gridPoint h z ∈ S}
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        have h1 := ofReal_le_ofReal_add_of_abs_sub_le
          (le_refl |(a w).toReal - (a (w - e')).toReal|)
        rwa [ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal (hfin _)] at h1
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
        exact zero_le
    · intro S hS
      rw [hmap S hS, hshift S hS, hT, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun w ↦ ?_
      by_cases hw : w ∈ {z | gridPoint h z ∈ S}
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw]
        have h1 := ofReal_le_ofReal_add_of_abs_sub_le
          (le_of_eq (abs_sub_comm (a (w - e')).toReal (a w).toReal))
        rwa [ENNReal.ofReal_toReal (hfin _), ENNReal.ofReal_toReal (hfin _)] at h1
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw]
        exact zero_le
  refine hbound.trans (le_of_eq ?_)
  congr 1
  rw [hT]
  refine Eq.trans ((Equiv.addRight e').tsum_eq
    (fun w ↦ ENNReal.ofReal |(a w).toReal - (a (w - e')).toReal|)).symm ?_
  refine tsum_congr fun z ↦ ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, measureReal_def]
  rw [abs_sub_comm, hadef]
  simp only
  rw [← image_add_cube_eq_preimage_gridIndex hh z,
    ← image_add_cube_eq_preimage_gridIndex hh (z + e'), he', gridPoint_add_single]

end Grid

section GridInvariance

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]

/-- Pointwise approximation: `‖A - A ∗ δ_x‖ ≤ ‖B - B ∗ δ_x‖ + 3 ‖A - B‖`. -/
theorem etvDist_conv_dirac_le_add_three_mul (A B : Measure G) [IsFiniteMeasure A]
    [IsFiniteMeasure B] (x : G) :
    etvDist A (A ∗ Measure.dirac x) ≤ etvDist B (B ∗ Measure.dirac x) + 3 * etvDist A B := by
  calc etvDist A (A ∗ Measure.dirac x)
      ≤ etvDist A B + etvDist B (A ∗ Measure.dirac x) := etvDist_triangle _ _ _
    _ ≤ etvDist A B + (etvDist B (B ∗ Measure.dirac x) +
          etvDist (B ∗ Measure.dirac x) (A ∗ Measure.dirac x)) := by
        gcongr
        exact etvDist_triangle _ _ _
    _ ≤ etvDist A B + (etvDist B (B ∗ Measure.dirac x) + 2 * etvDist A B) := by
        gcongr
        exact (etvDist_conv_dirac_conv_dirac_le _ _ x).trans (le_of_eq (by rw [etvDist_comm]))
    _ = etvDist B (B ∗ Measure.dirac x) + 3 * etvDist A B := by ring

/-- Pointwise subadditivity in the translation: `F(a + b) ≤ F(a) + 2 F(b)`. -/
theorem etvDist_conv_dirac_add_le (A : Measure G) [IsFiniteMeasure A] (a b : G) :
    etvDist A (A ∗ Measure.dirac (a + b)) ≤
      etvDist A (A ∗ Measure.dirac a) + 2 * etvDist A (A ∗ Measure.dirac b) := by
  rw [conv_dirac_add]
  calc etvDist A ((A ∗ Measure.dirac b) ∗ Measure.dirac a)
      ≤ etvDist A (A ∗ Measure.dirac a) +
          etvDist (A ∗ Measure.dirac a) ((A ∗ Measure.dirac b) ∗ Measure.dirac a) :=
        etvDist_triangle _ _ _
    _ ≤ etvDist A (A ∗ Measure.dirac a) + 2 * etvDist A (A ∗ Measure.dirac b) := by
        gcongr
        exact etvDist_conv_dirac_conv_dirac_le _ _ a

/-- A translation of `π ∗ ν` costs at most a multiple of the same translation of `ν`. -/
theorem etvDist_conv_conv_dirac_le (P ν : Measure G) [IsFiniteMeasure P] [IsFiniteMeasure ν]
    (v : G) : etvDist (P ∗ ν) ((P ∗ ν) ∗ Measure.dirac v) ≤
      2 * (P univ * (2 * etvDist ν (ν ∗ Measure.dirac v))) := by
  rw [Measure.conv_assoc]
  exact etvDist_conv_conv_le P ν (ν ∗ Measure.dirac v)

/-- A translation of `π ∗ ν` costs at most a multiple of the same translation of `π`. -/
theorem etvDist_conv_comm_conv_dirac_le (P ν : Measure G) [IsFiniteMeasure P]
    [IsFiniteMeasure ν] (v : G) : etvDist (P ∗ ν) ((P ∗ ν) ∗ Measure.dirac v) ≤
      2 * (ν univ * (2 * etvDist P (P ∗ Measure.dirac v))) := by
  rw [Measure.conv_comm P ν, Measure.conv_assoc]
  exact etvDist_conv_conv_le ν P (P ∗ Measure.dirac v)

/-- `‖ν ∗ δ_y - ν ∗ δ_z‖ ≤ 2 ‖ν - ν ∗ δ_(z - y)‖`. -/
theorem etvDist_conv_dirac_conv_dirac_sub_le (ν : Measure G) [IsFiniteMeasure ν] (y z : G) :
    etvDist (ν ∗ Measure.dirac y) (ν ∗ Measure.dirac z) ≤
      2 * etvDist ν (ν ∗ Measure.dirac (z - y)) := by
  have : ν ∗ Measure.dirac z = (ν ∗ Measure.dirac (z - y)) ∗ Measure.dirac y := by
    rw [← conv_dirac_add]
    congr 2
    abel
  rw [this]
  exact etvDist_conv_dirac_conv_dirac_le ν _ y

/-- Moving the mass of `μ` by a measurable map `f` changes `μ ∗ ν` by at most `2 ε ‖μ‖` when
each displaced translate of `ν` is `ε`-close to the original one. -/
theorem etvDist_conv_map_conv_le (μ ν : Measure G) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : G → G} (hf : Measurable f) {ε : ℝ≥0∞}
    (hε : ∀ y, etvDist (ν ∗ Measure.dirac y) (ν ∗ Measure.dirac (f y)) ≤ ε) :
    etvDist (μ ∗ ν) ((μ.map f) ∗ ν) ≤ 2 * (ε * μ univ) := by
  have hm : ∀ s, MeasurableSet s → (μ ∗ ν) s = ∫⁻ y, (ν ∗ Measure.dirac y) s ∂μ :=
    fun s hs ↦ by rw [Measure.conv_comm, conv_apply_eq_lintegral_conv_dirac ν μ hs]
  have hm' : ∀ s, MeasurableSet s →
      ((μ.map f) ∗ ν) s = ∫⁻ y, (ν ∗ Measure.dirac (f y)) s ∂μ := fun s hs ↦ by
    rw [Measure.conv_comm, conv_apply_eq_lintegral_conv_dirac ν _ hs,
      lintegral_map (measurable_conv_dirac_apply ν hs) hf]
  apply etvDist_le_two_mul_of_forall_le
  · intro s hs
    rw [hm s hs, hm' s hs]
    have hmf : Measurable fun y ↦ (ν ∗ Measure.dirac (f y)) s :=
      (measurable_conv_dirac_apply ν hs).comp hf
    calc ∫⁻ y, (ν ∗ Measure.dirac y) s ∂μ
        ≤ ∫⁻ y, ((ν ∗ Measure.dirac (f y)) s + ε) ∂μ :=
          lintegral_mono fun y ↦ (apply_le_add_etvDist hs).trans (by gcongr; exact hε y)
      _ = ∫⁻ y, (ν ∗ Measure.dirac (f y)) s ∂μ + ε * μ univ := by
          rw [lintegral_add_left hmf, lintegral_const]
  · intro s hs
    rw [hm s hs, hm' s hs]
    calc ∫⁻ y, (ν ∗ Measure.dirac (f y)) s ∂μ
        ≤ ∫⁻ y, ((ν ∗ Measure.dirac y) s + ε) ∂μ :=
          lintegral_mono fun y ↦ (apply_le_add_etvDist hs).trans
            (by gcongr; rw [etvDist_comm]; exact hε y)
      _ = ∫⁻ y, (ν ∗ Measure.dirac y) s ∂μ + ε * μ univ := by
          rw [lintegral_add_left (measurable_conv_dirac_apply ν hs), lintegral_const]

end GridInvariance

section GridCriterion

variable {d : ℕ}

/-- If a uniformly finite family is asymptotically invariant under the translations by `h eᵢ`
for every `i`, it is asymptotically invariant under every grid translation `h z`. -/
theorem tendsto_etvDist_conv_dirac_gridPoint {ι : Type*} {l : Filter ι}
    (A : ι → Measure (EuclideanSpace ℝ (Fin d))) (hA : ∀ n, IsFiniteMeasure (A n)) {h : ℝ}
    (hF : ∀ i : Fin d, Tendsto (fun n ↦ etvDist (A n)
      (A n ∗ Measure.dirac (EuclideanSpace.single i h))) l (𝓝 0)) (z : Fin d → ℤ) :
    Tendsto (fun n ↦ etvDist (A n) (A n ∗ Measure.dirac (gridPoint h z))) l (𝓝 0) := by
  have hz : ∀ a : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ etvDist (A n) (A n ∗ Measure.dirac a)) l (𝓝 0) → ∀ k : ℤ,
        Tendsto (fun n ↦ etvDist (A n) (A n ∗ Measure.dirac (k • a))) l (𝓝 0) := by
    intro a ha k
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [natCast_zsmul]
      exact tendsto_etvDist_conv_dirac_nsmul A hA ha m
    · rw [neg_zsmul, natCast_zsmul]
      exact tendsto_etvDist_conv_dirac_neg A hA (tendsto_etvDist_conv_dirac_nsmul A hA ha m)
  rw [gridPoint_eq_sum_zsmul]
  refine Finset.sum_induction _
    (fun a ↦ Tendsto (fun n ↦ etvDist (A n) (A n ∗ Measure.dirac a)) l (𝓝 0))
    (fun a b ha hb ↦ tendsto_etvDist_conv_dirac_add A hA ha hb) ?_
    (fun i _ ↦ hz _ (hF i) (z i))
  have h0 : ∀ n, etvDist (A n) (A n ∗ Measure.dirac 0) = 0 := fun n ↦ by
    have := hA n
    rw [Measure.conv_dirac]
    simp
  simp only [h0]
  exact tendsto_const_nhds

/-- [kallenberg2021], Lemma 3.18, final assertion, sufficiency of the discrete criterion: if the
grid sums at all dyadic scales `2^(-k)` tend to zero, the measures are weakly asymptotically
invariant (every `μ_n ∗ ν`, `ν ≪ λ` finite, is asymptotically invariant). Rounding to a fine
dyadic grid costs little by translation continuity of `ν`, and the rounded measures are
asymptotically invariant under grid translations by the discrete criterion. -/
theorem forall_tendsto_conv_dirac_of_grid (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0)
    (hgrid : ∀ k : ℕ, ∀ i : Fin d, Tendsto (fun n ↦ ∑' z : Fin d → ℤ, ENNReal.ofReal
      |(μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))}) -
        (μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z +
            EuclideanSpace.single i ((2 : ℝ) ^ (-(k : ℤ))) + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))})|)
      atTop (𝓝 0))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (hν : ν ≪ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0) := by
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hle n).trans_lt hC0.lt_top⟩
  set hk : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (-(k : ℤ)) with hhk
  have hkpos : ∀ k, 0 < hk k := fun k ↦ by simp only [hhk]; positivity
  set R : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun k w ↦ gridPoint (hk k) (gridIndex (hk k) w) with hR
  have hRm : ∀ k, Measurable (R k) := fun k ↦
    (measurable_gridPoint _).comp (measurable_gridIndex (hkpos k))
  have hPfin : ∀ k n, IsFiniteMeasure ((μ n).map (R k)) := fun k n ↦ by
    have := hfin n
    infer_instance
  have hP : ∀ k z, Tendsto (fun n ↦ etvDist ((μ n).map (R k))
      (((μ n).map (R k)) ∗ Measure.dirac (gridPoint (hk k) z))) atTop (𝓝 0) := by
    intro k z
    refine tendsto_etvDist_conv_dirac_gridPoint _ (hPfin k) (fun i ↦ ?_) z
    have h2 := ENNReal.Tendsto.const_mul (hgrid k i) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ ?_
    have := hfin n
    exact etvDist_map_round_conv_dirac_le (μ n) (hkpos k) i
  have hT := tendsto_etvDist_conv_dirac_nhds_zero ν volume hν
  have h0 : Tendsto hk atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
    simpa [hhk, zpow_neg, zpow_natCast, Function.comp_def] using this
  refine tendsto_zero_of_forall_le_add fun δ hδ ↦ ?_
  have hK : Tendsto (fun m : ℕ ↦ (20 * C0) * (m : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 20)) hC0))
    simpa using this
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 hK) δ hδ).exists
  have hδ'pos : 0 < (m : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m)
  obtain ⟨r, hr, hrδ⟩ := Metric.eventually_nhds_iff.1
    ((ENNReal.tendsto_nhds_zero.1 hT) _ hδ'pos)
  have hsmall : ∀ᶠ k in atTop, (d : ℝ) * hk k ^ 2 < r ^ 2 := by
    have h3 : Tendsto (fun k ↦ (d : ℝ) * hk k ^ 2) atTop (𝓝 0) := by
      simpa using (h0.pow 2).const_mul (d : ℝ)
    exact h3.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk2⟩ := hsmall.exists
  have hround : ∀ y, ‖R k y - y‖ < r := fun y ↦
    norm_lt_of_mem_neg_euclideanCube hr hk2 (gridPoint_gridIndex_sub_mem (hkpos k) y)
  have hνR : ∀ y, etvDist (ν ∗ Measure.dirac y) (ν ∗ Measure.dirac (R k y)) ≤
      2 * (m : ℝ≥0∞)⁻¹ := fun y ↦
    (etvDist_conv_dirac_conv_dirac_sub_le ν y (R k y)).trans
      (by gcongr; exact hrδ (by rw [dist_zero_right]; exact hround y))
  have hv : etvDist ν (ν ∗ Measure.dirac (x - R k x)) ≤ (m : ℝ≥0∞)⁻¹ :=
    hrδ (by rw [dist_zero_right, norm_sub_rev]; exact hround x)
  refine ⟨fun n ↦ 2 * (ν univ * (2 * etvDist ((μ n).map (R k))
    (((μ n).map (R k)) ∗ Measure.dirac (R k x)))), ?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h1 := ENNReal.Tendsto.const_mul (hP k (gridIndex (hk k) x))
      (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr (measure_ne_top ν univ))
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simp only [mul_zero] at h3
    exact h3
  · have := hfin n
    have := hPfin k n
    set P : Measure (EuclideanSpace ℝ (Fin d)) := (μ n).map (R k) with hPdef
    have hPu : P univ ≤ C0 := by
      rw [hPdef, Measure.map_apply (hRm k) MeasurableSet.univ, preimage_univ]
      exact hle n
    have e1 := etvDist_conv_dirac_le_add_three_mul (μ n ∗ ν) (P ∗ ν) x
    have e2 := etvDist_conv_dirac_add_le (P ∗ ν) (R k x) (x - R k x)
    have hx' : R k x + (x - R k x) = x := by abel
    rw [hx'] at e2
    have e3 := etvDist_conv_conv_dirac_le P ν (x - R k x)
    have e4 := etvDist_conv_comm_conv_dirac_le P ν (R k x)
    have e5 := etvDist_conv_map_conv_le (μ n) ν (hRm k) hνR
    have hF : etvDist (P ∗ ν) ((P ∗ ν) ∗ Measure.dirac x) ≤
        2 * (ν univ * (2 * etvDist P (P ∗ Measure.dirac (R k x)))) +
          2 * (2 * (C0 * (2 * (m : ℝ≥0∞)⁻¹))) := by
      refine e2.trans (add_le_add e4 ?_)
      refine (mul_le_mul_of_nonneg_left e3 zero_le).trans ?_
      gcongr
    have hd : etvDist (μ n ∗ ν) (P ∗ ν) ≤ 2 * ((2 * (m : ℝ≥0∞)⁻¹) * C0) :=
      e5.trans (by gcongr; exact hle n)
    calc etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac x)
        ≤ etvDist (P ∗ ν) ((P ∗ ν) ∗ Measure.dirac x) + 3 * etvDist (μ n ∗ ν) (P ∗ ν) := e1
      _ ≤ (2 * (ν univ * (2 * etvDist P (P ∗ Measure.dirac (R k x)))) +
            2 * (2 * (C0 * (2 * (m : ℝ≥0∞)⁻¹)))) +
            3 * (2 * ((2 * (m : ℝ≥0∞)⁻¹) * C0)) :=
          add_le_add hF (mul_le_mul_of_nonneg_left hd zero_le)
      _ = 2 * (ν univ * (2 * etvDist P (P ∗ Measure.dirac (R k x)))) +
            (20 * C0) * (m : ℝ≥0∞)⁻¹ := by ring
      _ ≤ 2 * (ν univ * (2 * etvDist P (P ∗ Measure.dirac (R k x)))) + δ :=
          add_le_add le_rfl hm

/-- [kallenberg2021], Lemma 3.18, final assertion, the direction "discrete dyadic criterion ⇒ cube
criterion (ii)": if for every `k` and `i` the sums over the grid `2^(-k) ℤ^d` of the cell increments
tend to zero, then so do the integrals of (ii) for every side `h > 0`. With `gridPoint` unfolding to
`Kallenberg.euclideanGridPoint`, the hypothesis is the right-hand side of
`Kallenberg.tendsto_lintegral_abs_cubeIncrement_iff_tendsto_tsum_dyadic_grid`. The converse
direction (boundary strip, review entry) is `tendsto_grid_of_cube` below. -/
theorem tendsto_cube_of_grid (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0)
    (hgrid : ∀ k : ℕ, ∀ i : Fin d, Tendsto (fun n ↦ ∑' z : Fin d → ℤ, ENNReal.ofReal
      |(μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))}) -
        (μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z +
            EuclideanSpace.single i ((2 : ℝ) ^ (-(k : ℤ))) + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))})|)
      atTop (𝓝 0)) :
    ∀ h : ℝ, 0 < h → ∀ i : Fin d, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal
      |(μ n).real ((fun y ↦ x + y) '' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}) -
        (μ n).real ((fun y ↦ x + EuclideanSpace.single i h + y) ''
          {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})| ∂volume) atTop (𝓝 0) :=
  (forall_tendsto_conv_dirac_iff_cube μ hC0 hle).1 fun ν hνf hνa x ↦ by
    have := hνf
    exact forall_tendsto_conv_dirac_of_grid μ hC0 hle hgrid ν hνa x

end GridCriterion

section GridNecessity

/-! ### Necessity of the discrete criterion

The direction "cube criterion (ii) ⇒ discrete dyadic criterion" of [kallenberg2021], Lemma 3.18
(final assertion), following the boundary-strip route. Fix a cell side `h` and a fine side
`h / (m + 1)`. Smoothing `μ_n` by the normalized Lebesgue measure `W` of a reflected fine cube
changes the cell masses only through the mass of the strip of fine cells lying at the lower faces of
the coarse cells. Under `μ_n ∗ W` the `m + 1` residue classes of fine cells modulo `m + 1` (in one
coordinate) are translates of each other, so asymptotic translation invariance of `μ_n ∗ W` bounds
the strip mass by `2 / (m + 1)` of the total mass per coordinate. The cell increments of the
smoothed measure are controlled by its translation distance. -/

variable {d : ℕ}

/-- For finite `a, b : ℝ≥0∞`, the real distance `|a - b|` is at most `(a - b) + (b - a)`. -/
theorem ofReal_abs_toReal_sub_le {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal |a.toReal - b.toReal| ≤ (a - b) + (b - a) := by
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono ha h)),
      ← ENNReal.toReal_sub_of_le h ha, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ha)]
    exact le_self_add
  · rw [abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hb h)), neg_sub,
      ← ENNReal.toReal_sub_of_le h hb, ENNReal.ofReal_toReal (ENNReal.sub_ne_top hb)]
    exact le_add_self

/-- Triangle inequality through two intermediate points, in `ℝ≥0∞`-valued form. -/
theorem ofReal_abs_sub_le_add_add (x u u' y : ℝ) :
    ENNReal.ofReal |x - y| ≤
      ENNReal.ofReal |x - u| + ENNReal.ofReal |u - u'| + ENNReal.ofReal |u' - y| := by
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := abs_sub_le x u y
  have h2 := abs_sub_le u u' y
  linarith

/-- Convolution evaluated by integrating out the left factor:
`(μ ∗ V) E = ∫ V {y | w + y ∈ E} μ(dw)`. -/
theorem conv_apply_eq_lintegral_left {G : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] (μ V : Measure G) [SFinite V] {E : Set G} (hE : MeasurableSet E) :
    (μ ∗ V) E = ∫⁻ w, V ((fun y ↦ w + y) ⁻¹' E) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add hE, Measure.prod_apply (measurable_add hE)]
  rfl

/-- If `V`-almost every translation moves each point of `S` into `S'`, then
`μ S ≤ (μ ∗ V) S'` for a probability measure `V`. -/
theorem apply_le_conv_apply {G : Type*} [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ V : Measure G) [IsProbabilityMeasure V] {S S' : Set G} (hS : MeasurableSet S)
    (hS' : MeasurableSet S') (h : ∀ w ∈ S, ∀ᵐ y ∂V, w + y ∈ S') : μ S ≤ (μ ∗ V) S' := by
  rw [conv_apply_eq_lintegral_left μ V hS', ← lintegral_indicator_one hS]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ S
  · rw [Set.indicator_of_mem hw, Pi.one_apply]
    exact (measure_univ (μ := V)).symm.trans_le
      (measure_mono_ae ((h w hw).mono fun y hy _ ↦ hy))
  · rw [Set.indicator_of_notMem hw]
    exact zero_le

/-- Smoothing a finite measure `μ` by a probability measure `V` changes the masses of the fibres
of a countably-valued measurable map `f` by at most twice the mass of a set `S` outside which
`V`-almost every translation preserves `f`. -/
theorem tsum_ofReal_abs_sub_conv_le {G : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (μ V : Measure G) [IsFiniteMeasure μ] [IsProbabilityMeasure V] {f : G → ι}
    (hf : Measurable f) {S : Set G} (hS : MeasurableSet S)
    (hint : ∀ w ∉ S, ∀ᵐ y ∂V, f (w + y) = f w) :
    ∑' z, ENNReal.ofReal |μ.real (f ⁻¹' {z}) - (μ ∗ V).real (f ⁻¹' {z})| ≤ 2 * μ S := by
  have hcell : ∀ z, MeasurableSet (f ⁻¹' {z}) := fun z ↦ hf (measurableSet_singleton z)
  set φ : ι → G → ℝ≥0∞ := fun z w ↦ (f ⁻¹' {z}).indicator 1 w with hφ
  set ψ : ι → G → ℝ≥0∞ := fun z w ↦ V ((fun y ↦ w + y) ⁻¹' (f ⁻¹' {z})) with hψ
  have hφm : ∀ z, Measurable (φ z) := fun z ↦ measurable_one.indicator (hcell z)
  have hψm : ∀ z, Measurable (ψ z) := fun z ↦
    measurable_measure_prodMk_left (measurable_add (hcell z))
  have ha : ∀ z, μ (f ⁻¹' {z}) = ∫⁻ w, φ z w ∂μ := fun z ↦
    (lintegral_indicator_one (hcell z)).symm
  have ht : ∀ z, (μ ∗ V) (f ⁻¹' {z}) = ∫⁻ w, ψ z w ∂μ := fun z ↦
    conv_apply_eq_lintegral_left μ V (hcell z)
  have hsumφ : ∀ w, ∑' z, φ z w = 1 := fun w ↦ by
    rw [tsum_eq_single (f w) fun z hz ↦ Set.indicator_of_notMem
      (fun hw : w ∈ f ⁻¹' {z} ↦ hz (Set.mem_singleton_iff.1 (Set.mem_preimage.1 hw)).symm)
      (1 : G → ℝ≥0∞)]
    exact Set.indicator_of_mem (show w ∈ f ⁻¹' {f w} from Set.mem_singleton (f w))
      (1 : G → ℝ≥0∞)
  have hsumψ : ∀ w, ∑' z, ψ z w = 1 := fun w ↦ by
    have hg : Measurable fun y ↦ f (w + y) := hf.comp (measurable_const_add w)
    have := tsum_measure_preimage_singleton (μ := V) Set.countable_univ
      (fun z _ ↦ hg (measurableSet_singleton z))
    rw [preimage_univ, measure_univ] at this
    rw [← tsum_univ]
    exact this
  have heq : ∀ w ∉ S, ∀ z, ψ z w = φ z w := fun w hw z ↦ by
    by_cases hz : f w = z
    · have h1 : φ z w = 1 :=
        Set.indicator_of_mem (show w ∈ f ⁻¹' {z} from hz) (1 : G → ℝ≥0∞)
      rw [h1]
      refine le_antisymm prob_le_one ?_
      exact (measure_univ (μ := V)).symm.trans_le (measure_mono_ae ((hint w hw).mono
        fun y hy _ ↦ (show f (w + y) = z from hy.trans hz)))
    · have h0 : φ z w = 0 :=
        Set.indicator_of_notMem (show w ∉ f ⁻¹' {z} from hz) (1 : G → ℝ≥0∞)
      rw [h0]
      refine le_antisymm ?_ zero_le
      exact (measure_mono_ae ((hint w hw).mono fun y hy (hT : f (w + y) = z) ↦
        hz (hy.symm.trans hT))).trans_eq measure_empty
  have h1 : ∀ w, ∑' z, (φ z w - ψ z w) ≤ S.indicator (1 : G → ℝ≥0∞) w := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      exact (ENNReal.tsum_le_tsum fun z ↦ tsub_le_self).trans (hsumφ w).le
    · simp only [heq w hw, tsub_self, tsum_zero, zero_le]
  have h2 : ∀ w, ∑' z, (ψ z w - φ z w) ≤ S.indicator (1 : G → ℝ≥0∞) w := fun w ↦ by
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw]
      exact (ENNReal.tsum_le_tsum fun z ↦ tsub_le_self).trans (hsumψ w).le
    · simp only [heq w hw, tsub_self, tsum_zero, zero_le]
  calc ∑' z, ENNReal.ofReal |μ.real (f ⁻¹' {z}) - (μ ∗ V).real (f ⁻¹' {z})|
      ≤ ∑' z, ((∫⁻ w, φ z w ∂μ - ∫⁻ w, ψ z w ∂μ) + (∫⁻ w, ψ z w ∂μ - ∫⁻ w, φ z w ∂μ)) := by
        refine ENNReal.tsum_le_tsum fun z ↦ ?_
        rw [← ha z, ← ht z]
        exact ofReal_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ ∑' z, (∫⁻ w, (φ z w - ψ z w) ∂μ + ∫⁻ w, (ψ z w - φ z w) ∂μ) :=
        ENNReal.tsum_le_tsum fun z ↦ add_le_add (lintegral_sub_le (ψ z) (φ z) (hψm z))
          (lintegral_sub_le (φ z) (ψ z) (hφm z))
    _ = ∫⁻ w, ∑' z, (φ z w - ψ z w) ∂μ + ∫⁻ w, ∑' z, (ψ z w - φ z w) ∂μ := by
        have e1 : ∫⁻ w, ∑' z, (φ z w - ψ z w) ∂μ = ∑' z, ∫⁻ w, (φ z w - ψ z w) ∂μ :=
          lintegral_tsum fun z ↦ ((hφm z).sub (hψm z)).aemeasurable
        have e2 : ∫⁻ w, ∑' z, (ψ z w - φ z w) ∂μ = ∑' z, ∫⁻ w, (ψ z w - φ z w) ∂μ :=
          lintegral_tsum fun z ↦ ((hψm z).sub (hφm z)).aemeasurable
        rw [ENNReal.tsum_add, e1, e2]
    _ ≤ ∫⁻ w, S.indicator (1 : G → ℝ≥0∞) w ∂μ + ∫⁻ w, S.indicator (1 : G → ℝ≥0∞) w ∂μ :=
        add_le_add (lintegral_mono h1) (lintegral_mono h2)
    _ = 2 * μ S := by rw [lintegral_indicator_one hS, two_mul]

/-- One-sided bound: the positive parts of the fibre-mass differences of two finite measures
along a countably-valued measurable map sum to at most their extended total-variation
distance. -/
theorem tsum_tsub_le_etvDist {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (α β : Measure X) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {f : X → ι} (hf : Measurable f) :
    ∑' z, (α (f ⁻¹' {z}) - β (f ⁻¹' {z})) ≤ etvDist α β := by
  set T : Set ι := {z | β (f ⁻¹' {z}) ≤ α (f ⁻¹' {z})} with hT
  have hcell : ∀ z ∈ T, MeasurableSet (f ⁻¹' {z}) := fun z _ ↦ hf (measurableSet_singleton z)
  have hTm : MeasurableSet (f ⁻¹' T) := hf (Set.to_countable T).measurableSet
  have hsupp : Function.support (fun z ↦ α (f ⁻¹' {z}) - β (f ⁻¹' {z})) ⊆ T := fun z hz ↦ by
    by_contra hzT
    exact hz (tsub_eq_zero_of_le (not_le.1 hzT).le)
  have hsum : ∑' z : T, (α (f ⁻¹' {(z : ι)}) - β (f ⁻¹' {(z : ι)})) +
      ∑' z : T, β (f ⁻¹' {(z : ι)}) = ∑' z : T, α (f ⁻¹' {(z : ι)}) := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun z ↦
      tsub_add_cancel_of_le (z.2 : β (f ⁻¹' {(z : ι)}) ≤ α (f ⁻¹' {(z : ι)}))
  rw [tsum_measure_preimage_singleton (Set.to_countable T) hcell,
    tsum_measure_preimage_singleton (Set.to_countable T) hcell] at hsum
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  have key := apply_le_add_etvDist (μ := α) (ν := β) hTm
  rw [← hsum, add_comm (β (f ⁻¹' T))] at key
  exact (ENNReal.add_le_add_iff_right (measure_ne_top β _)).1 key

/-- The fibre masses of two finite measures along a countably-valued measurable map differ, in
total, by at most twice their extended total-variation distance. -/
theorem tsum_ofReal_abs_sub_le_etvDist {X : Type*} [MeasurableSpace X] {ι : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (α β : Measure X) [IsFiniteMeasure α]
    [IsFiniteMeasure β] {f : X → ι} (hf : Measurable f) :
    ∑' z, ENNReal.ofReal |α.real (f ⁻¹' {z}) - β.real (f ⁻¹' {z})| ≤
      etvDist α β + etvDist β α :=
  calc ∑' z, ENNReal.ofReal |α.real (f ⁻¹' {z}) - β.real (f ⁻¹' {z})|
      ≤ ∑' z, ((α (f ⁻¹' {z}) - β (f ⁻¹' {z})) + (β (f ⁻¹' {z}) - α (f ⁻¹' {z}))) :=
        ENNReal.tsum_le_tsum fun _ ↦
          ofReal_abs_toReal_sub_le (measure_ne_top _ _) (measure_ne_top _ _)
    _ = ∑' z, (α (f ⁻¹' {z}) - β (f ⁻¹' {z})) + ∑' z, (β (f ⁻¹' {z}) - α (f ⁻¹' {z})) :=
        ENNReal.tsum_add
    _ ≤ etvDist α β + etvDist β α :=
        add_le_add (tsum_tsub_le_etvDist α β hf) (tsum_tsub_le_etvDist β α hf)

/-- Equidistribution of translated pieces: if the pieces `Q r` of a finite disjoint family are
the translates of `Q s` by `-x r`, then `A (Q s)` is at most the total mass plus the translation
distances, divided by the number of pieces. -/
theorem apply_le_div_card_of_translates {G : Type*} [AddMonoid G] [MeasurableSpace G]
    [MeasurableAdd₂ G] {ι : Type*} [Fintype ι] (A : Measure G) [IsFiniteMeasure A]
    {Q : ι → Set G} (hQd : Pairwise (Function.onFun Disjoint Q))
    (hQm : ∀ r, MeasurableSet (Q r)) (s : ι)
    (x : ι → G) (hx : ∀ r, (· + x r) ⁻¹' Q r = Q s) :
    A (Q s) ≤ (A univ + ∑ r, etvDist (A ∗ Measure.dirac (x r)) A) / Fintype.card ι := by
  have : Nonempty ι := ⟨s⟩
  have hcard : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [ENNReal.le_div_iff_mul_le (Or.inl hcard) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  have hstep : ∀ r, A (Q s) ≤ A (Q r) + etvDist (A ∗ Measure.dirac (x r)) A := fun r ↦ by
    have e : (A ∗ Measure.dirac (x r)) (Q r) = A (Q s) := by
      rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const _) (hQm r), hx r]
    rw [← e]
    exact apply_le_add_etvDist (hQm r)
  calc (Fintype.card ι : ℝ≥0∞) * A (Q s) = ∑ _r : ι, A (Q s) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ r, (A (Q r) + etvDist (A ∗ Measure.dirac (x r)) A) :=
        Finset.sum_le_sum fun r _ ↦ hstep r
    _ = A (⋃ r, Q r) + ∑ r, etvDist (A ∗ Measure.dirac (x r)) A := by
        rw [Finset.sum_add_distrib, measure_iUnion hQd hQm, tsum_fintype]
    _ ≤ A univ + ∑ r, etvDist (A ∗ Measure.dirac (x r)) A :=
        add_le_add (measure_mono (subset_univ _)) le_rfl

/-- Translating by `c h eⱼ` shifts the cell index by `c eⱼ`. -/
theorem gridIndex_add_single {h : ℝ} (hh : h ≠ 0) (w : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (c : ℤ) : gridIndex h (w + EuclideanSpace.single j ((c : ℝ) * h)) =
      gridIndex h w + Pi.single j c := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp [gridIndex, add_div, hh]
  · simp [gridIndex, hl]

/-- Sets defined through the cell index are measurable. -/
theorem measurableSet_setOf_gridIndex {h : ℝ} (hh : 0 < h) (P : (Fin d → ℤ) → Prop) :
    MeasurableSet {w : EuclideanSpace ℝ (Fin d) | P (gridIndex h w)} :=
  measurable_gridIndex hh (Set.to_countable {z | P z}).measurableSet

/-- If the fine index `⌊a / (h / M)⌋` is not a multiple of `M`, then `a` lies at least `h / M`
above the left end of its coarse cell, so a shift by `t ∈ (-h/M, 0]` keeps `⌊a / h⌋`. -/
theorem floor_add_div_eq_of_not_dvd {h : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M) {a t : ℝ}
    (ht0 : t ≤ 0) (ht1 : -(h / M) < t) (hdiv : ¬ (M : ℤ) ∣ ⌊a / (h / M)⌋) :
    ⌊(a + t) / h⌋ = ⌊a / h⌋ := by
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hM0 : (M : ℝ) ≠ 0 := hMr.ne'
  have hhM : 0 < h / M := div_pos hh hMr
  set q := ⌊a / h⌋ with hq
  set g := ⌊a / (h / M)⌋ with hg
  have hq1 : (q : ℝ) * h ≤ a := by
    have := Int.floor_le (a / h)
    rwa [le_div_iff₀ hh] at this
  have hq2 : a < ((q : ℝ) + 1) * h := by
    have := Int.lt_floor_add_one (a / h)
    rwa [div_lt_iff₀ hh] at this
  have hg1 : (g : ℝ) ≤ a / (h / M) := Int.floor_le _
  have hqg : q * (M : ℤ) ≤ g := by
    apply Int.le_floor.2
    push_cast
    rw [le_div_iff₀ hhM]
    calc (q : ℝ) * M * (h / M) = q * h := by field_simp
      _ ≤ a := hq1
  have hqg' : q * (M : ℤ) + 1 ≤ g := by
    rcases lt_or_eq_of_le hqg with hlt | heq
    · exact Int.add_one_le_of_lt hlt
    · exact absurd ⟨q, by rw [← heq]; ring⟩ hdiv
  have hga : ((q : ℝ) * M + 1) * (h / M) ≤ a := by
    have : (((q * (M : ℤ) + 1 : ℤ)) : ℝ) ≤ a / (h / M) := (Int.cast_le.2 hqg').trans hg1
    push_cast at this
    rwa [le_div_iff₀ hhM] at this
  have hga' : (q : ℝ) * h + h / M ≤ a := by
    have : ((q : ℝ) * M + 1) * (h / M) = q * h + h / M := by
      field_simp
    linarith
  rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
  constructor <;> linarith

/-- A shift by `t ∈ (-h, 0]` lowers `⌊a / h⌋` by at most one. -/
theorem floor_add_div_eq_or_eq_sub_one {h : ℝ} (hh : 0 < h) {a t : ℝ} (ht0 : t ≤ 0)
    (ht1 : -h < t) : ⌊(a + t) / h⌋ = ⌊a / h⌋ ∨ ⌊(a + t) / h⌋ = ⌊a / h⌋ - 1 := by
  have h1 : ⌊(a + t) / h⌋ ≤ ⌊a / h⌋ :=
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hh.le)
  have h2 : ⌊a / h⌋ - 1 ≤ ⌊(a + t) / h⌋ := by
    apply Int.le_floor.2
    have h3 := Int.floor_le (a / h)
    rw [le_div_iff₀ hh] at h3
    push_cast
    rw [le_div_iff₀ hh]
    have h4 : ((⌊a / h⌋ : ℝ) - 1) * h = (⌊a / h⌋ : ℝ) * h - h := by ring
    rw [h4]
    linarith
  omega

/-- Away from the lower-face strip (fine index not a multiple of `M` in every coordinate), a
translation by a vector with coordinates in `(-h/M, 0]` keeps the coarse cell. -/
theorem gridIndex_add_eq_of_not_dvd {h : ℝ} (hh : 0 < h) {M : ℕ} (hM : 0 < M)
    {w y : EuclideanSpace ℝ (Fin d)} (hy : ∀ l, -(h / M) < y l ∧ y l ≤ 0)
    (hw : ∀ l, ¬ (M : ℤ) ∣ gridIndex (h / M) w l) :
    gridIndex h (w + y) = gridIndex h w := by
  funext l
  simp only [gridIndex, PiLp.add_apply]
  exact floor_add_div_eq_of_not_dvd hh hM (hy l).2 (hy l).1 (hw l)

/-- The lower-face strip of coordinate `j` (fine index `≡ 0 mod M`) is carried by smoothing into
the residue classes `0` and `-1`. -/
theorem measure_gridResidue_zero_le (μ W : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure W] {h' : ℝ} (hh' : 0 < h') (hW : ∀ᵐ y ∂W, ∀ l, -h' < y l ∧ y l ≤ 0)
    (M : ℕ) (j : Fin d) :
    μ {w | ((gridIndex h' w j : ℤ) : ZMod M) = 0} ≤
      (μ ∗ W) {w | ((gridIndex h' w j : ℤ) : ZMod M) = 0} +
        (μ ∗ W) {w | ((gridIndex h' w j : ℤ) : ZMod M) = -1} := by
  refine (apply_le_conv_apply μ W
    (measurableSet_setOf_gridIndex hh' (fun z ↦ ((z j : ℤ) : ZMod M) = 0))
    ((measurableSet_setOf_gridIndex hh' (fun z ↦ ((z j : ℤ) : ZMod M) = 0)).union
      (measurableSet_setOf_gridIndex hh' (fun z ↦ ((z j : ℤ) : ZMod M) = -1))) ?_).trans
    (measure_union_le _ _)
  intro w hw
  filter_upwards [hW] with y hy
  have hw' : ((⌊w j / h'⌋ : ℤ) : ZMod M) = 0 := hw
  rw [Set.mem_union]
  rcases floor_add_div_eq_or_eq_sub_one hh' (a := w j) (hy j).2 (hy j).1 with hj | hj
  · left
    show ((⌊(w + y) j / h'⌋ : ℤ) : ZMod M) = 0
    rw [PiLp.add_apply, hj]
    exact hw'
  · right
    show ((⌊(w + y) j / h'⌋ : ℤ) : ZMod M) = -1
    rw [PiLp.add_apply, hj, Int.cast_sub, Int.cast_one, hw', zero_sub]

/-- Each residue class modulo `m + 1` of the fine index in coordinate `j` carries at most a
fraction `1 / (m + 1)` of the mass, up to translation distances. -/
theorem measure_gridResidue_le (A : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure A]
    {h' : ℝ} (hh' : 0 < h') (m : ℕ) (j : Fin d) (s : ZMod (m + 1)) :
    A {w | ((gridIndex h' w j : ℤ) : ZMod (m + 1)) = s} ≤
      (A univ + ∑ r : ZMod (m + 1), etvDist (A ∗ Measure.dirac
        (EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * h'))) A) /
        ((m + 1 : ℕ) : ℝ≥0∞) := by
  have htr : ∀ r : ZMod (m + 1),
      (· + EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * h')) ⁻¹'
        {w : EuclideanSpace ℝ (Fin d) | ((gridIndex h' w j : ℤ) : ZMod (m + 1)) = r} =
      {w | ((gridIndex h' w j : ℤ) : ZMod (m + 1)) = s} := by
    intro r
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [gridIndex_add_single hh'.ne' w j]
    simp only [Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    constructor
    · intro hw
      linear_combination hw
    · intro hw
      rw [hw]
      ring
  have hQd : Pairwise (Function.onFun Disjoint fun r : ZMod (m + 1) ↦
      {w : EuclideanSpace ℝ (Fin d) | ((gridIndex h' w j : ℤ) : ZMod (m + 1)) = r}) := by
    intro r r' hrr'
    refine Set.disjoint_left.2 fun w h1 h2 ↦ hrr' ?_
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact h1.symm.trans h2
  have key := apply_le_div_card_of_translates A hQd
    (fun r ↦ measurableSet_setOf_gridIndex hh' (fun z ↦ ((z j : ℤ) : ZMod (m + 1)) = r)) s
    (fun r ↦ EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * h')) htr
  rwa [ZMod.card] at key

/-- The main per-measure estimate: the grid sum of cell increments of a finite measure `μ` is
bounded by four times the smoothed mass of the residue classes `0` and `-1` (summed over
coordinates) plus the translation distance of `μ ∗ W` by `-h eᵢ`, where `W` is a probability
measure concentrated on `(-h/(m+1), 0]^d`. -/
theorem gridSum_le_of_smoothing (μ W : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    [IsProbabilityMeasure W] {h : ℝ} (hh : 0 < h) (m : ℕ)
    (hW : ∀ᵐ y ∂W, ∀ l, -(h / (m + 1 : ℕ)) < y l ∧ y l ≤ 0) (i : Fin d) :
    ∑' z : Fin d → ℤ, ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) -
        μ.real (gridIndex h ⁻¹' {z + Pi.single i 1})| ≤
      4 * ∑ j : Fin d,
          ((μ ∗ W) {w | ((gridIndex (h / (m + 1 : ℕ)) w j : ℤ) : ZMod (m + 1)) = 0} +
            (μ ∗ W) {w | ((gridIndex (h / (m + 1 : ℕ)) w j : ℤ) : ZMod (m + 1)) = -1}) +
        (etvDist (μ ∗ W) ((μ ∗ W) ∗ Measure.dirac
            (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h))) +
          etvDist ((μ ∗ W) ∗ Measure.dirac (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h)))
            (μ ∗ W)) := by
  have hh' : 0 < h / (m + 1 : ℕ) := div_pos hh (Nat.cast_pos.2 (Nat.succ_pos m))
  have hf : Measurable (gridIndex (d := d) h) := measurable_gridIndex hh
  set S : Set (EuclideanSpace ℝ (Fin d)) := ⋃ j : Fin d,
    {w | ((gridIndex (h / (m + 1 : ℕ)) w j : ℤ) : ZMod (m + 1)) = 0} with hSdef
  have hS : MeasurableSet S := MeasurableSet.iUnion fun j ↦
    measurableSet_setOf_gridIndex hh' (fun z ↦ ((z j : ℤ) : ZMod (m + 1)) = 0)
  set τ : Measure (EuclideanSpace ℝ (Fin d)) := μ ∗ W with hτ
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h) with hv
  have hA : ∑' z, ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) - τ.real (gridIndex h ⁻¹' {z})| ≤
      2 * μ S := by
    refine tsum_ofReal_abs_sub_conv_le μ W hf hS fun w hw ↦ ?_
    filter_upwards [hW] with y hy
    refine gridIndex_add_eq_of_not_dvd hh (M := m + 1) (Nat.succ_pos m) hy fun l hl ↦ hw ?_
    exact Set.mem_iUnion.2 ⟨l, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hl⟩
  have hB : ∑' z, ENNReal.ofReal |τ.real (gridIndex h ⁻¹' {z}) -
      (τ ∗ Measure.dirac v).real (gridIndex h ⁻¹' {z})| ≤
      etvDist τ (τ ∗ Measure.dirac v) + etvDist (τ ∗ Measure.dirac v) τ :=
    tsum_ofReal_abs_sub_le_etvDist τ (τ ∗ Measure.dirac v) hf
  have hshift : ∀ z, (τ ∗ Measure.dirac v) (gridIndex h ⁻¹' {z}) =
      τ (gridIndex h ⁻¹' {z + Pi.single i 1}) := fun z ↦ by
    rw [Measure.conv_dirac, Measure.map_apply (measurable_add_const _)
      (hf (measurableSet_singleton z))]
    congr 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hv, gridIndex_add_single hh.ne' w i (-1), Pi.single_neg, ← sub_eq_add_neg,
      sub_eq_iff_eq_add]
  have hstrip : μ S ≤ ∑ j : Fin d,
      ((μ ∗ W) {w | ((gridIndex (h / (m + 1 : ℕ)) w j : ℤ) : ZMod (m + 1)) = 0} +
        (μ ∗ W) {w | ((gridIndex (h / (m + 1 : ℕ)) w j : ℤ) : ZMod (m + 1)) = -1}) :=
    (measure_iUnion_fintype_le μ _).trans
      (Finset.sum_le_sum fun j _ ↦ measure_gridResidue_zero_le μ W hh' hW (m + 1) j)
  calc ∑' z : Fin d → ℤ, ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) -
        μ.real (gridIndex h ⁻¹' {z + Pi.single i 1})|
      ≤ ∑' z : Fin d → ℤ,
          (ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) - τ.real (gridIndex h ⁻¹' {z})| +
            ENNReal.ofReal |τ.real (gridIndex h ⁻¹' {z}) -
              (τ ∗ Measure.dirac v).real (gridIndex h ⁻¹' {z})| +
            ENNReal.ofReal |(τ ∗ Measure.dirac v).real (gridIndex h ⁻¹' {z}) -
              μ.real (gridIndex h ⁻¹' {z + Pi.single i 1})|) :=
        ENNReal.tsum_le_tsum fun z ↦ ofReal_abs_sub_le_add_add _ _ _ _
    _ = ∑' z : Fin d → ℤ,
          ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) - τ.real (gridIndex h ⁻¹' {z})| +
        ∑' z : Fin d → ℤ, ENNReal.ofReal |τ.real (gridIndex h ⁻¹' {z}) -
              (τ ∗ Measure.dirac v).real (gridIndex h ⁻¹' {z})| +
        ∑' z : Fin d → ℤ,
          ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) - τ.real (gridIndex h ⁻¹' {z})| := by
        rw [ENNReal.tsum_add, ENNReal.tsum_add]
        congr 1
        refine Eq.trans ?_ ((Equiv.addRight (Pi.single i 1 : Fin d → ℤ)).tsum_eq fun z ↦
          ENNReal.ofReal |μ.real (gridIndex h ⁻¹' {z}) - τ.real (gridIndex h ⁻¹' {z})|)
        refine tsum_congr fun z ↦ ?_
        simp only [Equiv.coe_addRight, measureReal_def]
        rw [hshift z, abs_sub_comm]
    _ ≤ 2 * μ S + (etvDist τ (τ ∗ Measure.dirac v) + etvDist (τ ∗ Measure.dirac v) τ) +
          2 * μ S := add_le_add (add_le_add hA hB) hA
    _ = 4 * μ S + (etvDist τ (τ ∗ Measure.dirac v) + etvDist (τ ∗ Measure.dirac v) τ) := by
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hstrip zero_le) le_rfl

/-- [kallenberg2021], Lemma 3.18, final assertion, necessity of the discrete criterion at one
side `h > 0`: if every `μ_n ∗ ν` (`ν ≪ λ` finite) is asymptotically invariant, the grid sums of
the cell increments tend to zero. -/
theorem tendsto_gridSum_of_forall_tendsto_conv_dirac (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0)
    (hw : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure ν → ν ≪ volume →
      ∀ x, Tendsto (fun n ↦ etvDist (μ n ∗ ν) ((μ n ∗ ν) ∗ Measure.dirac x)) atTop (𝓝 0))
    {h : ℝ} (hh : 0 < h) (i : Fin d) :
    Tendsto (fun n ↦ ∑' z : Fin d → ℤ, ENNReal.ofReal |(μ n).real (gridIndex h ⁻¹' {z}) -
      (μ n).real (gridIndex h ⁻¹' {z + Pi.single i 1})|) atTop (𝓝 0) := by
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ ⟨(hle n).trans_lt hC0.lt_top⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hV : Tendsto (fun m : ℕ ↦ 4 * ∑ _j : Fin d,
      (C0 / ((m + 1 : ℕ) : ℝ≥0∞) + C0 / ((m + 1 : ℕ) : ℝ≥0∞))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ ↦ C0 / ((m + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul h1 (Or.inr hC0)
    have h3 := ENNReal.Tendsto.const_mul
      (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun _ _ ↦ h2.add h2)
      (Or.inr (ENNReal.ofNat_ne_top (n := 4)))
    simpa using h3
  obtain ⟨m, hm⟩ := (hV.eventually (gt_mem_nhds hε)).exists
  have hh' : 0 < h / (m + 1 : ℕ) := div_pos hh (Nat.cast_pos.2 (Nat.succ_pos m))
  set K : Set (EuclideanSpace ℝ (Fin d)) :=
    Neg.neg ⁻¹' {x | ∀ j, x j ∈ Ico 0 (h / (m + 1 : ℕ))} with hK
  have hKvol : volume K = ENNReal.ofReal (h / (m + 1 : ℕ)) ^ d :=
    volume_neg_euclideanCube hh'.le
  have hK0 : volume K ≠ 0 := by
    rw [hKvol]; exact pow_ne_zero _ (ENNReal.ofReal_pos.2 hh').ne'
  have hKtop : volume K ≠ ∞ := by
    rw [hKvol]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hWp : IsProbabilityMeasure (volume[|K]) := cond_isProbabilityMeasure_of_finite hK0 hKtop
  have hWac : volume[|K] ≪ volume := cond_absolutelyContinuous
  have hWK : ∀ᵐ y ∂(volume[|K]), ∀ l, -(h / (m + 1 : ℕ)) < y l ∧ y l ≤ 0 := by
    filter_upwards [ae_cond_mem (measurable_neg (measurableSet_euclideanCube (h / (m + 1 : ℕ))))]
      with y hy l
    have hy' : ∀ j, (-y) j ∈ Ico 0 (h / (m + 1 : ℕ)) := hy
    have := hy' l
    simp only [PiLp.neg_apply, mem_Ico] at this
    constructor <;> linarith [this.1, this.2]
  set W : Measure (EuclideanSpace ℝ (Fin d)) := volume[|K] with hWdef
  have hAuniv : ∀ n, (μ n ∗ W) univ ≤ C0 := fun n ↦ by
    have := hfin n
    rw [conv_univ_eq_mul, measure_univ (μ := W), mul_one]
    exact hle n
  have hAinv : ∀ x, Tendsto (fun n ↦ etvDist (μ n ∗ W) ((μ n ∗ W) ∗ Measure.dirac x)) atTop
      (𝓝 0) := hw W inferInstance hWac
  have hAinv' : ∀ x, Tendsto (fun n ↦ etvDist ((μ n ∗ W) ∗ Measure.dirac x) (μ n ∗ W)) atTop
      (𝓝 0) := fun x ↦ (hAinv x).congr fun n ↦ by rw [etvDist_comm]
  have hE : ∀ (j : Fin d) (s : ZMod (m + 1)), Tendsto (fun n ↦ ∑ r : ZMod (m + 1),
      etvDist ((μ n ∗ W) ∗ Measure.dirac
        (EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * (h / (m + 1 : ℕ))))) (μ n ∗ W))
      atTop (𝓝 0) := fun j s ↦ by
    have := tendsto_finsetSum (Finset.univ : Finset (ZMod (m + 1))) fun r _ ↦
      hAinv' (EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * (h / (m + 1 : ℕ))))
    rwa [Finset.sum_const_zero] at this
  have hterm : ∀ (j : Fin d) (s : ZMod (m + 1)), Tendsto (fun n ↦ (C0 + ∑ r : ZMod (m + 1),
      etvDist ((μ n ∗ W) ∗ Measure.dirac
        (EuclideanSpace.single j ((((r - s).val : ℤ) : ℝ) * (h / (m + 1 : ℕ))))) (μ n ∗ W)) /
      ((m + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 (C0 / ((m + 1 : ℕ) : ℝ≥0∞))) := fun j s ↦ by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ C0) atTop (𝓝 C0)).add (hE j s)
    rw [add_zero] at this
    exact ENNReal.Tendsto.div_const this (Or.inr (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)))
  have hD : ∀ n, ∑' z : Fin d → ℤ, ENNReal.ofReal |(μ n).real (gridIndex h ⁻¹' {z}) -
      (μ n).real (gridIndex h ⁻¹' {z + Pi.single i 1})| ≤
      4 * ∑ j : Fin d, ((C0 + ∑ r : ZMod (m + 1), etvDist ((μ n ∗ W) ∗ Measure.dirac
            (EuclideanSpace.single j ((((r - 0).val : ℤ) : ℝ) * (h / (m + 1 : ℕ))))) (μ n ∗ W)) /
            ((m + 1 : ℕ) : ℝ≥0∞) +
          (C0 + ∑ r : ZMod (m + 1), etvDist ((μ n ∗ W) ∗ Measure.dirac
            (EuclideanSpace.single j ((((r - -1).val : ℤ) : ℝ) * (h / (m + 1 : ℕ))))) (μ n ∗ W)) /
            ((m + 1 : ℕ) : ℝ≥0∞)) +
        (etvDist (μ n ∗ W) ((μ n ∗ W) ∗ Measure.dirac
            (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h))) +
          etvDist ((μ n ∗ W) ∗ Measure.dirac (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h)))
            (μ n ∗ W)) := fun n ↦ by
    have := hfin n
    refine (gridSum_le_of_smoothing (μ n) W hh m hWK i).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ add_le_add ?_ ?_) zero_le) le_rfl)
    · exact (measure_gridResidue_le (μ n ∗ W) hh' m j 0).trans
        (ENNReal.div_le_div_right (add_le_add (hAuniv n) le_rfl) _)
    · exact (measure_gridResidue_le (μ n ∗ W) hh' m j (-1)).trans
        (ENNReal.div_le_div_right (add_le_add (hAuniv n) le_rfl) _)
  have hlim := (ENNReal.Tendsto.const_mul (tendsto_finsetSum (Finset.univ : Finset (Fin d))
    fun j _ ↦ (hterm j 0).add (hterm j (-1))) (Or.inr (ENNReal.ofNat_ne_top (n := 4)))).add
    ((hAinv (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h))).add
      (hAinv' (EuclideanSpace.single i (((-1 : ℤ) : ℝ) * h))))
  simp only [add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hm)] with n hn
  exact (hD n).trans hn.le

/-- [kallenberg2021], Lemma 3.18, final assertion, the direction "cube criterion (ii) ⇒ discrete
dyadic criterion": with `gridPoint` unfolding to `Kallenberg.euclideanGridPoint`, the conclusion is
the right-hand side of `Kallenberg.tendsto_lintegral_abs_cubeIncrement_iff_tendsto_tsum_dyadic_grid`
(converse of `tendsto_cube_of_grid`). The boundary strip is handled by fine residue classes, see
`gridSum_le_of_smoothing`. -/
theorem tendsto_grid_of_cube (μ : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    {C0 : ℝ≥0∞} (hC0 : C0 ≠ ∞) (hle : ∀ n, μ n univ ≤ C0)
    (hii : ∀ h : ℝ, 0 < h → ∀ i : Fin d, Tendsto (fun n ↦ ∫⁻ x, ENNReal.ofReal
      |(μ n).real ((fun y ↦ x + y) '' {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h}) -
        (μ n).real ((fun y ↦ x + EuclideanSpace.single i h + y) ''
          {z : EuclideanSpace ℝ (Fin d) | ∀ j, z j ∈ Ico 0 h})| ∂volume) atTop (𝓝 0)) :
    ∀ k : ℕ, ∀ i : Fin d, Tendsto (fun n ↦ ∑' z : Fin d → ℤ, ENNReal.ofReal
      |(μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))}) -
        (μ n).real ((fun y ↦ gridPoint ((2 : ℝ) ^ (-(k : ℤ))) z +
            EuclideanSpace.single i ((2 : ℝ) ^ (-(k : ℤ))) + y) ''
          {x : EuclideanSpace ℝ (Fin d) | ∀ j, x j ∈ Ico 0 ((2 : ℝ) ^ (-(k : ℤ)))})|)
      atTop (𝓝 0) := by
  intro k i
  have hh : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  refine (tendsto_gridSum_of_forall_tendsto_conv_dirac μ hC0 hle
    ((forall_tendsto_conv_dirac_iff_cube μ hC0 hle).2 hii) hh i).congr fun n ↦
      tsum_congr fun z ↦ ?_
  rw [image_add_cube_eq_preimage_gridIndex hh z, ← gridPoint_add_single,
    image_add_cube_eq_preimage_gridIndex hh (z + Pi.single i 1)]

end GridNecessity

end Kallenberg.Internal.Measure
