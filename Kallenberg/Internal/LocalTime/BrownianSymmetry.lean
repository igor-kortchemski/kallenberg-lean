/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.PathScaling
public import Kallenberg.Internal.LocalTime.BrownianIntensity
public import Kallenberg.Internal.LargeDeviations.StrassenSetScaling

/-! # Auxiliary results: Scaling and reflection of intensity

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`.

Let `T` be the map of paths with `(T u)_{r t} = d u_t`, for `r > 0` and `d ≠ 0`. It maps the
excursions from `0` of a path to those of the image path, and it multiplies the canonical occupation
density at `0` by `r / |d|`. If `T` preserves the law of Brownian motion, the comparison of the void
probabilities gives `ν ∘ T⁻¹ = (r / |d|) ν`. Brownian scaling is the case `d = √r`, and reflection
is the case `r = 1`, `d = -1`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Gaps and excursions of a scaled path -/

section Gaps

/-- The first time after `r s` of the set `r C` is `r` times the first time after `s` of `C`. -/
theorem BrownianSymmetry.gapEnd_mul {C C' : Set ℝ≥0} {r : ℝ≥0} (hr : 0 < r) (hC : ∀ t, r * t ∈ C' ↔ t ∈ C) (s : ℝ≥0) :
    gapEnd C' (r * s) = r * gapEnd C s := by
  have himage : {t : ℝ≥0 | r * s < t ∧ t ∈ C'} = (fun t ↦ r * t) '' {t | s < t ∧ t ∈ C} := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      have ht : r * (t / r) = t := mul_div_cancel₀ t hr.ne'
      exact ⟨t / r, ⟨(mul_lt_mul_iff_right₀ hr).1 (ht.symm ▸ h1), (hC _).1 (ht.symm ▸ h2)⟩, ht⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      exact ⟨(mul_lt_mul_iff_right₀ hr).2 h1, (hC t).2 h2⟩
  rw [gapEnd, gapEnd, himage, Set.image_image, sInf_image, sInf_image]
  simp only [iInf_subtype', ENNReal.coe_mul]
  exact (ENNReal.mul_iInf_of_ne (by exact_mod_cast hr.ne') ENNReal.coe_ne_top).symm

/-- The gaps of the set `r C` start at the times `r s`, for the starts `s` of the gaps of `C`. -/
theorem BrownianSymmetry.mul_mem_gapStarts_iff {C C' : Set ℝ≥0} {r : ℝ≥0} (hr : 0 < r) (hC : ∀ t, r * t ∈ C' ↔ t ∈ C) (s : ℝ≥0) :
    r * s ∈ gapStarts C' ↔ s ∈ gapStarts C := by
  have h1 : r * s ∈ closure C' ↔ s ∈ closure C := by
    have h2 : (Homeomorph.mulLeft₀ r hr.ne') ⁻¹' C' = C := Set.ext hC
    rw [← h2, ← Homeomorph.preimage_closure]
    rfl
  have h3 : ((r * s : ℝ≥0) : ℝ≥0∞) < r * gapEnd C s ↔ (s : ℝ≥0∞) < gapEnd C s := by
    rw [ENNReal.coe_mul]
    exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hr.ne') ENNReal.coe_ne_top
  simp only [gapStarts, Set.mem_ofPred_eq, BrownianSymmetry.gapEnd_mul hr hC, h1, h3]

variable {r : ℝ≥0} {d : ℝ} {T : CadlagPath ℝ → CadlagPath ℝ}

/-- A map `T` of paths with `(T u)_{r t} = d u_t` maps the zeros `t` of `u` to the zeros `r t` of
`T u`. -/
theorem BrownianSymmetry.mul_mem_timesAt_iff (hd : d ≠ 0) (hT : ∀ u t, (T u).1 (r * t) = d * u.1 t) (x : CadlagPath ℝ) (t : ℝ≥0) :
    r * t ∈ (T x).timesAt 0 ↔ t ∈ x.timesAt 0 := by
  simp [CadlagPath.timesAt, hT, hd]

/-- A map `T` of paths with `(T u)_{r t} = d u_t` maps the excursion of a path that starts at `s` to
the excursion of the image path that starts at `r s`. -/
theorem BrownianSymmetry.excursionFrom_mul (hr : 0 < r) (hd : d ≠ 0) (hT : ∀ u t, (T u).1 (r * t) = d * u.1 t) (x : CadlagPath ℝ) (s : ℝ≥0) :
    (T x).excursionFrom 0 (r * s) = T (x.excursionFrom 0 s) := by
  refine Subtype.ext (funext fun t ↦ ?_)
  obtain ⟨t, rfl⟩ : ∃ t', t = r * t' := ⟨t / r, (mul_div_cancel₀ t hr.ne').symm⟩
  have hshift (t : ℝ≥0) : ((T x).shift (r * s)).1 (r * t) = d * (x.shift s).1 t := by
    change (T x).1 (r * t + r * s) = d * x.1 (t + s)
    rw [← mul_add, hT]
  have hlen : ((T x).shift (r * s)).excursionLength 0 = r * (x.shift s).excursionLength 0 := by
    have h := BrownianSymmetry.gapEnd_mul (C := (x.shift s).timesAt 0) (C' := ((T x).shift (r * s)).timesAt 0) hr
      (fun t ↦ by simp [CadlagPath.timesAt, hshift, hd]) 0
    rwa [mul_zero] at h
  have hlt : ((r * t : ℝ≥0) : ℝ≥0∞) < r * (x.shift s).excursionLength 0 ↔ (t : ℝ≥0∞) < (x.shift s).excursionLength 0 := by
    rw [ENNReal.coe_mul]
    exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hr.ne') ENNReal.coe_ne_top
  rw [hT]
  simp only [CadlagPath.excursionFrom, CadlagPath.absorbAt, hlen, hlt, hshift]
  split_ifs <;> simp

/-- A path has an excursion in `A` completed at the time `t` iff such an excursion exists. -/
private lemma excursionCount_ne_zero_iff (x : CadlagPath ℝ) (t : ℝ≥0∞) (A : Set (CadlagPath ℝ)) :
    x.excursionCount 0 t A ≠ 0 ↔ ∃ s ∈ gapStarts (x.timesAt 0), gapEnd (x.timesAt 0) s ≤ t ∧ x.excursionFrom 0 s ∈ A := by
  rw [CadlagPath.excursionCount, Set.encard_ne_zero]
  rfl

/-- For a map `T` of paths with `(T u)_{r t} = d u_t`, the path `T x` has an excursion in `A`
completed at the time `r t` iff `x` has an excursion in `T⁻¹ A` completed at the time `t`. -/
theorem BrownianSymmetry.excursionCount_ne_zero_iff (hr : 0 < r) (hd : d ≠ 0) (hT : ∀ u t, (T u).1 (r * t) = d * u.1 t) (x : CadlagPath ℝ)
    (t : ℝ≥0) (A : Set (CadlagPath ℝ)) :
    (T x).excursionCount 0 ((r * t : ℝ≥0) : ℝ≥0∞) A ≠ 0 ↔ x.excursionCount 0 (t : ℝ≥0∞) (T ⁻¹' A) ≠ 0 := by
  have hC := BrownianSymmetry.mul_mem_timesAt_iff hd hT x
  have hle (s : ℝ≥0) : gapEnd ((T x).timesAt 0) (r * s) ≤ ((r * t : ℝ≥0) : ℝ≥0∞) ↔ gapEnd (x.timesAt 0) s ≤ t := by
    rw [BrownianSymmetry.gapEnd_mul hr hC, ENNReal.coe_mul]
    exact ENNReal.mul_le_mul_iff_right (by exact_mod_cast hr.ne') ENNReal.coe_ne_top
  rw [Kallenberg.Internal.LocalTime.excursionCount_ne_zero_iff, Kallenberg.Internal.LocalTime.excursionCount_ne_zero_iff]
  constructor
  · rintro ⟨s, h1, h2, h3⟩
    obtain ⟨s, rfl⟩ : ∃ s', s = r * s' := ⟨s / r, (mul_div_cancel₀ s hr.ne').symm⟩
    refine ⟨s, (BrownianSymmetry.mul_mem_gapStarts_iff hr hC s).1 h1, (hle s).1 h2, ?_⟩
    rwa [BrownianSymmetry.excursionFrom_mul hr hd hT] at h3
  · rintro ⟨s, h1, h2, h3⟩
    refine ⟨r * s, (BrownianSymmetry.mul_mem_gapStarts_iff hr hC s).2 h1, (hle s).2 h2, ?_⟩
    rwa [BrownianSymmetry.excursionFrom_mul hr hd hT]

/-- If a path has an excursion in `A` completed at the time `t`, it has one completed at every later
time. -/
private lemma excursionCount_ne_zero_mono {x : CadlagPath ℝ} {t t' : ℝ≥0∞} (h : t ≤ t') {A : Set (CadlagPath ℝ)}
    (hx : x.excursionCount 0 t A ≠ 0) : x.excursionCount 0 t' A ≠ 0 := by
  rw [Kallenberg.Internal.LocalTime.excursionCount_ne_zero_iff] at hx ⊢
  obtain ⟨s, h1, h2, h3⟩ := hx
  exact ⟨s, h1, h2.trans h, h3⟩

end Gaps

/-! ### Occupation density of a scaled path -/

section Occupation

variable {r : ℝ≥0} {d : ℝ} {z z' : ContinuousPath ℝ}

/-- If `z'_{r t} = d z_t`, the occupation measure of `z'` up to the time `r t` is `r` times the
image under the multiplication by `d` of the occupation measure of `z` up to `t`. -/
theorem BrownianSymmetry.occ_mul (hr : 0 < r) (h : ∀ t, z'.1 (r * t) = d * z.1 t) (t : ℝ≥0) :
    occ z' (r * t) = (r : ℝ≥0∞) • (occ z t).map (d * ·) := by
  have hm : Measurable fun s : ℝ≥0 ↦ r * s := measurable_const_mul r
  have hleb : lebesgueNNReal = (r : ℝ≥0∞) • lebesgueNNReal.map fun s : ℝ≥0 ↦ r * s := by
    rw [Kallenberg.Internal.LargeDeviations.lebesgueNNReal_map_const_mul_left hr, smul_smul, ← ENNReal.coe_mul, mul_inv_cancel₀ hr.ne',
      ENNReal.coe_one, one_smul]
  have hpre : (fun s : ℝ≥0 ↦ r * s) ⁻¹' Set.Iic (r * t) = Set.Iic t := by
    ext s
    exact mul_le_mul_iff_right₀ hr
  have hfun : z'.1 ∘ (fun s : ℝ≥0 ↦ r * s) = (d * ·) ∘ z.1 := funext h
  rw [occ, occ, Measure.map_map (measurable_const_mul d) z.2.measurable, ← hfun]
  conv_lhs => rw [hleb]
  rw [Measure.restrict_smul, Measure.map_smul, Measure.restrict_map hm measurableSet_Iic, hpre, Measure.map_map z'.2.measurable hm]
  exact z'.2.measurable.aemeasurable

/-- If `z'_{r t} = d z_t` and `z` has a continuous occupation density, then `z'` has one, and its
density at `y` and `r t` is `r / |d|` times the density of `z` at `y / d` and `t`. -/
theorem BrownianSymmetry.occDensity_mul (hr : 0 < r) (hd : d ≠ 0) (h : ∀ t, z'.1 (r * t) = d * z.1 t) (hz : IsOccGood z) :
    IsOccGood z' ∧ ∀ y t, occDensity y (r * t) z' = r / |d| * occDensity (y / d) t z := by
  obtain ⟨hcont, hnonneg, hocc⟩ := (isOccGood_iff z).1 hz
  let l : ℝ → ℝ≥0 → ℝ := fun y t ↦ r / |d| * occDensity (y / d) (t / r) z
  have hl1 : Continuous fun p : ℝ × ℝ≥0 ↦ l p.1 p.2 := by
    have h1 : Continuous fun p : ℝ × ℝ≥0 ↦ (p.1 / d, p.2 / r) := by fun_prop
    have h2 : Continuous fun p : ℝ × ℝ≥0 ↦ occDensity (p.1 / d) (p.2 / r) z :=
      Continuous.comp' (f := fun p : ℝ × ℝ≥0 ↦ (p.1 / d, p.2 / r)) (g := fun q : ℝ × ℝ≥0 ↦ occDensity q.1 q.2 z) hcont h1
    exact Continuous.mul (f := fun _ : ℝ × ℝ≥0 ↦ (r : ℝ) / |d|) continuous_const h2
  have hl2 (y : ℝ) (t : ℝ≥0) : 0 ≤ l y t := mul_nonneg (by positivity) (hnonneg _ _)
  have hl3 (t : ℝ≥0) : occ z' t = volume.withDensity fun y ↦ ENNReal.ofReal (l y t) := by
    obtain ⟨t, rfl⟩ : ∃ t', t = r * t' := ⟨t / r, (mul_div_cancel₀ t hr.ne').symm⟩
    have ht : r * t / r = t := mul_div_cancel_left₀ t hr.ne'
    have hg : Measurable fun y : ℝ ↦ ENNReal.ofReal (occDensity (y / d) t z) :=
      ENNReal.measurable_ofReal.comp ((continuous_occDensity_spatial hz t).measurable.comp (measurable_id.div_const d))
    have hm : Measurable fun x : ℝ ↦ d * x := measurable_const_mul d
    refine Measure.ext fun B hB ↦ ?_
    rw [BrownianSymmetry.occ_mul hr h t, Measure.smul_apply, Measure.map_apply hm hB, hocc t, withDensity_apply _ (hm hB), withDensity_apply _ hB]
    have h1 : ∫⁻ x in (fun x ↦ d * x) ⁻¹' B, ENNReal.ofReal (occDensity x t z) =
        ∫⁻ y in B, ENNReal.ofReal (occDensity (y / d) t z) ∂(volume.map fun x ↦ d * x) := by
      rw [setLIntegral_map hB hg hm]
      refine lintegral_congr fun x ↦ ?_
      rw [mul_div_cancel_left₀ x hd]
    rw [h1, Real.map_volume_mul_left hd, Measure.restrict_smul, lintegral_smul_measure, smul_smul, smul_eq_mul, ← lintegral_const_mul _ hg]
    refine lintegral_congr fun y ↦ ?_
    simp only [l, ht]
    rw [ENNReal.ofReal_mul (by positivity), div_eq_mul_inv (r : ℝ) |d|, ENNReal.ofReal_mul (NNReal.coe_nonneg r), abs_inv, ENNReal.ofReal_coe_nnreal]
  refine ⟨⟨l, hl1, hl2, hl3⟩, fun y t ↦ ?_⟩
  rw [occDensity_eq_of_isOccGood hl1 hl2 hl3]
  simp only [l, mul_div_cancel_left₀ t hr.ne']

end Occupation

/-! ### The event of an excursion at a low level for a scaled path -/

section MarkEvent

/-- A continuous function on the times that is less than `b` at `e` is less than `b` at a rational
time after `e`. -/
private lemma exists_nnrat_ge_lt {f : ℝ≥0 → ℝ} (hf : Continuous f) {e : ℝ≥0} {b : ℝ} (h : f e < b) : ∃ q : ℚ≥0, e ≤ (q : ℝ≥0) ∧ f q < b := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (((hf.tendsto e).eventually_lt_const h).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi e)))
  obtain ⟨r, hr, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn e u).1 hu
  lift r to ℚ≥0 using hr
  have h3 : Real.toNNReal ((r : ℚ) : ℝ) = r := by
    refine NNReal.eq ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    rfl
  rw [h3] at h1 h2
  exact ⟨r, h1.le, hsub ⟨h1, h2⟩⟩

variable {r c : ℝ≥0} {d : ℝ} {T : CadlagPath ℝ → CadlagPath ℝ} {z z' : ContinuousPath ℝ}

/-- Let `T` be a map of paths with `(T u)_{r t} = d u_t`, and `c = r / |d|`. If `z' = T z` and `z`
has a continuous occupation density, then `z'` has an excursion in `A` at a level below `c b` iff
`z` has an excursion in `T⁻¹ A` at a level below `b`. -/
theorem BrownianSymmetry.mem_markEvent_iff (hr : 0 < r) (hd : d ≠ 0) (hc : (c : ℝ) = r / |d|) (hT : ∀ u t, (T u).1 (r * t) = d * u.1 t)
    (hz : IsOccGood z) (hz' : BrownianIntensity.toCadlag z' = T (BrownianIntensity.toCadlag z)) (b : ℝ≥0) (A : Set (CadlagPath ℝ)) :
    z' ∈ BrownianIntensity.markEvent (c * b) A ↔ z ∈ BrownianIntensity.markEvent b (T ⁻¹' A) := by
  have hpath (t : ℝ≥0) : z'.1 (r * t) = d * z.1 t := by
    have h1 : z'.1 = (T (BrownianIntensity.toCadlag z)).1 := congrArg Subtype.val hz'
    rw [h1, hT]
    rfl
  obtain ⟨hgood, hdens⟩ := BrownianSymmetry.occDensity_mul hr hd hpath hz
  have hc0 : (0 : ℝ) < c := hc ▸ div_pos hr (abs_pos.2 hd)
  have hlt (t : ℝ≥0) : occDensity 0 (r * t) z' < ((c * b : ℝ≥0) : ℝ) ↔ occDensity 0 t z < b := by
    rw [hdens, zero_div, ← hc, NNReal.coe_mul]
    exact mul_lt_mul_iff_right₀ hc0
  constructor
  · rintro ⟨q, h1, h2⟩
    obtain ⟨t, ht⟩ : ∃ t, (q : ℝ≥0) = r * t := ⟨q / r, (mul_div_cancel₀ _ hr.ne').symm⟩
    rw [ht] at h1 h2
    rw [hz', BrownianSymmetry.excursionCount_ne_zero_iff hr hd hT] at h2
    obtain ⟨p, hp1, hp2⟩ := exists_nnrat_ge_lt (continuous_occDensity_time hz 0) ((hlt t).1 h1)
    exact ⟨p, hp2, excursionCount_ne_zero_mono (ENNReal.coe_le_coe.2 hp1) h2⟩
  · rintro ⟨q, h1, h2⟩
    rw [← BrownianSymmetry.excursionCount_ne_zero_iff hr hd hT, ← hz'] at h2
    obtain ⟨p, hp1, hp2⟩ := exists_nnrat_ge_lt (continuous_occDensity_time hgood 0) ((hlt q).2 h1)
    exact ⟨p, hp2, excursionCount_ne_zero_mono (ENNReal.coe_le_coe.2 hp1) h2⟩

end MarkEvent

/-! ### Scaling and reflection of the excursion law -/

section Intensity

variable {ν : Measure (CadlagPath ℝ)}

/-- Let `T` be a measurable map of paths with `(T u)_{r t} = d u_t`, for `r > 0` and `d ≠ 0`, which
maps every Brownian motion to a Brownian motion. Then the normalized excursion law `ν` of Brownian
motion satisfies `ν ∘ T⁻¹ = (r / |d|) ν`. -/
theorem BrownianSymmetry.map_eq_smul (hν : IsBrownianExcursionLaw ν) {T : CadlagPath ℝ → CadlagPath ℝ} (hTm : Measurable T) {r c : ℝ≥0} {d : ℝ}
    (hr : 0 < r) (hd : d ≠ 0) (hc : (c : ℝ) = r / |d|) (hT : ∀ u t, (T u).1 (r * t) = d * u.1 t)
    (hB : ∀ {Ω : Type} {_ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → CadlagPath ℝ}, IsBrownianReal (fun t ω ↦ (X ω).1 t) P →
      IsBrownianReal (fun t ω ↦ (T (X ω)).1 t) P) :
    ν.map T = c • ν := by
  obtain ⟨Ω, m, P, 𝓕, X, L, c', hP, hrc, h𝓕, hX, hL, hE⟩ := hν
  have hXm := BrownianIntensity.measurable_path hX
  have hXm' : Measurable fun ω ↦ T (X ω) := hTm.comp hXm
  have hX' := hB hX.isBrownianReal
  refine Measure.ext fun A hA ↦ ?_
  have h1 := BrownianIntensity.void h𝓕 hX hL hE (BrownianIntensity.measurable_continuousVersion hXm) rfl 1 (hTm hA)
  have h2 := BrownianIntensity.void h𝓕 hX hL hE (BrownianIntensity.measurable_continuousVersion hXm')
    (BrownianIntensity.map_continuousVersion_eq hXm hX.isBrownianReal hXm' hX') (c * 1) hA
  have h3 : P {ω | BrownianIntensity.continuousVersion (fun ω ↦ T (X ω)) ω ∉ BrownianIntensity.markEvent (c * 1) A} =
      P {ω | BrownianIntensity.continuousVersion X ω ∉ BrownianIntensity.markEvent 1 (T ⁻¹' A)} := by
    refine measure_congr ?_
    filter_upwards [BrownianIntensity.ae_localTime_eq_occDensity h𝓕 hX hL, BrownianIntensity.ae_toCadlag_continuousVersion hX'] with ω h4 h5
    refine propext (not_congr ?_)
    exact BrownianSymmetry.mem_markEvent_iff hr hd hc hT h4.2.1 (by rw [h5, h4.1]) 1 A
  have h6 := BrownianIntensity.mul_eq_mul_of_expNegENN_eq (h1.symm.trans (h3.symm.trans h2))
  rw [mul_one, ENNReal.coe_one, one_mul] at h6
  rw [Measure.map_apply hTm hA, h6]
  rfl

/-- The normalized excursion law of Brownian motion is invariant under the reflection `u ↦ -u`. -/
theorem BrownianSymmetry.reflect_eq (hν : IsBrownianExcursionLaw ν) : ν.map CadlagPath.reflect = ν := by
  have h := BrownianSymmetry.map_eq_smul hν measurable_reflect (r := 1) (c := 1) (d := -1) one_pos (by norm_num) (by simp)
    (fun u t ↦ by simp [CadlagPath.reflect]) (fun hX ↦ hX.neg)
  rwa [one_smul] at h

/-- [kallenberg2021], proof of Theorem 29.15, formula (9): `ν ∘ S_r⁻¹ = r^{1/2} ν` for `r > 0`. -/
theorem map_brownianScale_of_isBrownianExcursionLaw (hν : IsBrownianExcursionLaw ν) {r : ℝ≥0} (hr : 0 < r) :
    ν.map (CadlagPath.brownianScale r) = NNReal.sqrt r • ν := by
  have hr' : (0 : ℝ) < r := hr
  have hs : (0 : ℝ) < √(r : ℝ) := Real.sqrt_pos.2 hr'
  have hm : Measurable (CadlagPath.brownianScale r) := measurable_scale.comp (measurable_const.prodMk measurable_id)
  refine BrownianSymmetry.map_eq_smul hν hm (d := √(r : ℝ)) hr hs.ne' ?_ ?_ ?_
  · rw [abs_of_pos hs, Real.div_sqrt, Real.coe_sqrt]
  · intro u t
    simp only [CadlagPath.brownianScale, mul_div_cancel_left₀ t hr.ne']
  · intro Ω m P X hX
    have h := hX.smul (inv_ne_zero hr.ne')
    have hfun : (fun (t : ℝ≥0) ω ↦ ((X ω).brownianScale r).1 t) = fun t ω ↦ (√((r⁻¹ : ℝ≥0) : ℝ))⁻¹ * (X ω).1 (r⁻¹ * t) := by
      funext t ω
      rw [NNReal.coe_inv, Real.sqrt_inv, inv_inv, ← div_eq_inv_mul]
      rfl
    rw [hfun]
    exact h

end Intensity

end Kallenberg.Internal.LocalTime
