/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions

/-! # Stable Lévy measures on the line

Tails, reflection and scaling of `stableLevyMeasure`, and measures on `ℝ` determined by their tails.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The mass of `(y, ∞)` for the trace of a measure on `(0, ∞)`. -/
lemma comap_coe_Ioi (μ : Measure ℝ) (y : Set.Ioi (0 : ℝ)) :
    μ.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) (Set.Ioi y) = μ (Set.Ioi (y : ℝ)) := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, y.2.trans hz⟩, hz, rfl⟩

/-- The mass of `(-∞, y)` for the trace of a measure on `(-∞, 0)`. -/
lemma comap_coe_Iio (μ : Measure ℝ) (y : Set.Iio (0 : ℝ)) :
    μ.comap ((↑) : Set.Iio (0 : ℝ) → ℝ) (Set.Iio y) = μ (Set.Iio (y : ℝ)) := by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Iio).comap_apply]
  congr 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hz
    exact ⟨⟨z, hz.trans y.2⟩, hz, rfl⟩

/-- The restriction of a measure to `(0, ∞)` is determined by its finite right tails. -/
lemma restrict_Ioi_eq_of_tail {μ ν : Measure ℝ}
    (hfin : ∀ y : ℝ, 0 < y → μ (Set.Ioi y) ≠ ∞)
    (h : ∀ y : ℝ, 0 < y → μ (Set.Ioi y) = ν (Set.Ioi y)) :
    μ.restrict (Set.Ioi 0) = ν.restrict (Set.Ioi 0) := by
  have hcomap : μ.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) =
      ν.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) := by
    apply Measure.ext_of_generateFrom_of_iUnion
      (Set.range (Set.Ioi : Set.Ioi (0 : ℝ) → Set (Set.Ioi (0 : ℝ))))
      (fun n ↦ Set.Ioi (⟨1 / (n + 1), div_pos zero_lt_one (by positivity)⟩ : Set.Ioi (0 : ℝ)))
    · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi _)
    · exact isPiSystem_Ioi
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt x.2
      exact ⟨n, hn⟩
    · intro n
      exact ⟨_, rfl⟩
    · intro n
      rw [comap_coe_Ioi]
      exact hfin _ (by positivity)
    · intro s hs
      obtain ⟨y, rfl⟩ := hs
      rw [comap_coe_Ioi, comap_coe_Ioi]
      exact h y y.2
  have hmap := congrArg (Measure.map ((↑) : Set.Ioi (0 : ℝ) → ℝ)) hcomap
  simpa only [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap,
    Subtype.range_val] using hmap

/-- The restriction of a measure to `(-∞, 0)` is determined by its finite left tails. -/
lemma restrict_Iio_eq_of_tail {μ ν : Measure ℝ}
    (hfin : ∀ y : ℝ, y < 0 → μ (Set.Iio y) ≠ ∞)
    (h : ∀ y : ℝ, y < 0 → μ (Set.Iio y) = ν (Set.Iio y)) :
    μ.restrict (Set.Iio 0) = ν.restrict (Set.Iio 0) := by
  have hcomap : μ.comap ((↑) : Set.Iio (0 : ℝ) → ℝ) =
      ν.comap ((↑) : Set.Iio (0 : ℝ) → ℝ) := by
    apply Measure.ext_of_generateFrom_of_iUnion
      (Set.range (Set.Iio : Set.Iio (0 : ℝ) → Set (Set.Iio (0 : ℝ))))
      (fun n ↦ Set.Iio (⟨-1 / (n + 1), by
        have hq : 0 < (1 / (n + 1) : ℝ) := div_pos zero_lt_one (by positivity)
        exact (show (-1 : ℝ) / (n + 1) < (0 : ℝ) by simpa only [neg_div] using neg_neg_of_pos hq)⟩ : Set.Iio (0 : ℝ)))
    · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio _)
    · exact isPiSystem_Iio
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr x.2)
      refine ⟨n, ?_⟩
      change (x : ℝ) < -1 / (n + 1)
      simpa only [neg_div, neg_neg] using (neg_lt_neg hn)
    · intro n
      exact ⟨_, rfl⟩
    · intro n
      rw [comap_coe_Iio]
      exact hfin _ (by
        have hq : 0 < (1 / (n + 1) : ℝ) := div_pos zero_lt_one (by positivity)
        exact (show (-1 : ℝ) / (n + 1) < (0 : ℝ) by simpa only [neg_div] using neg_neg_of_pos hq))
    · intro s hs
      obtain ⟨y, rfl⟩ := hs
      rw [comap_coe_Iio, comap_coe_Iio]
      exact h y y.2
  have hmap := congrArg (Measure.map ((↑) : Set.Iio (0 : ℝ) → ℝ)) hcomap
  simpa only [(MeasurableEmbedding.subtype_coe measurableSet_Iio).map_comap,
    Subtype.range_val] using hmap

/-- A measure on `ℝ` without mass at zero is determined by its tails, if they are finite. -/
lemma eq_of_tail {μ ν : Measure ℝ} (hμzero : μ {0} = 0) (hνzero : ν {0} = 0)
    (hpos : ∀ y : ℝ, 0 < y → μ (Set.Ioi y) = ν (Set.Ioi y))
    (hneg : ∀ y : ℝ, y < 0 → μ (Set.Iio y) = ν (Set.Iio y))
    (hfinpos : ∀ y : ℝ, 0 < y → μ (Set.Ioi y) ≠ ∞)
    (hfinneg : ∀ y : ℝ, y < 0 → μ (Set.Iio y) ≠ ∞) : μ = ν := by
  have hp := restrict_Ioi_eq_of_tail hfinpos hpos
  have hn := restrict_Iio_eq_of_tail hfinneg hneg
  have hz : μ.restrict {0} = ν.restrict {0} := by
    rw [Measure.restrict_singleton, Measure.restrict_singleton, hμzero, hνzero]
  have hcover : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x < 0
    · exact Or.inl hx
    · by_cases hx0 : x = 0
      · exact Or.inr (Or.inl hx0)
      · exact Or.inr (Or.inr (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)))
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi] at hx hx'
    rcases hx' with rfl | hx'
    · exact (lt_irrefl 0 hx).elim
    · exact (lt_asymm hx hx').elim
  have hdisj' : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (lt_irrefl 0 hx').elim
  have hsplit (ρ : Measure ℝ) :
      ρ.restrict (Set.Iio 0) + ρ.restrict {0} + ρ.restrict (Set.Ioi 0) = ρ := by
    calc
      ρ.restrict (Set.Iio 0) + ρ.restrict {0} + ρ.restrict (Set.Ioi 0) =
          ρ.restrict (Set.Iio 0) + (ρ.restrict {0} + ρ.restrict (Set.Ioi 0)) := add_assoc _ _ _
      _ = ρ.restrict (Set.Iio 0) + ρ.restrict ({0} ∪ Set.Ioi 0) := by
        rw [Measure.restrict_union hdisj' measurableSet_Ioi]
      _ = ρ.restrict (Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0)) := by
        rw [Measure.restrict_union hdisj ((measurableSet_singleton 0).union measurableSet_Ioi)]
      _ = ρ := by rw [hcover, Measure.restrict_univ]
  calc
    μ = μ.restrict (Set.Iio 0) + μ.restrict {0} + μ.restrict (Set.Ioi 0) := (hsplit μ).symm
    _ = ν.restrict (Set.Iio 0) + ν.restrict {0} + ν.restrict (Set.Ioi 0) := by rw [hn, hz, hp]
    _ = ν := hsplit ν

/-- The reflection of the restriction to `(0, ∞)` of the reflection of `μ` is the restriction of `μ`
to `(-∞, 0)`. -/
lemma map_neg_restrict_Ioi (μ : Measure ℝ) :
    ((μ.map (fun x : ℝ ↦ -x)).restrict (Set.Ioi 0)).map (fun x : ℝ ↦ -x) =
      μ.restrict (Set.Iio 0) := by
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
    ext x
    simp
  rw [Measure.restrict_map measurable_neg measurableSet_Ioi,
    Measure.map_map measurable_neg measurable_neg]
  simp only [Function.comp_def, neg_neg, hpre]
  exact Measure.map_id

/-- The right tails of a stable Lévy measure. -/
lemma stableLevyMeasure_Ioi {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0)
    {x : ℝ} (hx : 0 < x) :
    stableLevyMeasure p cpos cneg (Set.Ioi x) = ENNReal.ofReal ((cpos : ℝ) * x ^ (-p) / p) := by
  rw [stableLevyMeasure, withDensity_apply _ measurableSet_Ioi]
  have hInt : IntegrableOn (fun y : ℝ ↦ (cpos : ℝ) * y ^ (-p - 1)) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hx).const_mul _
  have hlin : (∫⁻ y in Set.Ioi x,
      ENNReal.ofReal ((if 0 < y then (cpos : ℝ) else cneg) * |y| ^ (-p - 1))) =
      ∫⁻ y in Set.Ioi x, ENNReal.ofReal ((cpos : ℝ) * y ^ (-p - 1)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := hx.trans hy
    simp only [hypos, ↓reduceIte, abs_of_pos hypos]
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hInt]
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx]
    congr 1
    have hpow : -p - 1 + 1 = -p := by ring
    rw [hpow]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := hx.trans hy
    exact mul_nonneg cpos.coe_nonneg (Real.rpow_nonneg hypos.le _)

/-- The reflection of a stable Lévy measure exchanges its two constants. -/
lemma stableLevyMeasure_map_neg {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0) :
    (stableLevyMeasure p cpos cneg).map (fun x : ℝ ↦ -x) = stableLevyMeasure p cneg cpos := by
  let g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((if 0 < x then (cpos : ℝ) else (cneg : ℝ)) * |x| ^ (-p - 1))
  let g' : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((if 0 < x then (cneg : ℝ) else (cpos : ℝ)) * |x| ^ (-p - 1))
  have hg' : Measurable g' := by
    apply ENNReal.measurable_ofReal.comp
    exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul (by fun_prop)
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_neg hA]
  change (volume.withDensity g) ((fun x : ℝ ↦ -x) ⁻¹' A) = (volume.withDensity g') A
  rw [withDensity_apply _ (hA.preimage measurable_neg), withDensity_apply _ hA]
  have hmap := setLIntegral_map (μ := (volume : Measure ℝ)) (g := fun x : ℝ ↦ -x)
    (f := g') hA hg' measurable_neg
  rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq] at hmap
  rw [hmap]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : 0 < x
  · have hnx : ¬0 < -x := by linarith
    simp [g, g', hx, hnx, abs_neg]
  · by_cases hx0 : x = 0
    · subst x
      have hpow : (0 : ℝ) ^ (-p - 1) = 0 := Real.zero_rpow (by linarith)
      simp [g, g', hpow]
    · have hnx : 0 < -x := by
        have hxle : x ≤ 0 := le_of_not_gt hx
        exact neg_pos.mpr (lt_of_le_of_ne hxle hx0)
      simp [g, g', hx, hnx, abs_neg]

/-- The left tails of a stable Lévy measure. -/
lemma stableLevyMeasure_Iio {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0)
    {x : ℝ} (hx : x < 0) :
    stableLevyMeasure p cpos cneg (Set.Iio x) = ENNReal.ofReal ((cneg : ℝ) * |x| ^ (-p) / p) := by
  have hm := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi (-x)))
    (stableLevyMeasure_map_neg hp cpos cneg)
  rw [Measure.map_apply measurable_neg measurableSet_Ioi,
    stableLevyMeasure_Ioi hp _ _ (neg_pos.mpr hx)] at hm
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (-x) = Set.Iio x := by
    ext y
    simp
  rw [hpre] at hm
  rw [abs_of_neg hx]
  exact hm

/-- A stable Lévy measure has no mass at zero. -/
lemma stableLevyMeasure_singleton_zero (p : ℝ) (cpos cneg : ℝ≥0) :
    stableLevyMeasure p cpos cneg {0} = 0 := by
  rw [stableLevyMeasure, withDensity_apply _ (measurableSet_singleton 0)]
  exact setLIntegral_measure_zero _ _ (measure_singleton 0)

/-- The stable Lévy measure with both constants zero is zero. -/
lemma stableLevyMeasure_zero_zero (p : ℝ) : stableLevyMeasure p 0 0 = 0 := by
  apply Measure.ext
  intro A hA
  simp [stableLevyMeasure]

/-- The multiple by `r > 0` of a stable Lévy measure of index `p` is its image under multiplication
by `r ^ p⁻¹`. -/
lemma smul_stableLevyMeasure {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0)
    {r : ℝ≥0} (hr : 0 < r) :
    ENNReal.ofReal (r : ℝ) • stableLevyMeasure p cpos cneg =
      (stableLevyMeasure p cpos cneg).map (((r : ℝ) ^ p⁻¹) • ·) := by
  let s : ℝ := (r : ℝ) ^ p⁻¹
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : 0 < s := Real.rpow_pos_of_pos hrR _
  have hrs : (r : ℝ) = s ^ p := by
    dsimp [s]
    rw [← Real.rpow_mul hrR.le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  apply eq_of_tail
  · rw [Measure.smul_apply, stableLevyMeasure_singleton_zero, smul_zero]
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpre : (s • ·) ⁻¹' ({0} : Set ℝ) = {0} := by
      ext x
      simp [hs.ne']
    rw [hpre, stableLevyMeasure_singleton_zero]
  · intro x hx
    have hpow : (x / s) ^ (-p) = (r : ℝ) * x ^ (-p) := by
      rw [Real.div_rpow hx.le hs.le, Real.rpow_neg hs.le, ← hrs, div_inv_eq_mul]
      ring
    have hpre : (s • ·) ⁻¹' Set.Ioi x = Set.Ioi (x / s) := by
      change (s * ·) ⁻¹' Set.Ioi x = Set.Ioi (x / s)
      exact Set.preimage_const_mul_Ioi₀ _ hs
    rw [Measure.smul_apply, Measure.map_apply (by fun_prop) measurableSet_Ioi, hpre,
      stableLevyMeasure_Ioi hp _ _ hx, stableLevyMeasure_Ioi hp _ _ (div_pos hx hs), hpow, smul_eq_mul,
      ← ENNReal.ofReal_mul hrR.le]
    congr 1
    ring
  · intro x hx
    have hxs : x / s < 0 := div_neg_of_neg_of_pos hx hs
    have hpow : |x / s| ^ (-p) = (r : ℝ) * |x| ^ (-p) := by
      rw [abs_of_neg hxs, abs_of_neg hx]
      have hpowpos : ((-x) / s) ^ (-p) = (r : ℝ) * (-x) ^ (-p) := by
        rw [Real.div_rpow (neg_nonneg.mpr hx.le) hs.le, Real.rpow_neg hs.le, ← hrs, div_inv_eq_mul]
        ring
      simpa [neg_div] using hpowpos
    have hpre : (s • ·) ⁻¹' Set.Iio x = Set.Iio (x / s) := by
      change (s * ·) ⁻¹' Set.Iio x = Set.Iio (x / s)
      exact Set.preimage_const_mul_Iio₀ _ hs
    rw [Measure.smul_apply, Measure.map_apply (by fun_prop) measurableSet_Iio, hpre,
      stableLevyMeasure_Iio hp _ _ hx, stableLevyMeasure_Iio hp _ _ hxs, hpow, smul_eq_mul,
      ← ENNReal.ofReal_mul hrR.le]
    congr 1
    ring
  · intro x hx
    rw [Measure.smul_apply, smul_eq_mul, stableLevyMeasure_Ioi hp _ _ hx]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  · intro x hx
    rw [Measure.smul_apply, smul_eq_mul, stableLevyMeasure_Iio hp _ _ hx]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne

end Kallenberg.Internal.LevyProcesses
