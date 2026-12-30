/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import Mathlib.NumberTheory.Real.Irrational

/-! # Auxiliary results: the definitions for measures on the line and the half-line

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Checks of the definitions of measures on the line and the half-line -/

/-- The shift `x ↦ x - t` on `ℝ` is a measurable embedding. -/
private lemma measurableEmbedding_real_sub (t : ℝ) :
    MeasurableEmbedding (fun x : ℝ ↦ x - t) := by
  have h : (fun x : ℝ ↦ x - t) = (fun x : ℝ ↦ x + (-t)) := rfl
  rw [h]
  simpa only [Homeomorph.coe_addRight] using
    (Homeomorph.measurableEmbedding (Homeomorph.addRight (-t)))

/-- Check of `Measure.futureFrom`: the measure of `B ⊆ [0, ∞)` is `ξ (B + t)`. It is also the image
of `ξ` under `x ↦ x - t`, restricted to `[0, ∞)`. -/
theorem futureFrom_apply (ξ : Measure ℝ) (t : ℝ) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    ξ.futureFrom t B = ξ ((fun x : ℝ≥0 ↦ (x : ℝ) + t) '' B) ∧
      ξ.futureFrom t = (ξ.map fun x ↦ x - t).comap ((↑) : ℝ≥0 → ℝ) := by
  constructor
  · rw [Measure.futureFrom, Measure.comap_apply (fun x : ℝ≥0 ↦ (x : ℝ) + t)
      (measurableEmbedding_coe_nnreal_add_const t).injective
      (fun s hs ↦ (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hs) ξ hB]
  · ext B' _
    rw [Measure.futureFrom, MeasurableEmbedding.comap_apply (measurableEmbedding_coe_nnreal_add_const t) _ B',
      MeasurableEmbedding.comap_apply measurableEmbedding_coe_nnreal_real _ B',
      MeasurableEmbedding.map_apply (measurableEmbedding_real_sub t) ξ ((↑) '' B')]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hy0 : 0 ≤ y - t := by
        have hx0 : (0 : ℝ) ≤ (x : ℝ) := x.coe_nonneg
        linarith
      refine ⟨⟨y - t, hy0⟩, ?_, rfl⟩
      have hx_eq : (⟨y - t, hy0⟩ : ℝ≥0) = x := by
        apply Subtype.ext
        change y - t = (x : ℝ)
        rw [← hxy]
        ring
      rw [hx_eq]
      exact hx
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      rw [hxy]
      ring

/-- Check of `Measure.futureFrom`: a point at `x ≥ t` is seen from `t` at `x - t`, and a point at
`x < t` is not seen. -/
theorem futureFrom_dirac (x t : ℝ) :
    (t ≤ x → (Measure.dirac x).futureFrom t = Measure.dirac (x - t).toNNReal) ∧
      (x < t → (Measure.dirac x).futureFrom t = 0) := by
  constructor
  · intro htx
    ext B hB
    rw [Measure.futureFrom,
      MeasurableEmbedding.comap_apply (measurableEmbedding_coe_nnreal_add_const t) _ B,
      Measure.dirac_apply' _ ((measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB),
      Measure.dirac_apply' _ hB]
    have hx_eq : (fun z : ℝ≥0 ↦ (z : ℝ) + t) (x - t).toNNReal = x := by
      dsimp only
      rw [Real.coe_toNNReal (x - t) (sub_nonneg.mpr htx)]
      ring
    have himg : x ∈ (fun z : ℝ≥0 ↦ (z : ℝ) + t) '' B ↔ (x - t).toNNReal ∈ B := by
      constructor
      · rintro ⟨z, hz, hzx⟩
        have hz_eq : z = (x - t).toNNReal := by
          apply NNReal.coe_injective
          rw [Real.coe_toNNReal (x - t) (sub_nonneg.mpr htx)]
          linarith
        rwa [hz_eq] at hz
      · intro hmem
        exact ⟨(x - t).toNNReal, hmem, hx_eq⟩
    by_cases hmem : (x - t).toNNReal ∈ B
    · have hxmem : x ∈ (fun z : ℝ≥0 ↦ (z : ℝ) + t) '' B := himg.mpr hmem
      simp [Set.indicator, hmem, hxmem]
    · have hxnot : x ∉ (fun z : ℝ≥0 ↦ (z : ℝ) + t) '' B := fun hc => hmem (himg.mp hc)
      simp [Set.indicator, hmem, hxnot]
  · intro hxt
    ext B hB
    rw [Measure.futureFrom,
      MeasurableEmbedding.comap_apply (measurableEmbedding_coe_nnreal_add_const t) _ B,
      Measure.dirac_apply' _ ((measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB)]
    have hnot : x ∉ (fun z : ℝ≥0 ↦ (z : ℝ) + t) '' B := by
      rintro ⟨z, -, hzx⟩
      have hz0 : (0 : ℝ) ≤ (z : ℝ) := z.coe_nonneg
      linarith
    simp [Set.indicator, hnot]

/-- Translation preserves Lebesgue measure on `ℝ` as a pullback. -/
private lemma comap_add_right_volume_eq (t : ℝ) :
    (volume : Measure ℝ).comap (fun x : ℝ ↦ x + t) = volume := by
  have hadd : MeasurableEmbedding (fun x : ℝ ↦ x + t) := by
    simpa only [Homeomorph.coe_addRight] using
      (Homeomorph.measurableEmbedding (Homeomorph.addRight t))
  ext B hB
  rw [MeasurableEmbedding.comap_apply hadd volume B]
  have hmap : Measure.map (fun x : ℝ ↦ x + t) (volume : Measure ℝ) = volume :=
    (measurePreserving_add_right (volume : Measure ℝ) t).map_eq
  have hpre : (fun x : ℝ ↦ x + t) ⁻¹' ((fun x : ℝ ↦ x + t) '' B) = B :=
    Set.preimage_image_eq B hadd.injective
  calc
    volume ((fun x : ℝ ↦ x + t) '' B)
        = (Measure.map (fun x : ℝ ↦ x + t) volume) ((fun x : ℝ ↦ x + t) '' B) := by rw [hmap]
    _ = volume ((fun x : ℝ ↦ x + t) ⁻¹' ((fun x : ℝ ↦ x + t) '' B)) := by
          rw [MeasurableEmbedding.map_apply hadd volume]
    _ = volume B := by rw [hpre]

/-- Check of `Measure.futureFrom`: Lebesgue measure on `ℝ` gives Lebesgue measure on `[0, ∞)`, from
every time `t`. -/
theorem futureFrom_volume (t : ℝ) : (volume : Measure ℝ).futureFrom t = lebesgueNNReal := by
  have hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := measurableEmbedding_coe_nnreal_real
  have hadd : MeasurableEmbedding (fun x : ℝ ↦ x + t) := by
    simpa only [Homeomorph.coe_addRight] using
      (Homeomorph.measurableEmbedding (Homeomorph.addRight t))
  have h := Measure.comap_comap (f := ((↑) : ℝ≥0 → ℝ)) (g := fun x : ℝ ↦ x + t)
    (fun s hs ↦ hcoe.measurableSet_image.mpr hs) hadd.injective
    (fun s hs ↦ hadd.measurableSet_image.mpr hs) (volume : Measure ℝ)
  rw [comap_add_right_volume_eq t] at h
  simpa [Measure.futureFrom, lebesgueNNReal, Function.comp_def] using h.symm

/-- Check of `IsStationaryOnHalfLine`: Lebesgue measure, as a constant random measure, is
stationary, and the Dirac mass at `1` is not. -/
theorem isStationaryOnHalfLine_volume_and_not_dirac {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsStationaryOnHalfLine (fun _ : Ω ↦ (volume : Measure ℝ)) P ∧
      ¬ IsStationaryOnHalfLine (fun _ : Ω ↦ Measure.dirac (1 : ℝ)) P := by
  constructor
  · intro t
    refine ⟨aemeasurable_const, aemeasurable_const, ?_⟩
    simp only [futureFrom_volume, Measure.map_const, measure_univ, one_smul]
  · intro h
    have h2 := h 2
    have hf2 : (Measure.dirac (1 : ℝ)).futureFrom ((2 : ℝ≥0) : ℝ) = 0 := by
      simpa using (futureFrom_dirac 1 (2 : ℝ)).2 (by norm_num)
    have hf0 : (Measure.dirac (1 : ℝ)).futureFrom (0 : ℝ) = Measure.dirac (1 : ℝ≥0) := by
      have h := (futureFrom_dirac 1 (0 : ℝ)).1 (by norm_num)
      simpa using h
    have hmap := h2.map_eq
    simp only [Measure.map_const, measure_univ, one_smul] at hmap
    rw [hf2, hf0] at hmap
    let s : Set (Measure ℝ≥0) := {μ : Measure ℝ≥0 | μ {1} = 0}
    have hs : MeasurableSet s :=
      (Measure.measurable_coe (measurableSet_singleton (1 : ℝ≥0)))
        (measurableSet_singleton (0 : ℝ≥0∞))
    have hval := congrArg (fun m : Measure (Measure ℝ≥0) ↦ m s) hmap
    rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs] at hval
    have h0mem : (0 : Measure ℝ≥0) ∈ s := by simp [s]
    have h1not : Measure.dirac (1 : ℝ≥0) ∉ s := by
      simp [s, Measure.dirac_apply_of_mem (Set.mem_singleton (1 : ℝ≥0))]
    simp [Set.indicator, h0mem, h1not] at hval

/-- The subgroup `a ℤ` of `ℝ` is closed. -/
private lemma isClosed_zmultiples_real (a : ℝ) :
    IsClosed (AddSubgroup.zmultiples a : Set ℝ) :=
  AddSubgroup.isClosed_of_discreteTopology

/-- No subgroup of the form `a ℤ` equals `ℝ`. -/
private lemma zmultiples_ne_univ (a : ℝ) :
    (AddSubgroup.zmultiples a : Set ℝ) ≠ Set.univ := by
  intro huniv
  by_cases ha : a = 0
  · have hmem : (1 : ℝ) ∈ AddSubgroup.zmultiples a := by
      have h : (1 : ℝ) ∈ (AddSubgroup.zmultiples a : Set ℝ) := by
        rw [huniv]; trivial
      exact h
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    subst ha
    simp at hk
  · have hmem : a / 2 ∈ AddSubgroup.zmultiples a := by
      have h : a / 2 ∈ (AddSubgroup.zmultiples a : Set ℝ) := by
        rw [huniv]; trivial
      exact h
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    rcases hmem with ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk_real : (k : ℝ) = 1 / 2 := by
      have := congrArg (fun x : ℝ ↦ x / a) hk
      field_simp [ha] at this
      linarith
    have h2k_real : ((2 * k : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h2k_int : (2 * k : ℤ) = 1 := by exact_mod_cast h2k_real
    omega

/-- A probability measure of mass one on `a ℤ` is supported in `a ℤ`. -/
private lemma support_subset_zmultiples_of_measure_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ}
    (h : μ (AddSubgroup.zmultiples a : Set ℝ) = 1) :
    μ.support ⊆ (AddSubgroup.zmultiples a : Set ℝ) := by
  apply Measure.support_subset_of_isClosed (isClosed_zmultiples_real a)
  rw [mem_ae_iff]
  have hsum := measure_add_measure_compl (μ := μ) (s := (AddSubgroup.zmultiples a : Set ℝ))
    (isClosed_zmultiples_real a).measurableSet
  rw [measure_univ, h] at hsum
  by_contra hne
  have hlt : (1 : ℝ≥0∞) < 1 + μ (AddSubgroup.zmultiples a : Set ℝ)ᶜ :=
    ENNReal.lt_add_right ENNReal.one_ne_top hne
  rw [hsum] at hlt
  exact (lt_irrefl _) hlt

/-- A probability measure supported in `a ℤ` has mass one on `a ℤ`. -/
private lemma measure_zmultiples_eq_one_of_support_subset (μ : Measure ℝ) [IsProbabilityMeasure μ] {a : ℝ}
    (h : μ.support ⊆ (AddSubgroup.zmultiples a : Set ℝ)) :
    μ (AddSubgroup.zmultiples a : Set ℝ) = 1 := by
  have hcompl : μ (AddSubgroup.zmultiples a : Set ℝ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr h) Measure.measure_compl_support
  have hsum := measure_add_measure_compl (μ := μ) (s := (AddSubgroup.zmultiples a : Set ℝ))
    (isClosed_zmultiples_real a).measurableSet
  rw [hcompl, add_zero, measure_univ] at hsum
  exact hsum

/-- Check of `Measure.IsNonArithmetic`: a law is non-arithmetic iff it is not carried by a set
`a ℤ`. The case `a = 0` is the Dirac mass at `0`. -/
theorem isNonArithmetic_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ.IsNonArithmetic ↔ ∀ a : ℝ, μ (AddSubgroup.zmultiples a : Set ℝ) ≠ 1 := by
  constructor
  · intro hna a ha
    have hsupp : μ.support ⊆ (AddSubgroup.zmultiples a : Set ℝ) :=
      support_subset_zmultiples_of_measure_eq_one μ ha
    have hsub : (AddSubgroup.closure μ.support : AddSubgroup ℝ) ≤ AddSubgroup.zmultiples a :=
      (AddSubgroup.closure_le (AddSubgroup.zmultiples a)).mpr hsupp
    have huniv : (Set.univ : Set ℝ) ⊆ (AddSubgroup.zmultiples a : Set ℝ) := by
      rw [← dense_iff_closure_eq.mp hna]
      exact (closure_mono hsub).trans (by rw [(isClosed_zmultiples_real a).closure_eq])
    exact zmultiples_ne_univ a (Set.Subset.antisymm (Set.subset_univ _) huniv)
  · intro hna
    by_contra hnot
    rcases (AddSubgroup.dense_or_isCyclic (AddSubgroup.closure μ.support)).resolve_left hnot with hcyc
    rcases (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top (AddSubgroup.closure μ.support)).mp hcyc with ⟨g, hg⟩
    have hsupp : μ.support ⊆ (AddSubgroup.zmultiples g : Set ℝ) := by
      rw [hg]
      exact AddSubgroup.subset_closure
    exact hna g (measure_zmultiples_eq_one_of_support_subset μ hsupp)

/-- `2⁻¹ + 2⁻¹ = 1` in `[0, ∞]`. -/
private lemma two_inv_add_two_inv_ennreal : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
  rw [← ENNReal.coe_inv_two, ← ENNReal.coe_add]
  norm_num

/-- `2⁻¹ ≠ 1` in `[0, ∞]`. -/
private lemma two_inv_ennreal_ne_one : (2⁻¹ : ℝ≥0∞) ≠ 1 := by
  rw [← ENNReal.coe_inv_two]
  norm_num

/-- The uniform law on `{1, √2}` is a probability measure. -/
private lemma isProbabilityMeasure_half_dirac_one_sqrt_two :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac √2) where
  measure_univ := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ (1 : ℝ)),
      Measure.dirac_apply_of_mem (Set.mem_univ (√2 : ℝ))]
    simp only [smul_eq_mul, mul_one]
    exact two_inv_add_two_inv_ennreal

/-- Check of `Measure.IsNonArithmetic`: the uniform law on `{1, √2}` is non-arithmetic, although it
is carried by a shifted proper closed subgroup. -/
theorem isNonArithmetic_one_sqrt_two :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2).IsNonArithmetic ∧
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2)
        {x | x - 1 ∈ AddSubgroup.zmultiples (√2 - 1)} = 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2
  have : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_one_sqrt_two
  change μ.IsNonArithmetic ∧ μ {x | x - 1 ∈ AddSubgroup.zmultiples (√2 - 1)} = 1
  constructor
  · rw [isNonArithmetic_iff μ]
    intro a ha
    let s : Set ℝ := (AddSubgroup.zmultiples a : Set ℝ)
    have h1mem : (1 : ℝ) ∈ s := by
      by_contra h1
      by_cases h2 : (√2 : ℝ) ∈ s
      · have hμ : μ s = 2⁻¹ := by
          simp [μ, s, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, h1, h2]
        rw [ha] at hμ
        exact two_inv_ennreal_ne_one hμ.symm
      · have hμ : μ s = 0 := by
          simp [μ, s, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, h1, h2]
        rw [ha] at hμ
        exact one_ne_zero hμ
    have h2mem : (√2 : ℝ) ∈ s := by
      by_contra h2
      by_cases h1 : (1 : ℝ) ∈ s
      · have hμ : μ s = 2⁻¹ := by
          simp [μ, s, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, h1, h2]
        rw [ha] at hμ
        exact two_inv_ennreal_ne_one hμ.symm
      · have hμ : μ s = 0 := by
          simp [μ, s, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply, h1, h2]
        rw [ha] at hμ
        exact one_ne_zero hμ
    have h1mem' : (1 : ℝ) ∈ AddSubgroup.zmultiples a := h1mem
    have h2mem' : (√2 : ℝ) ∈ AddSubgroup.zmultiples a := h2mem
    rw [AddSubgroup.mem_zmultiples_iff] at h1mem' h2mem'
    rcases h1mem' with ⟨k1, hk1⟩
    rcases h2mem' with ⟨k2, hk2⟩
    rw [zsmul_eq_mul] at hk1 hk2
    have hk1_ne : (k1 : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hk1
      exact zero_ne_one hk1
    have hmul : (k1 : ℝ) * √2 = (k2 : ℝ) := by
      calc (k1 : ℝ) * √2 = (k1 : ℝ) * ((k2 : ℝ) * a) := by rw [← hk2]
        _ = (k2 : ℝ) * ((k1 : ℝ) * a) := by ring
        _ = (k2 : ℝ) := by rw [hk1, mul_one]
    have hsqrt : √2 = (k2 : ℝ) / (k1 : ℝ) := by
      rw [eq_div_iff hk1_ne, mul_comm]
      exact hmul
    exact irrational_sqrt_two.ne_rational k2 k1 hsqrt
  · let t : Set ℝ := {x | x - 1 ∈ AddSubgroup.zmultiples (√2 - 1)}
    have h1t : (1 : ℝ) ∈ t := by
      show (1 : ℝ) - 1 ∈ AddSubgroup.zmultiples (√2 - 1)
      rw [sub_self]
      exact AddSubgroup.zero_mem _
    have h2t : (√2 : ℝ) ∈ t := by
      show √2 - 1 ∈ AddSubgroup.zmultiples (√2 - 1)
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
    have hval : μ t = 1 := by
      simp [μ, h1t, h2t, two_inv_add_two_inv_ennreal]
    exact hval

/-! ### Checks of the extended mean -/

/-- A difference of extended nonnegative reals is `⊤` exactly when the first is `∞` and the second
is finite. -/
private lemma ereal_sub_eq_top_iff (a b : ℝ≥0∞) :
    ((a : EReal) - (b : EReal)) = ⊤ ↔ a = ∞ ∧ b ≠ ∞ := by
  constructor
  · intro htop
    have hb : b ≠ ∞ := by
      intro hb
      rw [hb, EReal.coe_ennreal_top, EReal.sub_top] at htop
      exact (by simp : (⊥ : EReal) ≠ ⊤) htop
    refine ⟨?_, hb⟩
    by_contra ha
    rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub] at htop
    exact EReal.coe_ne_top _ htop
  · rintro ⟨ha, hb⟩
    rw [ha, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hb, EReal.top_sub_coe]

/-- A difference of extended nonnegative reals is `⊥` exactly when the second is `∞`. -/
private lemma ereal_sub_eq_bot_iff (a b : ℝ≥0∞) :
    ((a : EReal) - (b : EReal)) = ⊥ ↔ b = ∞ := by
  constructor
  · intro hbot
    by_contra hb
    by_cases ha : a = ∞
    · rw [ha, EReal.coe_ennreal_top, ← EReal.coe_ennreal_toReal hb, EReal.top_sub_coe] at hbot
      exact (by simp : (⊤ : EReal) ≠ ⊥) hbot
    · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub] at hbot
      exact EReal.coe_ne_bot _ hbot
  · intro hb
    rw [hb, EReal.coe_ennreal_top, EReal.sub_top]

/-- Check of `Measure.extMean`: it is the usual mean of an integrable law. It is `∞` iff only the
positive part has an infinite mean, and it is `-∞` as soon as the negative part has an infinite
mean. -/
theorem extMean_spec (μ : Measure ℝ) :
    (Integrable (fun x : ℝ ↦ x) μ → μ.extMean = ((∫ x, x ∂μ : ℝ) : EReal)) ∧
      (μ.extMean = ⊤ ↔ ∫⁻ x, ENNReal.ofReal x ∂μ = ∞ ∧ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞) ∧
      (μ.extMean = ⊥ ↔ ∫⁻ x, ENNReal.ofReal (-x) ∂μ = ∞) := by
  constructor
  · intro hf
    set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
    set B : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-x) ∂μ
    have hA : A ≠ ∞ := (Integrable.lintegral_lt_top hf).ne
    have hB : B ≠ ∞ := (Integrable.lintegral_lt_top hf.neg).ne
    rw [Measure.extMean, ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB, ← EReal.coe_sub]
    congr 1
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf).symm
  constructor
  · exact ereal_sub_eq_top_iff (∫⁻ x, ENNReal.ofReal x ∂μ) (∫⁻ x, ENNReal.ofReal (-x) ∂μ)
  · exact ereal_sub_eq_bot_iff (∫⁻ x, ENNReal.ofReal x ∂μ) (∫⁻ x, ENNReal.ofReal (-x) ∂μ)

/-! ### Checks of vague convergence -/

/-- For a locally finite measure and a continuous compactly supported nonnegative test function,
convergence of real integrals is equivalent to convergence of lower Lebesgue integrals. -/
private lemma tendsto_integral_iff_tendsto_lintegral {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [BorelSpace E] {l : Filter ι} {μ : ι → Measure E} [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    {ν : Measure E} [IsFiniteMeasureOnCompacts ν] {f : E → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hf0 : ∀ x, 0 ≤ f x) :
    Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) ↔
      Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μ i) l (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) := by
  have key (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] :
      ENNReal.ofReal (∫ x, f x ∂ρ) = ∫⁻ x, ENNReal.ofReal (f x) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal (hf.integrable_of_hasCompactSupport hfc)
      (Eventually.of_forall hf0)
  have key' (ρ : Measure E) [IsFiniteMeasureOnCompacts ρ] :
      (∫⁻ x, ENNReal.ofReal (f x) ∂ρ).toReal = ∫ x, f x ∂ρ := by
    rw [← key ρ, ENNReal.toReal_ofReal (integral_nonneg hf0)]
  constructor
  · intro h
    have h1 : Tendsto (fun i ↦ ENNReal.ofReal (∫ x, f x ∂μ i)) l
        (𝓝 (ENNReal.ofReal (∫ x, f x ∂ν))) := ENNReal.tendsto_ofReal h
    simpa only [key] using h1
  · intro h
    have hfin : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≠ ∞ :=
      (Integrable.lintegral_lt_top (hf.integrable_of_hasCompactSupport hfc)).ne
    have h1 : Tendsto (fun i ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂μ i).toReal) l
        (𝓝 ((∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal)) :=
      (ENNReal.continuousAt_toReal hfin).tendsto.comp h
    simpa only [key'] using h1

/-- Check of `Measure.TendstoVaguely`: on `ℝᵈ`, for locally finite measures, it is the vague
convergence of Chapter 6. -/
theorem tendstoVaguelyEuclidean_iff_tendstoVaguely {d : ℕ} (μ : ℕ → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :
    TendstoVaguelyEuclidean μ ν ↔ Measure.TendstoVaguely
      (fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) atTop (ν : Measure (EuclideanSpace ℝ (Fin d))) := by
  have : ∀ n, IsFiniteMeasureOnCompacts (μ n : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ ⟨fun K hK ↦ (μ n).2.measure_lt_top_of_isBounded hK.isBounded⟩
  have : IsFiniteMeasureOnCompacts (ν : Measure (EuclideanSpace ℝ (Fin d))) :=
    ⟨fun K hK ↦ ν.2.measure_lt_top_of_isBounded hK.isBounded⟩
  constructor
  · intro hv f hf hfc hf0
    exact (tendsto_integral_iff_tendsto_lintegral hf hfc hf0).mp (hv f hf hfc hf0)
  · intro hv f hf hfc hf0
    exact (tendsto_integral_iff_tendsto_lintegral hf hfc hf0).mpr (hv f hf hfc hf0)

/-- Convergence in distribution of constant real-valued functions is convergence of the constants.
-/
private lemma tendstoInDistribution_const_iff {ι Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    {c : ι → ℝ} {d : ℝ} :
    TendstoInDistribution (fun i (_ : Ω) ↦ c i) l (fun _ : Ω' ↦ d) (fun _ : ι ↦ P) P' ↔
      Tendsto c l (𝓝 d) := by
  have hterm (i : ι) :
      (⟨P.map (fun _ : Ω ↦ c i), inferInstance⟩ : ProbabilityMeasure ℝ) = diracProba (c i) := by
    apply Subtype.ext
    change P.map (fun _ : Ω ↦ c i) = Measure.dirac (c i)
    rw [Measure.map_const, measure_univ, one_smul]
  have hlim :
      (⟨P'.map (fun _ : Ω' ↦ d), inferInstance⟩ : ProbabilityMeasure ℝ) = diracProba d := by
    apply Subtype.ext
    change P'.map (fun _ : Ω' ↦ d) = Measure.dirac d
    rw [Measure.map_const, measure_univ, one_smul]
  have hdirac_iff :
      Tendsto (fun i ↦ diracProba (c i)) l (𝓝 (diracProba d)) ↔ Tendsto c l (𝓝 d) := by
    have hfun : (fun i ↦ diracProba (c i)) = diracProba ∘ c := rfl
    rw [hfun, ← tendsto_map'_iff, tendsto_diracProba_iff_tendsto, tendsto_map'_iff]
    rfl
  constructor
  · intro h
    have ht := h.tendsto
    rw [hlim] at ht
    have ht' : Tendsto (fun i ↦ diracProba (c i)) l (𝓝 (diracProba d)) :=
      Filter.Tendsto.congr' (Eventually.of_forall hterm) ht
    exact hdirac_iff.mp ht'
  · intro hc
    have hdirac : Tendsto (fun i ↦ diracProba (c i)) l (𝓝 (diracProba d)) :=
      hdirac_iff.mpr hc
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_const, ?_⟩
    rw [hlim]
    exact Filter.Tendsto.congr' (Eventually.of_forall fun i ↦ (hterm i).symm) hdirac

/-- Check of `TendstoVaguelyInDistribution`: for deterministic, locally finite measures it is vague
convergence. -/
theorem tendstoVaguelyInDistribution_const_iff {ι Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l : Filter ι}
    (μ : ι → Measure ℝ≥0) [∀ i, IsLocallyFiniteMeasure (μ i)] (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] :
    TendstoVaguelyInDistribution (fun i (_ : Ω) ↦ μ i) l (fun _ : Ω' ↦ ν) P P' ↔
      Measure.TendstoVaguely μ l ν := by
  have : ∀ i, IsFiniteMeasureOnCompacts (μ i) :=
    fun i ↦ isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
  have : IsFiniteMeasureOnCompacts ν :=
    isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
  constructor
  · intro h f hf hfc hf0
    have h1 : Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) :=
      (tendstoInDistribution_const_iff (c := fun i ↦ ∫ x, f x ∂μ i)
        (d := ∫ x, f x ∂ν)).mp (h f hf hfc hf0)
    exact (tendsto_integral_iff_tendsto_lintegral hf hfc hf0).mp h1
  · intro h f hf hfc hf0
    have h1 : Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μ i) l
        (𝓝 (∫⁻ x, ENNReal.ofReal (f x) ∂ν)) := h f hf hfc hf0
    have h2 : Tendsto (fun i ↦ ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂ν)) :=
      (tendsto_integral_iff_tendsto_lintegral hf hfc hf0).mpr h1
    exact (tendstoInDistribution_const_iff (c := fun i ↦ ∫ x, f x ∂μ i)
      (d := ∫ x, f x ∂ν)).mpr h2

end Kallenberg.Internal.Renewal
