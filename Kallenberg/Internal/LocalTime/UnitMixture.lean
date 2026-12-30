/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.PathScaling
public import Kallenberg.Internal.LocalTime.BrownianLengths
public import Kallenberg.Internal.LocalTime.BrownianSymmetry
public import Kallenberg.Internal.LocalTime.BrownianSupport
public import Kallenberg.Internal.LocalTime.MarkTests
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Normalize paths by their own lifetimes

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.UnitExcursions`.

A path `w` is described by the pair of its lifetime `UnitMixture.d w` and of the path
`UnitMixture.N w`, scaled to the lifetime one. Under the normalized excursion law of Brownian motion
the two are independent, in the sense that the joint law is a product measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Lifetime and normalized path -/

/-- The Borel lifetime of a real path: the supremum of the times of a countable dense set at which
the path is not `0`. On the excursion paths from `0` it is the excursion length, see
`UnitMixture.d_eq_excursionLength`. -/
noncomputable def UnitMixture.d (w : CadlagPath ℝ) : ℝ≥0∞ := lifetime 0 w

/-- The path `w` scaled by the inverse of its lifetime. If the lifetime is `0` or `∞`, it is the
path `0`. -/
noncomputable def UnitMixture.N (w : CadlagPath ℝ) : CadlagPath ℝ := w.brownianScale (UnitMixture.d w).toNNReal⁻¹

/-- The lifetime is a measurable function of the path. -/
theorem UnitMixture.measurable_d : Measurable UnitMixture.d := measurable_lifetime 0

/-- The normalized path is a measurable function of the path. -/
theorem UnitMixture.measurable_N : Measurable UnitMixture.N :=
  measurable_scale.comp (UnitMixture.measurable_d.ennreal_toNNReal.inv.prodMk measurable_id)

/-- On the excursion paths from `0` the lifetime is the excursion length. -/
theorem UnitMixture.d_eq_excursionLength {w : CadlagPath ℝ} (hw : w ∈ excursionPaths 0) : UnitMixture.d w = w.excursionLength 0 :=
  lifetime_eq_excursionLength hw

/-- Scaling an excursion path by `r > 0` multiplies its lifetime by `r`. -/
theorem UnitMixture.d_brownianScale {r : ℝ≥0} (hr : 0 < r) {w : CadlagPath ℝ} (hw : w ∈ excursionPaths 0) :
    UnitMixture.d (w.brownianScale r) = r * UnitMixture.d w := by
  have h := excursionLength_brownianScale hr w
  rw [UnitMixture.d_eq_excursionLength hw, UnitMixture.d_eq_excursionLength (h.1.2 hw), h.2.1]

/-- Scaling an excursion path by `r > 0` does not change the normalized path. -/
theorem UnitMixture.N_brownianScale {r : ℝ≥0} (hr : 0 < r) {w : CadlagPath ℝ} (hw : w ∈ excursionPaths 0) :
    UnitMixture.N (w.brownianScale r) = UnitMixture.N w := by
  unfold UnitMixture.N
  rw [UnitMixture.d_brownianScale hr hw, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  rcases eq_or_ne (UnitMixture.d w).toNNReal 0 with h | h
  · rw [h, mul_zero, inv_zero]
    ext t
    simp [CadlagPath.brownianScale]
  · have h' : 0 < (UnitMixture.d w).toNNReal := pos_iff_ne_zero.2 h
    rw [scale_mul hr (inv_pos.2 (mul_pos hr h')), mul_inv, mul_inv_cancel_left₀ hr.ne']

/-- A path with positive finite lifetime is recovered from its lifetime and its normalized path. -/
theorem UnitMixture.brownianScale_d_N {w : CadlagPath ℝ} (h0 : UnitMixture.d w ≠ 0) (htop : UnitMixture.d w ≠ ∞) :
    (UnitMixture.N w).brownianScale (UnitMixture.d w).toNNReal = w := by
  have h := (excursionLength_brownianScale (inv_pos.2 (ENNReal.toNNReal_pos h0 htop)) w).2.2
  rwa [inv_inv] at h

/-- The normalized path of an excursion path of finite length is an excursion path of length one. -/
theorem UnitMixture.N_mem_excursionPathsOfLength {w : CadlagPath ℝ} (hw : w ∈ excursionPaths 0) (htop : UnitMixture.d w ≠ ∞) :
    UnitMixture.N w ∈ excursionPathsOfLength 0 1 := by
  have hd := UnitMixture.d_eq_excursionLength hw
  have h0 : UnitMixture.d w ≠ 0 := hd ▸ hw.1.ne'
  have hpos := ENNReal.toNNReal_pos h0 htop
  have h := excursionLength_brownianScale (inv_pos.2 hpos) w
  refine ⟨h.1.2 hw, h.2.1.trans ?_⟩
  rw [← hd, ENNReal.coe_inv hpos.ne', ENNReal.coe_toNNReal htop, ENNReal.inv_mul_cancel h0 htop]

/-- An excursion path of length one, scaled by `r > 0`, has the lifetime `r` and is normalized to
itself. -/
theorem UnitMixture.d_N_brownianScale_of_unit {r : ℝ≥0} (hr : 0 < r) {u : CadlagPath ℝ} (hu : u ∈ excursionPathsOfLength 0 1) :
    UnitMixture.d (u.brownianScale r) = r ∧ UnitMixture.N (u.brownianScale r) = u := by
  have h1 : UnitMixture.d u = 1 := (UnitMixture.d_eq_excursionLength hu.1).trans hu.2
  refine ⟨by rw [UnitMixture.d_brownianScale hr hu.1, h1, mul_one], ?_⟩
  have h := UnitMixture.brownianScale_d_N (w := u) (by simp [h1]) (by simp [h1])
  rw [UnitMixture.N_brownianScale hr hu.1]
  have h2 : (UnitMixture.d u).toNNReal = 1 := by simp [h1]
  rw [h2] at h
  rw [← h]
  ext t
  simp [CadlagPath.brownianScale, UnitMixture.N, h2]

/-! ### The mixing measure -/

/-- The measure `(2 π)^{-1/2} r^{-3/2} dr` on `[0, ∞)`, the mixing measure of
`brownianScaleMixture`. -/
noncomputable def UnitMixture.mixingMeasure : Measure ℝ≥0 :=
  lebesgueNNReal.withDensity fun r ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (r : ℝ) ^ (-(3 / 2) : ℝ))

/-- The mixing measure is σ-finite. -/
theorem UnitMixture.sigmaFinite_mixingMeasure : SigmaFinite UnitMixture.mixingMeasure := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  unfold UnitMixture.mixingMeasure
  infer_instance

/-- The mixing measure does not charge `0`. -/
theorem UnitMixture.mixingMeasure_zero : UnitMixture.mixingMeasure {0} = 0 :=
  withDensity_absolutelyContinuous _ _ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)

/-- The mixing measure of `(b, ∞)` as an integral over the real line. -/
private lemma mixingMeasure_Ioi_eq (b : ℝ≥0) :
    UnitMixture.mixingMeasure (Set.Ioi b) =
      ∫⁻ x in Set.Ioi (b : ℝ), ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * x ^ (-(3 / 2) : ℝ)) := by
  have hf : Measurable fun x : ℝ ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * x ^ (-(3 / 2) : ℝ)) := by fun_prop
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioi (b : ℝ) = Set.Ioi b := by
    ext x
    simp
  have hsub : Set.Ioi (b : ℝ) ∩ Set.Ici 0 = Set.Ioi (b : ℝ) :=
    Set.inter_eq_left.2 fun x hx ↦ b.coe_nonneg.trans (le_of_lt hx)
  have h := setLIntegral_map (μ := lebesgueNNReal) (measurableSet_Ioi (a := (b : ℝ))) hf measurable_coe_nnreal_real
  rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe, hpre, Measure.restrict_restrict measurableSet_Ioi, hsub] at h
  rw [UnitMixture.mixingMeasure, withDensity_apply _ measurableSet_Ioi, h]

/-- The mixing measure of `(b, ∞)` is finite for `b > 0`. -/
theorem UnitMixture.mixingMeasure_Ioi_ne_top {b : ℝ≥0} (hb : 0 < b) : UnitMixture.mixingMeasure (Set.Ioi b) ≠ ∞ := by
  rw [mixingMeasure_Ioi_eq]
  have h : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2) : ℝ)) (Set.Ioi (b : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (NNReal.coe_pos.2 hb)
  exact (Integrable.lintegral_lt_top (h.const_mul (√(2 * Real.pi))⁻¹)).ne

/-- The mixing measure of `(b, ∞)` is positive. -/
theorem UnitMixture.mixingMeasure_Ioi_ne_zero (b : ℝ≥0) : UnitMixture.mixingMeasure (Set.Ioi b) ≠ 0 := by
  rw [mixingMeasure_Ioi_eq]
  refine ((setLIntegral_pos_iff (by fun_prop)).2 ?_).ne'
  have hsub : Set.Ioi (b : ℝ) ⊆
      (Function.support fun x : ℝ ↦ ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * x ^ (-(3 / 2) : ℝ))) ∩ Set.Ioi (b : ℝ) := by
    refine fun x hx ↦ ⟨?_, hx⟩
    have hx0 : 0 < x := b.coe_nonneg.trans_lt hx
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  simp

/-- The scale mixture is the image of the product of the mixing measure and of `ρ` by the scaling
map. -/
theorem UnitMixture.brownianScaleMixture_eq_map (ρ : Measure (CadlagPath ℝ)) [SFinite ρ] :
    brownianScaleMixture ρ = (UnitMixture.mixingMeasure.prod ρ).map (Function.uncurry CadlagPath.brownianScale) :=
  mixture_map ρ

/-! ### Extensionality by the tails of the first coordinate -/

/-- Two measures on `[0, ∞) × E` that do not charge `{0} × E`, and that agree and are finite on the
products `(b, ∞) × A` with `b > 0`, are equal. -/
private lemma ext_of_Ioi_prod {E : Type*} [MeasurableSpace E] {μ₁ μ₂ : Measure (ℝ≥0 × E)}
    (h : ∀ b : ℝ≥0, 0 < b → ∀ A : Set E, MeasurableSet A → μ₁ (Set.Ioi b ×ˢ A) = μ₂ (Set.Ioi b ×ˢ A))
    (hfin : ∀ b : ℝ≥0, 0 < b → μ₁ (Set.Ioi b ×ˢ Set.univ) ≠ ∞)
    (h₁ : ∀ᵐ p ∂μ₁, p.1 ≠ 0) (h₂ : ∀ᵐ p ∂μ₂, p.1 ≠ 0) : μ₁ = μ₂ := by
  let s : ℕ → Set (ℝ≥0 × E) := fun n ↦ Set.Ioi ((n : ℝ≥0) + 1)⁻¹ ×ˢ Set.univ
  have hpos (n : ℕ) : 0 < ((n : ℝ≥0) + 1)⁻¹ := by positivity
  have hU : ∀ p : ℝ≥0 × E, p.1 ≠ 0 → p ∈ ⋃ n, s n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp))
    refine Set.mem_iUnion.2 ⟨n, ?_, Set.mem_univ _⟩
    rw [Set.mem_Ioi, ← NNReal.coe_lt_coe]
    simpa using hn
  rw [← Measure.restrict_eq_self_of_ae_mem (h₁.mono hU), ← Measure.restrict_eq_self_of_ae_mem (h₂.mono hU),
    Measure.restrict_iUnion_congr]
  intro n
  have hs (b : ℝ≥0) (A : Set E) : Set.Ioi b ×ˢ A ∩ s n = Set.Ioi (max b ((n : ℝ≥0) + 1)⁻¹) ×ˢ A := by
    ext p
    simp only [s, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, max_lt_iff]
    tauto
  have hrect (b : ℝ≥0) {A : Set E} (hA : MeasurableSet A) :
      μ₁.restrict (s n) (Set.Ioi b ×ˢ A) = μ₂.restrict (s n) (Set.Ioi b ×ˢ A) := by
    rw [Measure.restrict_apply (measurableSet_Ioi.prod hA), Measure.restrict_apply (measurableSet_Ioi.prod hA), hs]
    exact h _ ((hpos n).trans_le (le_max_right _ _)) A hA
  have huniv {A : Set E} (hA : MeasurableSet A) :
      μ₁.restrict (s n) (Set.univ ×ˢ A) = μ₂.restrict (s n) (Set.univ ×ˢ A) := by
    have h3 : Set.univ ×ˢ A ∩ s n = Set.Ioi ((n : ℝ≥0) + 1)⁻¹ ×ˢ A := by
      ext p
      simp only [s, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ]
      tauto
    rw [Measure.restrict_apply (MeasurableSet.univ.prod hA), Measure.restrict_apply (MeasurableSet.univ.prod hA), h3]
    exact h _ (hpos n) A hA
  have hfin₁ : IsFiniteMeasure (μ₁.restrict (s n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hfin _ (hpos n)).lt_top⟩
  refine Measure.ext_prod fun {t A} ht hA ↦ ?_
  have hmap (μ : Measure (ℝ≥0 × E)) {t : Set ℝ≥0} (ht : MeasurableSet t) :
      ((μ.restrict (Set.univ ×ˢ A)).map Prod.fst) t = μ (t ×ˢ A) := by
    rw [Measure.map_apply measurable_fst ht, Measure.restrict_apply (measurable_fst ht)]
    congr 1
    ext p
    simp
  have hmarg : ((μ₁.restrict (s n)).restrict (Set.univ ×ˢ A)).map Prod.fst = ((μ₂.restrict (s n)).restrict (Set.univ ×ˢ A)).map Prod.fst := by
    refine ext_of_generate_finite (Set.range Set.Ioi) ?_ isPiSystem_Ioi ?_ ?_
    · rw [← borel_eq_generateFrom_Ioi]
      exact BorelSpace.measurable_eq
    · rintro _ ⟨b, rfl⟩
      rw [hmap _ measurableSet_Ioi, hmap _ measurableSet_Ioi, hrect b hA]
    · rw [hmap _ .univ, hmap _ .univ, huniv hA]
  rw [← hmap _ ht, ← hmap _ ht, hmarg]

/-! ### The excursion law of Brownian motion in the coordinates `(d, N)` -/

variable {ν : Measure (CadlagPath ℝ)}

/-- Under the normalized excursion law of Brownian motion, the lifetime has the mixing measure as
law. -/
theorem UnitMixture.map_d (hν : IsBrownianExcursionLaw ν) :
    ν.map UnitMixture.d = UnitMixture.mixingMeasure.map ((↑) : ℝ≥0 → ℝ≥0∞) := by
  have hE : ∀ᵐ w ∂ν, w ∈ excursionPaths 0 := support_excursion hν
  rw [Measure.map_congr (hE.mono fun w hw ↦ UnitMixture.d_eq_excursionLength hw)]
  exact map_excursionLength_of_isBrownianExcursionLaw hν

/-- Under the normalized excursion law of Brownian motion, almost every path is an excursion path
with positive finite lifetime. -/
theorem UnitMixture.ae_good (hν : IsBrownianExcursionLaw ν) :
    ∀ᵐ w ∂ν, w ∈ excursionPaths 0 ∧ UnitMixture.d w ≠ 0 ∧ UnitMixture.d w ≠ ∞ := by
  have hE : ∀ᵐ w ∂ν, w ∈ excursionPaths 0 := support_excursion hν
  have htop : ∀ᵐ x ∂ν.map UnitMixture.d, x ≠ ∞ := by
    rw [UnitMixture.map_d hν]
    exact (ae_map_iff measurable_coe_nnreal_ennreal.aemeasurable (measurableSet_singleton _).compl).2
      (.of_forall fun r ↦ ENNReal.coe_ne_top)
  filter_upwards [hE, ae_of_ae_map UnitMixture.measurable_d.aemeasurable htop] with w hw h
  exact ⟨hw, (UnitMixture.d_eq_excursionLength hw) ▸ hw.1.ne', h⟩

/-- Under the normalized excursion law of Brownian motion, the finite version of the lifetime has
the mixing measure as law. -/
theorem UnitMixture.map_toNNReal_d (hν : IsBrownianExcursionLaw ν) :
    ν.map (fun w ↦ (UnitMixture.d w).toNNReal) = UnitMixture.mixingMeasure := by
  have h := Measure.map_map (μ := ν) ENNReal.measurable_toNNReal UnitMixture.measurable_d
  rw [UnitMixture.map_d hν, Measure.map_map ENNReal.measurable_toNNReal measurable_coe_nnreal_ennreal] at h
  have h2 : ENNReal.toNNReal ∘ ((↑) : ℝ≥0 → ℝ≥0∞) = id := by
    ext x
    simp
  rw [h2, Measure.map_id] at h
  exact h.symm

/-- The event that the lifetime is more than `b` and the normalized path is in `A`. -/
private def tailEvent (b : ℝ≥0) (A : Set (CadlagPath ℝ)) : Set (CadlagPath ℝ) :=
  {w | b < (UnitMixture.d w).toNNReal ∧ UnitMixture.N w ∈ A}

private lemma measurableSet_tailEvent (b : ℝ≥0) {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) : MeasurableSet (tailEvent b A) :=
  (UnitMixture.measurable_d.ennreal_toNNReal measurableSet_Ioi).inter (UnitMixture.measurable_N hA)

private lemma measure_tailEvent_univ (hν : IsBrownianExcursionLaw ν) (b : ℝ≥0) :
    ν (tailEvent b Set.univ) = UnitMixture.mixingMeasure (Set.Ioi b) := by
  rw [← UnitMixture.map_toNNReal_d hν, Measure.map_apply UnitMixture.measurable_d.ennreal_toNNReal measurableSet_Ioi]
  congr 1
  ext w
  simp [tailEvent]

/-- The scaling relation of the excursion law on the tail events. -/
private lemma sqrt_mul_measure_tailEvent (hν : IsBrownianExcursionLaw ν) {b : ℝ≥0} (hb : 0 < b) {A : Set (CadlagPath ℝ)}
    (hA : MeasurableSet A) : (NNReal.sqrt b : ℝ≥0∞) * ν (tailEvent b A) = ν (tailEvent 1 A) := by
  have hm : Measurable (CadlagPath.brownianScale b) := measurable_scale.comp (measurable_const.prodMk measurable_id)
  have h := congrArg (fun μ ↦ μ (tailEvent b A)) (map_brownianScale_of_isBrownianExcursionLaw hν hb)
  simp only [Measure.map_apply hm (measurableSet_tailEvent b hA)] at h
  refine Eq.trans h.symm (measure_congr ?_)
  filter_upwards [UnitMixture.ae_good hν] with w hw
  refine propext ?_
  change (b < (UnitMixture.d (w.brownianScale b)).toNNReal ∧ UnitMixture.N (w.brownianScale b) ∈ A) ↔
    (1 < (UnitMixture.d w).toNNReal ∧ UnitMixture.N w ∈ A)
  rw [UnitMixture.d_brownianScale hb hw.1, UnitMixture.N_brownianScale hb hw.1, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe,
    lt_mul_iff_one_lt_right hb]

/-- The law of the normalized path under the excursion law `ν` restricted to the paths of lifetime
more than one, divided by its mass. For the normalized excursion law of Brownian motion it is the
law of the excursions of length one. -/
noncomputable def UnitMixture.unitLaw (ν : Measure (CadlagPath ℝ)) : Measure (CadlagPath ℝ) :=
  (UnitMixture.mixingMeasure (Set.Ioi 1))⁻¹ • (ν.restrict {w | 1 < (UnitMixture.d w).toNNReal}).map UnitMixture.N

private lemma unitLaw_apply {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
    UnitMixture.unitLaw ν A = (UnitMixture.mixingMeasure (Set.Ioi 1))⁻¹ * ν (tailEvent 1 A) := by
  rw [UnitMixture.unitLaw, Measure.smul_apply, smul_eq_mul, Measure.map_apply UnitMixture.measurable_N hA,
    Measure.restrict_apply (UnitMixture.measurable_N hA)]
  congr 2
  ext w
  exact and_comm

/-- The law `UnitMixture.unitLaw ν` is a probability measure. -/
theorem UnitMixture.isProbabilityMeasure_unitLaw (hν : IsBrownianExcursionLaw ν) : IsProbabilityMeasure (UnitMixture.unitLaw ν) :=
  ⟨by rw [unitLaw_apply .univ, measure_tailEvent_univ hν, ENNReal.inv_mul_cancel (UnitMixture.mixingMeasure_Ioi_ne_zero 1)
    (UnitMixture.mixingMeasure_Ioi_ne_top one_pos)]⟩

/-- The set of the excursion paths from `0` of length one is null-measurable for every s-finite
measure. -/
theorem UnitMixture.nullMeasurableSet_excursionPathsOfLength (μ : Measure (CadlagPath ℝ)) [SFinite μ] :
    NullMeasurableSet (excursionPathsOfLength (0 : ℝ) 1) μ := by
  have h : excursionPathsOfLength (0 : ℝ) 1 = longExcursions 0 0 ∩ UnitMixture.d ⁻¹' {1} := by
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h1.1⟩, (UnitMixture.d_eq_excursionLength h1).trans h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, (UnitMixture.d_eq_excursionLength h1).symm.trans h2⟩
  rw [h]
  exact (nullMeasurableSet_longExcursions 0 μ).inter (UnitMixture.measurable_d (measurableSet_singleton 1)).nullMeasurableSet

/-- The law `UnitMixture.unitLaw ν` is carried by the excursion paths of length one. -/
theorem UnitMixture.unitLaw_compl (hν : IsBrownianExcursionLaw ν) : UnitMixture.unitLaw ν (excursionPathsOfLength 0 1)ᶜ = 0 := by
  have : SigmaFinite ν := BrownianSupport.sigmaFinite hν
  rw [UnitMixture.unitLaw, Measure.smul_apply, smul_eq_mul, Measure.map_apply₀ UnitMixture.measurable_N.aemeasurable
    (UnitMixture.nullMeasurableSet_excursionPathsOfLength _).compl]
  refine mul_eq_zero_of_right _ (Measure.absolutelyContinuous_of_le Measure.restrict_le_self ?_)
  have h : ∀ᵐ w ∂ν, UnitMixture.N w ∈ excursionPathsOfLength 0 1 :=
    (UnitMixture.ae_good hν).mono fun w hw ↦ UnitMixture.N_mem_excursionPathsOfLength hw.1 hw.2.2
  exact h

/-- Under the normalized excursion law of Brownian motion, the joint law of the lifetime and of the
normalized path is the product of the mixing measure and of the law `UnitMixture.unitLaw ν`. -/
theorem UnitMixture.map_d_N (hν : IsBrownianExcursionLaw ν) :
    ν.map (fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w)) = UnitMixture.mixingMeasure.prod (UnitMixture.unitLaw ν) := by
  have hprob := UnitMixture.isProbabilityMeasure_unitLaw hν
  have hm : Measurable fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w) :=
    UnitMixture.measurable_d.ennreal_toNNReal.prodMk UnitMixture.measurable_N
  have hleft (b : ℝ≥0) {A : Set (CadlagPath ℝ)} (hA : MeasurableSet A) :
      ν.map (fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w)) (Set.Ioi b ×ˢ A) = ν (tailEvent b A) :=
    Measure.map_apply hm (measurableSet_Ioi.prod hA)
  refine ext_of_Ioi_prod (fun b hb A hA ↦ ?_) (fun b hb ↦ ?_) ?_ ?_
  · have hs0 : (NNReal.sqrt b : ℝ≥0∞) ≠ 0 := by simpa using hb.ne'
    rw [hleft b hA, Measure.prod_prod, unitLaw_apply hA, ← ENNReal.mul_right_inj hs0 ENNReal.coe_ne_top, sqrt_mul_measure_tailEvent hν hb hA,
      ← mul_assoc, ← measure_tailEvent_univ hν b, sqrt_mul_measure_tailEvent hν hb .univ, measure_tailEvent_univ hν 1, ← mul_assoc,
      ENNReal.mul_inv_cancel (UnitMixture.mixingMeasure_Ioi_ne_zero 1) (UnitMixture.mixingMeasure_Ioi_ne_top one_pos), one_mul]
  · rw [hleft b .univ, measure_tailEvent_univ hν]
    exact UnitMixture.mixingMeasure_Ioi_ne_top hb
  · exact (ae_map_iff hm.aemeasurable (measurable_fst (measurableSet_singleton 0).compl)).2
      ((UnitMixture.ae_good hν).mono fun w hw ↦ (ENNReal.toNNReal_pos hw.2.1 hw.2.2).ne')
  · have h0 : ∀ᵐ r ∂UnitMixture.mixingMeasure, r ≠ 0 := measure_eq_zero_iff_ae_notMem.1 UnitMixture.mixingMeasure_zero
    exact Measure.quasiMeasurePreserving_fst.ae h0

/-- The normalized excursion law of Brownian motion is the scale mixture of `UnitMixture.unitLaw ν`.
-/
theorem UnitMixture.eq_brownianScaleMixture_unitLaw (hν : IsBrownianExcursionLaw ν) : ν = brownianScaleMixture (UnitMixture.unitLaw ν) := by
  have hprob := UnitMixture.isProbabilityMeasure_unitLaw hν
  have hm : Measurable fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w) :=
    UnitMixture.measurable_d.ennreal_toNNReal.prodMk UnitMixture.measurable_N
  rw [UnitMixture.brownianScaleMixture_eq_map, ← UnitMixture.map_d_N hν, Measure.map_map measurable_scale hm]
  refine Eq.trans Measure.map_id.symm (Measure.map_congr ?_)
  exact (UnitMixture.ae_good hν).mono fun w hw ↦ (UnitMixture.brownianScale_d_N hw.2.1 hw.2.2).symm

/-- Under the scale mixture of a probability measure `ρ` carried by the excursion paths of length
one, the joint law of the lifetime and of the normalized path is the product of the mixing measure
and of `ρ`. -/
theorem UnitMixture.map_d_N_brownianScaleMixture {ρ : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ρ]
    (hρ : ρ (excursionPathsOfLength 0 1)ᶜ = 0) :
    (brownianScaleMixture ρ).map (fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w)) = UnitMixture.mixingMeasure.prod ρ := by
  have hm : Measurable fun w ↦ ((UnitMixture.d w).toNNReal, UnitMixture.N w) :=
    UnitMixture.measurable_d.ennreal_toNNReal.prodMk UnitMixture.measurable_N
  rw [UnitMixture.brownianScaleMixture_eq_map, Measure.map_map hm measurable_scale]
  refine Eq.trans (Measure.map_congr ?_) Measure.map_id
  have h0 : ∀ᵐ r ∂UnitMixture.mixingMeasure, r ≠ 0 := measure_eq_zero_iff_ae_notMem.1 UnitMixture.mixingMeasure_zero
  have h1 : ∀ᵐ u ∂ρ, u ∈ excursionPathsOfLength 0 1 := hρ
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0, Measure.quasiMeasurePreserving_snd.ae h1] with p hp0 hp1
  have h := UnitMixture.d_N_brownianScale_of_unit (pos_iff_ne_zero.2 hp0) hp1
  refine Prod.ext ?_ h.2
  change (UnitMixture.d (p.2.brownianScale p.1)).toNNReal = p.1
  rw [h.1, ENNReal.toNNReal_coe]

/-- A probability measure carried by the excursion paths of length one is determined by its scale
mixture. -/
theorem UnitMixture.brownianScaleMixture_injective {ρ ρ' : Measure (CadlagPath ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : ρ (excursionPathsOfLength 0 1)ᶜ = 0) (hρ' : ρ' (excursionPathsOfLength 0 1)ᶜ = 0)
    (h : brownianScaleMixture ρ = brownianScaleMixture ρ') : ρ = ρ' := by
  have hprod : UnitMixture.mixingMeasure.prod ρ = UnitMixture.mixingMeasure.prod ρ' := by
    rw [← UnitMixture.map_d_N_brownianScaleMixture hρ, h, UnitMixture.map_d_N_brownianScaleMixture hρ']
  refine Measure.ext fun A _ ↦ ?_
  have hA := congrArg (fun μ ↦ μ (Set.Ioi 1 ×ˢ A)) hprod
  simp only [Measure.prod_prod] at hA
  exact (ENNReal.mul_right_inj (UnitMixture.mixingMeasure_Ioi_ne_zero 1) (UnitMixture.mixingMeasure_Ioi_ne_top one_pos)).1 hA

/-! ### The target -/

/-- [kallenberg2021], Theorem 29.15: let `ν` be the normalized excursion law of Brownian motion.
Then there is a unique probability measure `ν̂` on the set of the excursions of length one such that
`ν = (2 π)^{-1/2} ∫_0^∞ (ν̂ ∘ S_r⁻¹) r^{-3/2} dr`. -/
theorem existsUnique_eq_brownianScaleMixture {ν : Measure (CadlagPath ℝ)} (hν : IsBrownianExcursionLaw ν) :
    ∃! ρ : Measure (CadlagPath ℝ), IsProbabilityMeasure ρ ∧ ρ (excursionPathsOfLength 0 1)ᶜ = 0 ∧ ν = brownianScaleMixture ρ := by
  have hprob := UnitMixture.isProbabilityMeasure_unitLaw hν
  refine ⟨UnitMixture.unitLaw ν, ⟨hprob, UnitMixture.unitLaw_compl hν, UnitMixture.eq_brownianScaleMixture_unitLaw hν⟩, ?_⟩
  rintro ρ ⟨hρ, hρ1, hρν⟩
  exact UnitMixture.brownianScaleMixture_injective hρ1 (UnitMixture.unitLaw_compl hν)
    (hρν.symm.trans (UnitMixture.eq_brownianScaleMixture_unitLaw hν))

end Kallenberg.Internal.LocalTime
