/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.JumpProcess.Points

/-! # Lebesgue measure on the nonnegative reals -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The pushforward of `lebesgueNNReal` by the coercion to `ℝ` is Lebesgue measure on `[0, ∞)`. -/
theorem lebesgueNNReal_map_coe :
    lebesgueNNReal.map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ici (0 : ℝ)) := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [lebesgueNNReal, hme.map_comap, NNReal.range_coe]

/-- The integral of an extended real-valued function over `ℝ≥0` is its integral over `Set.Ici 0`. -/
theorem integral_lebesgueNNReal_eq_setIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) :
    (∫ t : ℝ≥0, g t ∂lebesgueNNReal) = ∫ t in Set.Ici (0 : ℝ), g t := by
  change (∫ t : Set.Ici (0 : ℝ), g t
    ∂Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) volume) = _
  exact integral_subtype_comap measurableSet_Ici g

/-- The lower Lebesgue integral over `ℝ≥0` is the corresponding integral over `Set.Ici 0`. -/
theorem lintegral_lebesgueNNReal_eq_setIntegral (F : ℝ → ℝ≥0∞) :
    (∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal) = ∫⁻ t in Set.Ici (0 : ℝ), F t := by
  change (∫⁻ t : Set.Ici (0 : ℝ), F t
    ∂Measure.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ) volume) = _
  exact lintegral_subtype_comap measurableSet_Ici F

/-- Integration over `ℝ≥0` agrees with integration of the `toNNReal` extension over `Set.Ici 0`. -/
theorem integral_lebesgueNNReal_eq_setIntegral_toNNReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h : ℝ≥0 → E) :
    (∫ t : ℝ≥0, h t ∂lebesgueNNReal) = ∫ x in Set.Ici (0 : ℝ), h x.toNNReal := by
  simpa only [Real.toNNReal_coe] using
    integral_lebesgueNNReal_eq_setIntegral (g := fun x : ℝ ↦ h x.toNNReal)

/-- Lower Lebesgue integration over `ℝ≥0` agrees with integration of the `toNNReal` extension over
`Set.Ici 0`. -/
theorem lintegral_lebesgueNNReal_eq_setIntegral_toNNReal (F : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ t : ℝ≥0, F t ∂lebesgueNNReal) = ∫⁻ x in Set.Ici (0 : ℝ), F x.toNNReal := by
  simpa only [Real.toNNReal_coe] using
    lintegral_lebesgueNNReal_eq_setIntegral (fun x : ℝ ↦ F x.toNNReal)

/-- The `toNNReal` extension commutes with the indicator of a nonnegative `Set.Ioc`. -/
theorem indicator_Ioc_toNNReal {β : Type*} [Zero β] (a b : ℝ≥0) (f : ℝ≥0 → β) (x : ℝ) :
    (Set.Ioc a b).indicator f x.toNNReal =
      (Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun y : ℝ ↦ f y.toNNReal) x := by
  by_cases hx : 0 ≤ x
  · have hiff : x.toNNReal ∈ Set.Ioc a b ↔ x ∈ Set.Ioc (a : ℝ) (b : ℝ) := by
      constructor
      · intro h
        exact ⟨by rw [← Real.coe_toNNReal x hx]; exact NNReal.coe_lt_coe.mpr h.1,
          by rw [← Real.coe_toNNReal x hx]; exact NNReal.coe_le_coe.mpr h.2⟩
      · intro h
        exact ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal x hx]; exact h.1,
          by rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx]; exact h.2⟩
    by_cases h : x.toNNReal ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hh ↦ h (hiff.mpr hh))]
  · have hx0 : x ∉ Set.Ioc (a : ℝ) (b : ℝ) := fun h ↦
      hx (le_of_lt (lt_of_le_of_lt (NNReal.coe_nonneg a) h.1))
    have hxn : x.toNNReal ∉ Set.Ioc a b := by
      intro h
      have hxle : x ≤ 0 := le_of_lt (not_le.mp hx)
      have hzero : x.toNNReal = 0 := Real.toNNReal_of_nonpos hxle
      rw [hzero] at h
      exact (not_lt_of_ge (NNReal.coe_nonneg a)) (NNReal.coe_lt_coe.mpr h.1)
    rw [Set.indicator_of_notMem hxn, Set.indicator_of_notMem hx0]

/-- Lower Lebesgue integration over a nonnegative `Set.Ioc` agrees with integration over its real
coercion. -/
theorem setLIntegral_Ioc_lebesgueNNReal_eq {F : ℝ≥0 → ℝ≥0∞} {a b : ℝ≥0} :
    ∫⁻ s in Set.Ioc a b, F s ∂lebesgueNNReal =
      ∫⁻ x in Set.Ioc (a : ℝ) (b : ℝ), F x.toNNReal ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioc]
  rw [lintegral_lebesgueNNReal_eq_setIntegral_toNNReal
    (F := (Set.Ioc a b).indicator F)]
  have hfun : (fun x : ℝ ↦ (Set.Ioc a b).indicator F x.toNNReal) =
      (Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun y : ℝ ↦ F y.toNNReal) := by
    funext x
    exact indicator_Ioc_toNNReal a b F x
  rw [hfun]
  rw [setLIntegral_indicator measurableSet_Ioc]
  have hint : Set.Ioc (a : ℝ) (b : ℝ) ∩ Set.Ici (0 : ℝ) = Set.Ioc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (NNReal.coe_nonneg a).trans h.1.le⟩⟩
  rw [hint]

/-- Integration over a nonnegative `Set.Ioc` agrees with integration over its real coercion. -/
theorem setIntegral_Ioc_lebesgueNNReal_eq {g : ℝ≥0 → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    ∫ s in Set.Ioc a b, g s ∂lebesgueNNReal =
      ∫ x in (a : ℝ)..(b : ℝ), g x.toNNReal := by
  rw [← integral_indicator measurableSet_Ioc]
  rw [integral_lebesgueNNReal_eq_setIntegral_toNNReal
    (h := (Set.Ioc a b).indicator g)]
  have hfun : (fun x : ℝ ↦ (Set.Ioc a b).indicator g x.toNNReal) =
      (Set.Ioc (a : ℝ) (b : ℝ)).indicator (fun y : ℝ ↦ g y.toNNReal) := by
    funext x
    exact indicator_Ioc_toNNReal a b g x
  rw [hfun]
  rw [setIntegral_indicator measurableSet_Ioc]
  have hint : Set.Ici (0 : ℝ) ∩ Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc (a : ℝ) (b : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(NNReal.coe_nonneg a).trans h.1.le, h⟩⟩
  rw [hint]
  exact (intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)).symm

/-- A nonnegative interval integral with coerced integrand equals the corresponding real interval
integral. -/
theorem integral_Ioc_lebesgueNNReal_eq {F : ℝ → ℝ} {a b : ℝ≥0} (hab : a ≤ b) :
    (∫ r in Set.Ioc a b, F (r : ℝ) ∂lebesgueNNReal) = ∫ x in (a : ℝ)..(b : ℝ), F x := by
  have h := setIntegral_Ioc_lebesgueNNReal_eq (g := fun r : ℝ≥0 => F (r : ℝ)) hab
  rw [h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hab)] at hx
  have hx0 : 0 ≤ x := (NNReal.coe_nonneg a).trans hx.1
  simp [Real.coe_toNNReal x hx0]

/-- A nonnegative lower Lebesgue interval integral with coerced integrand equals the corresponding
real integral. -/
theorem lintegral_Ioc_lebesgueNNReal_eq {F : ℝ → ℝ≥0∞} {a b : ℝ≥0} :
    (∫⁻ r in Set.Ioc a b, F (r : ℝ) ∂lebesgueNNReal) = ∫⁻ x in Set.Ioc (a : ℝ) (b : ℝ), F x := by
  have h := setLIntegral_Ioc_lebesgueNNReal_eq (F := fun r : ℝ≥0 => F (r : ℝ)) (a := a) (b := b)
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx0 : 0 ≤ x := (NNReal.coe_nonneg a).trans (le_of_lt hx.1)
  simp [Real.coe_toNNReal x hx0]

/-- The coercion to `ℝ` maps restricted nonnegative Lebesgue measure on `Set.Ioc` to restricted
Lebesgue measure. -/
theorem map_lebesgueNNReal_restrict_Ioc (a b : ℝ≥0) :
    (lebesgueNNReal.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc (a : ℝ) b) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) = Set.Ioc a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
  have hsub : Set.Ioc (a : ℝ) (b : ℝ) ⊆ Set.Ici 0 := fun x hx ↦ a.coe_nonneg.trans hx.1.le
  rw [← hpre, ← (show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).restrict_map, lebesgueNNReal,
    (show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).map_comap, NNReal.range_coe, Measure.restrict_restrict_of_subset hsub]

/-- Integration over `(0, b]` in `ℝ≥0` equals a real interval integral of the `toNNReal` extension.
-/
theorem integral_Ioc_lebesgueNNReal (g : ℝ≥0 → ℝ) (b : ℝ≥0) :
    ∫ s in Set.Ioc 0 b, g s ∂lebesgueNNReal = ∫ x in (0 : ℝ)..b, g x.toNNReal := by
  rw [intervalIntegral.integral_of_le b.coe_nonneg]
  have h := (show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).integral_map (μ := lebesgueNNReal.restrict (Set.Ioc 0 b))
    (fun x : ℝ ↦ g x.toNNReal)
  rw [map_lebesgueNNReal_restrict_Ioc, NNReal.coe_zero] at h
  simpa only [Real.toNNReal_coe] using h.symm

/-- Extend a function on `ℝ≥0` to `ℝ` by `0` on negative inputs. -/
noncomputable def extendNNReal {E : Type*} [Zero E] (f : ℝ≥0 → E) (r : ℝ) : E :=
  if 0 ≤ r then f r.toNNReal else 0

/-- The extension `extendNNReal` agrees with the original function on nonnegative inputs. -/
theorem extendNNReal_coe {E : Type*} [Zero E] (f : ℝ≥0 → E) (x : ℝ≥0) :
    extendNNReal f (x : ℝ) = f x := by
  simp [extendNNReal, Real.toNNReal_coe]

/-- The extension `extendNNReal` preserves measurability. -/
theorem measurable_extendNNReal {E : Type*} [MeasurableSpace E] [Zero E]
    {f : ℝ≥0 → E} (hf : Measurable f) : Measurable (extendNNReal f) := by
  have hcomp : Measurable (fun r : ℝ => f r.toNNReal) :=
    hf.comp continuous_real_toNNReal.measurable
  exact hcomp.ite measurableSet_Ici measurable_const

/-- A nonnegative interval integral equals the real interval integral of `extendNNReal`. -/
theorem setIntegral_Ioc_eq_integral_extendNNReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0 → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal =
      ∫ r in Set.Ioc (0:ℝ) (t:ℝ), extendNNReal f r ∂volume := by
  have hmeasEmb : MeasurableEmbedding NNReal.toReal :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmap : lebesgueNNReal.map NNReal.toReal = (volume : Measure ℝ).restrict (Set.Ici (0:ℝ)) := by
    rw [lebesgueNNReal]
    exact map_comap_subtype_coe measurableSet_Ici volume
  let G : ℝ → E := (Set.Ioc (0:ℝ) (t:ℝ)).indicator (extendNNReal f)
  have hmap_int := hmeasEmb.integral_map (μ := lebesgueNNReal) (g := G)
  rw [hmap] at hmap_int
  have hleft : ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal = ∫ x, G (x : ℝ) ∂lebesgueNNReal := by
    have hfun : (fun x : ℝ≥0 => G (x : ℝ)) = (Set.Ioc 0 t).indicator f := by
      funext x
      by_cases hx : x ∈ Set.Ioc 0 t
      · have hx' : (x : ℝ) ∈ Set.Ioc (0:ℝ) (t:ℝ) :=
          ⟨NNReal.coe_lt_coe.2 hx.1, NNReal.coe_le_coe.2 hx.2⟩
        simp [G, hx, hx', extendNNReal_coe]
      · have hx' : (x : ℝ) ∉ Set.Ioc (0:ℝ) (t:ℝ) := fun h =>
          hx ⟨NNReal.coe_lt_coe.1 h.1, NNReal.coe_le_coe.1 h.2⟩
        simp [G, hx, hx']
    rw [hfun, integral_indicator measurableSet_Ioc]
  have hright : ∫ r in Set.Ioc (0:ℝ) (t:ℝ), extendNNReal f r ∂volume =
      ∫ y in Set.Ici (0:ℝ), G y ∂volume := by
    rw [← integral_indicator measurableSet_Ioc (μ := volume) (f := extendNNReal f)]
    rw [← integral_indicator measurableSet_Ici (μ := volume) (f := G)]
    congr 1
    funext r
    by_cases hr : r ∈ Set.Ioc (0:ℝ) (t:ℝ)
    · have hri : r ∈ Set.Ici (0:ℝ) := le_of_lt hr.1
      simp [G, hr, hri]
    · by_cases hri : r ∈ Set.Ici (0:ℝ)
      · simp [G, hr, hri]
      · simp [hr, hri]
  calc
    ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal
        = ∫ x, G (x : ℝ) ∂lebesgueNNReal := hleft
    _ = ∫ y in Set.Ici (0:ℝ), G y ∂volume := hmap_int.symm
    _ = ∫ r in Set.Ioc (0:ℝ) (t:ℝ), extendNNReal f r ∂volume := hright.symm

/-- The measure of `[0, t]` for Lebesgue measure on `[0, ∞)`. -/
theorem lebesgueNNReal_Iic (t : ℝ≥0) : lebesgueNNReal (Set.Iic t) = t := by
  have hset : Set.Iic t = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 t := by
    ext s
    constructor
    · intro hs
      by_cases h0 : s = 0
      · exact Or.inl h0
      · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
    · rintro (rfl | hs)
      · exact (bot_le : (0 : ℝ≥0) ≤ t)
      · exact hs.2
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.1.ne' hx1
  rw [hset, measure_union hdisj measurableSet_Ioc, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0,
    Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0, zero_add]
  simp

end Kallenberg.Internal.BrownianCalculus
