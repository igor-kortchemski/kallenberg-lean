/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsNullArrays
import Kallenberg.Internal.ParticleSystems.Retention
import Kallenberg.Internal.ParticleSystems.CemeteryMarks
import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.Internal.PointProcesses.ThinningProcesses
-- `import all` for the private `thinningKernel_apply_sum_dirac`
import all Kallenberg.Internal.PointProcesses.ThinningProcesses
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Markov and retention kernel specializations

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.TransformLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

/-! ### Markov kernels -/

private lemma subMarkovTransformKernel_isTransformKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Bornology S] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ν : Kernel T S} [IsMarkovKernel ν] :
    IsTransformKernel ν (subMarkovTransformKernel ν) where
  isMarkovKernel := by
    refine CemeteryMarks.markov fun t => ?_
    rw [((‹IsMarkovKernel ν›).isProbabilityMeasure t).measure_univ]
  apply_sum_dirac := by
    intro ι _ s hs
    have hν : ∀ t, ν t Set.univ ≤ 1 := fun t => by
      rw [((‹IsMarkovKernel ν›).isProbabilityMeasure t).measure_univ]
    have hwith : ∀ j, ν.withCemetery (s j) = (ν (s j)).map Sum.inl := fun j => by
      rw [show ν.withCemetery (s j) =
        (ν (s j)).map Sum.inl + (1 - ν (s j) Set.univ) • Measure.dirac (Sum.inr ()) from rfl,
        ((‹IsMarkovKernel ν›).isProbabilityMeasure (s j)).measure_univ, tsub_self, zero_smul, add_zero]
    rw [CemeteryMarks.law hν s hs]
    have hpipush : Measure.infinitePi (fun j => ν.withCemetery (s j)) =
        (Measure.infinitePi fun j => ν (s j)).map (fun t j => (Sum.inl (t j) : S ⊕ Unit)) := by
      rw [Measure.infinitePi_map_pi (μ := fun j => ν (s j))
        (f := fun _ (t : S) => (Sum.inl t : S ⊕ Unit)) (fun _ => measurable_inl)]
      congr 1
      funext j
      exact hwith j
    rw [hpipush]
    have hmeas_live : Measurable (fun y : ι → S ⊕ Unit => Measure.sum fun j => CemeteryMarks.live (y j)) :=
      Kallenberg.Internal.PointProcesses.measurable_measure_sum fun j =>
        CemeteryMarks.measurable_live.comp (measurable_pi_apply j)
    have hmeas_inl : Measurable (fun t : ι → S => fun j => (Sum.inl (t j) : S ⊕ Unit)) :=
      measurable_pi_iff.2 fun j => measurable_inl.comp (measurable_pi_apply j)
    rw [Measure.map_map hmeas_live hmeas_inl]
    rfl
  eq_dirac_zero := by
    intro μ hμ
    have hν : ∀ t, ν t Set.univ ≤ 1 := fun t => by
      rw [((‹IsMarkovKernel ν›).isProbabilityMeasure t).measure_univ]
    have : IsMarkovKernel ν.withCemetery := (Retention.isMarkovKernel_withCemetery_iff ν).2 hν
    have hTK : IsTransformKernel ν.withCemetery (transformKernel ν.withCemetery) :=
      (Kallenberg.isTransformKernel_transformKernel ν.withCemetery).1
    rw [subMarkovTransformKernel, Kernel.map_apply _ CemeteryMarks.measurable_drop,
      hTK.eq_dirac_zero μ hμ, Measure.map_dirac' CemeteryMarks.measurable_drop, Measure.comap_zero]

/-- Check of `IsSubMarkovTransform`: for a probability kernel, it is the notion `IsKernelTransform`
of Chapter 15. -/
theorem isKernelTransform_iff_isSubMarkovTransform {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [Bornology S]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {ν : Kernel T S} [IsMarkovKernel ν]
    {ζ : Ω → Measure S} {ξ : Ω → Measure T} :
    IsKernelTransform ζ ξ ν P ↔ IsSubMarkovTransform ζ ξ ν P := by
  have hν : ∀ t, ν t Set.univ ≤ 1 := fun t => by
    rw [((‹IsMarkovKernel ν›).isProbabilityMeasure t).measure_univ]
  have hEq : subMarkovTransformKernel ν = transformKernel ν :=
    (Kallenberg.isTransformKernel_transformKernel ν).2 (subMarkovTransformKernel ν)
      (subMarkovTransformKernel_isTransformKernel (ν := ν))
  constructor
  · intro h
    refine ⟨hν, h.source, h.target, ?_⟩
    rw [hEq]
    exact h.hasCondDistrib
  · intro h
    refine ⟨inferInstance, h.source, h.target, ?_⟩
    rw [← hEq]
    exact h.hasCondDistrib

/-! ### Thinning kernels -/

private lemma retentionKernel_apply_univ_le {S : Type*} [MeasurableSpace S] {p : S → I}
    (hp : Measurable p) (t : S) : (retentionKernel p) t Set.univ ≤ 1 := by
  rw [retentionKernel_apply hp t, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (p t).2.2

private lemma withCemetery_retentionKernel {S : Type*} [MeasurableSpace S] {p : S → I}
    (hp : Measurable p) (t : S) :
    (retentionKernel p).withCemetery t =
      (volume : Measure I).map (fun u : I =>
        if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) := by
  ext A hA
  set c : ℝ≥0∞ := ENNReal.ofReal (p t) with hc
  have hcle : c ≤ 1 := by
    rw [hc, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (p t).2.2
  have hψ : Measurable (fun u : I =>
      if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) :=
    measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const
  have huniv : (retentionKernel p) t Set.univ = c := by
    rw [retentionKernel_apply hp t, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, hc]
  have hL : (retentionKernel p).withCemetery t =
      c • Measure.dirac (Sum.inl t) + (1 - c) • Measure.dirac (Sum.inr ()) := by
    rw [show (retentionKernel p).withCemetery t =
      ((retentionKernel p) t).map Sum.inl +
        (1 - (retentionKernel p) t Set.univ) • Measure.dirac (Sum.inr ()) from rfl, huniv,
      retentionKernel_apply hp t,
      Measure.map_smul (c := ENNReal.ofReal (p t)) (μ := Measure.dirac t)
        (f := (Sum.inl : S → S ⊕ Unit)) measurable_inl.aemeasurable,
      Measure.map_dirac' measurable_inl t, ← hc]
  rw [hL, Measure.map_apply hψ hA, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
  by_cases h1 : Sum.inl t ∈ A <;> by_cases h2 : Sum.inr () ∈ A
  · have hpre : (fun u : I => if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) ⁻¹' A =
        Set.univ := by
      ext u; by_cases h : u < p t <;> simp [h, h1, h2]
    rw [hpre, measure_univ, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    simp only [Pi.one_apply, mul_one]
    exact add_tsub_cancel_of_le hcle
  · have hpre : (fun u : I => if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) ⁻¹' A =
        Set.Iio (p t) := by
      ext u; by_cases h : u < p t <;> simp [h, h1, h2]
    rw [hpre, unitInterval.volume_Iio, Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    exact hc.symm
  · have hpre : (fun u : I => if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) ⁻¹' A =
        Set.Ici (p t) := by
      ext u
      by_cases h : u < p t
      · simp [h, h1, not_le.mpr h]
      · simp [h, h2, not_lt.mp h]
    have hsub : ENNReal.ofReal (1 - (p t : ℝ)) = 1 - ENNReal.ofReal (p t) := by
      rw [ENNReal.ofReal_sub 1 (p t).2.1, ENNReal.ofReal_one]
    rw [hpre, unitInterval.volume_Ici, hsub, Set.indicator_of_notMem h1,
      Set.indicator_of_mem h2]
    simp only [Pi.one_apply, mul_zero, mul_one, zero_add]
    rw [hc]
  · have hpre : (fun u : I => if u < p t then (Sum.inl t : S ⊕ Unit) else Sum.inr ()) ⁻¹' A =
        ∅ := by
      ext u; by_cases h : u < p t <;> simp [h, h1, h2]
    rw [hpre, measure_empty, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
      mul_zero, mul_zero, add_zero]

private lemma eq_thinningKernel_of_isPointMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    [StandardBorelSpace S] [LocalizedSpace S] {p : S → I} (hp : Measurable p)
    {μ : Measure S} (hb : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    subMarkovTransformKernel (retentionKernel p) μ = thinningKernel p μ := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hpt
  have hb' : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
    rwa [← hs] at hb
  rw [← hs]
  have hν : ∀ t, (retentionKernel p) t Set.univ ≤ 1 := retentionKernel_apply_univ_le hp
  rw [CemeteryMarks.law hν s hb']
  rw [Kallenberg.Internal.PointProcesses.thinningKernel_apply_sum_dirac (S := S) (p := p) hp (ι := ι) (s := s) hb']
  have hwith : ∀ j, (retentionKernel p).withCemetery (s j) =
      (volume : Measure I).map (fun u : I =>
        if u < p (s j) then (Sum.inl (s j) : S ⊕ Unit) else Sum.inr ()) :=
    fun j => withCemetery_retentionKernel hp (s j)
  simp_rw [hwith]
  have hF : Measurable (fun v : ι → I => fun j =>
      if v j < p (s j) then (Sum.inl (s j) : S ⊕ Unit) else Sum.inr ()) :=
    measurable_pi_iff.2 fun j =>
      measurable_const.ite (measurableSet_lt (measurable_pi_apply j) measurable_const) measurable_const
  rw [← Measure.infinitePi_map_pi (μ := fun _ : ι => (volume : Measure I))
    (f := fun j (u : I) => if u < p (s j) then (Sum.inl (s j) : S ⊕ Unit) else Sum.inr ())
    (fun j => measurable_const.ite
      (measurableSet_lt measurable_id measurable_const) measurable_const)]
  have hmeas_live : Measurable (fun y : ι → S ⊕ Unit => Measure.sum fun j => CemeteryMarks.live (y j)) :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum fun j =>
      CemeteryMarks.measurable_live.comp (measurable_pi_apply j)
  rw [Measure.map_map hmeas_live hF]
  congr 1
  funext v
  change Measure.sum (fun j => CemeteryMarks.live (if v j < p (s j) then
      (Sum.inl (s j) : S ⊕ Unit) else Sum.inr ())) =
    Measure.sum (fun i => if v i < p (s i) then Measure.dirac (s i) else 0)
  congr 1
  funext j
  by_cases h : v j < p (s j) <;> simp [h, CemeteryMarks.live]

private lemma hasCondDistrib_congr_of_ae_eq {Ω S T : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} {ζ : Ω → S} {ξ : Ω → T}
    {κ η : Kernel T S} [IsSFiniteKernel κ] [IsSFiniteKernel η] (h : κ =ᵐ[P.map ξ] η) :
    HasCondDistrib ζ ξ κ P ↔ HasCondDistrib ζ ξ η P := by
  unfold HasCondDistrib
  rw [Measure.compProd_congr h]

/-- Check of `IsSubMarkovTransform`: for the kernel `s ↦ p s δ_s`, it is the notion `IsThinning` of
Chapter 15. -/
theorem RetentionLaw.isThinning_iff_isSubMarkovTransform {S : Type*} [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Bornology S]
    [LocalizedSpace S] [StandardBorelSpace S] {p : S → I} (hp : Measurable p) {ζ ξ : Ω → Measure S} :
    IsThinning ζ ξ p P ↔ IsSubMarkovTransform ζ ξ (retentionKernel p) P := by
  have hν : ∀ t, (retentionKernel p) t Set.univ ≤ 1 := retentionKernel_apply_univ_le hp
  have hK_eq : ∀ μ : Measure S, μ.IsBoundedlyFinite → μ.IsPointMeasure →
      subMarkovTransformKernel (retentionKernel p) μ = thinningKernel p μ :=
    fun μ hb hpt => eq_thinningKernel_of_isPointMeasure hp hb hpt
  have : IsMarkovKernel (subMarkovTransformKernel (retentionKernel p)) :=
    CemeteryMarks.markov hν
  have : IsMarkovKernel (thinningKernel p) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_thinningKernel hp
  have hae : ∀ {ξ : Ω → Measure S}, IsPointProcess ξ P →
      subMarkovTransformKernel (retentionKernel p) =ᵐ[P.map ξ] thinningKernel p := by
    intro ξ hξ
    filter_upwards [Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map hξ] with μ hμ
    exact hK_eq μ hμ.1 hμ.2
  constructor
  · intro h
    refine ⟨hν, h.source, (Kallenberg.isPointProcess_and_ae_le_of_isThinning h).1, ?_⟩
    exact (hasCondDistrib_congr_of_ae_eq (hae h.source)).2 h.hasCondDistrib
  · intro h
    refine ⟨h.source, hp, h.target.measurable, ?_⟩
    exact (hasCondDistrib_congr_of_ae_eq (hae h.source)).1 h.hasCondDistrib

/-- Check of `IsSubMarkovTransform`: for the kernel `s ↦ p s δ_s`, it is the notion `IsThinning` of
Chapter 15. -/
theorem isThinning_iff_isSubMarkovTransform {S : Type*} [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Bornology S]
    [LocalizedSpace S] [StandardBorelSpace S] {p : S → I} (hp : Measurable p) {ζ ξ : Ω → Measure S} :
    IsThinning ζ ξ p P ↔ IsSubMarkovTransform ζ ξ (retentionKernel p) P :=
  RetentionLaw.isThinning_iff_isSubMarkovTransform hp

end Kallenberg.Internal.ParticleSystems
