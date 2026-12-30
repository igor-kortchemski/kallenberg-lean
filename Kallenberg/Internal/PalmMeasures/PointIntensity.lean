/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.InvariantIntensity
import Kallenberg.Internal.Measure.AsymptoticInvariance
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Auxiliary results: Conditional intensity of a weighted pair

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures
namespace PointIntensity

section Weighted

variable {T : Type*} [MeasurableSpace T] {d : ℕ}
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]

/-- Weight a boundedly finite measure by a shifted bounded functional of its pair with a mark. -/
private noncomputable def weightedMeasure
    (f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ)
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((y.1 : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦
    ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y))))

/-- The density integrand of `weightedMeasure` is jointly measurable. -/
private theorem measurable_weightedMeasure_integrand
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) :
    Measurable fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-p.2) p.1))) := by
  have hact : Measurable fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) ↦ PairFlow.act (-p.2) p.1 :=
    (PairFlow.flow (d := d) (T := T)).measurable_uncurry.comp
      (measurable_fst.prodMk measurable_snd.neg)
  exact ENNReal.measurable_ofReal.comp (hf.comp (PairFlow.measurable_incl.comp hact))

/-- For a fixed pair, the density integrand of `weightedMeasure` is measurable. -/
private theorem measurable_weightedMeasure_density
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y))) := by
  have hpair : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (y, x) :=
    (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin d) ↦ y).prodMk measurable_id
  have hInt : Measurable fun p : (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-p.2) p.1))) :=
    measurable_weightedMeasure_integrand (d := d) hf
  simpa only [Function.comp_def] using hInt.comp hpair

/-- The weighted measure is measurable as a function of the boundedly finite pair. -/
private theorem measurable_weightedMeasure
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) :
    Measurable (weightedMeasure (d := d) (T := T) f) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hs : MeasurableSet (Prod.snd ⁻¹' A :
      Set ((BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) ×
        EuclideanSpace ℝ (Fin d))) :=
    measurable_snd hA
  have hint := Kallenberg.Internal.ErgodicTheory.measurable_lintegral_boundedlyFinite
    (η := fun y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T ↦ y.1)
    measurable_fst
    ((measurable_weightedMeasure_integrand (d := d) hf).indicator hs)
  convert hint using 1
  funext y
  rw [weightedMeasure, withDensity_apply _ hA, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

/-- Shifting a boundedly finite pair translates its weighted measure. -/
private theorem weightedMeasure_act
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f)
    (a : EuclideanSpace ℝ (Fin d))
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    weightedMeasure (d := d) (T := T) f (PairFlow.act a y) =
      (weightedMeasure (d := d) (T := T) f y).translate a := by
  have hcoe : ((PairFlow.act a y).1 : Measure (EuclideanSpace ℝ (Fin d))) =
      ((y.1 : Measure (EuclideanSpace ℝ (Fin d))).map (a + ·)) := by
    have h := congrArg (fun z : Measure (EuclideanSpace ℝ (Fin d)) × T ↦
      (z.1 : Measure (EuclideanSpace ℝ (Fin d)))) (PairFlow.incl_act a y)
    simpa [PairFlow.incl, vaddPair_fst] using h
  have hwshift : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-(a + x)) (PairFlow.act a y)))) =
        ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y))) := by
    intro x
    have hstate : PairFlow.incl (PairFlow.act (-(a + x)) (PairFlow.act a y)) =
        PairFlow.incl (PairFlow.act (-x) y) := by
      calc
        PairFlow.incl (PairFlow.act (-(a + x)) (PairFlow.act a y))
            = Measure.vaddPair (-(a + x)) (PairFlow.incl (PairFlow.act a y)) := PairFlow.incl_act _ _
        _ = Measure.vaddPair (-(a + x)) (Measure.vaddPair a (PairFlow.incl y)) := by
              rw [PairFlow.incl_act]
        _ = Measure.vaddPair (-(a + x) + a) (PairFlow.incl y) := vaddPair_add _ _ _
        _ = Measure.vaddPair (-x) (PairFlow.incl y) := by
              congr 1
              abel
        _ = PairFlow.incl (PairFlow.act (-x) y) := (PairFlow.incl_act _ _).symm
    rw [hstate]
  ext A hA
  have hset : (a + ·) ⁻¹' A = (· + a) ⁻¹' A := by
    ext x
    simp only [Set.mem_preimage]
    rw [add_comm]
  have hw_act := measurable_weightedMeasure_density (d := d) hf (PairFlow.act a y)
  calc
    weightedMeasure (d := d) (T := T) f (PairFlow.act a y) A
        = ∫⁻ u in A,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-u) (PairFlow.act a y))))
              ∂(((PairFlow.act a y).1 : Measure (EuclideanSpace ℝ (Fin d)))) := by
          rw [weightedMeasure, withDensity_apply _ hA]
    _ = ∫⁻ u in A,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-u) (PairFlow.act a y))))
              ∂(((y.1 : Measure (EuclideanSpace ℝ (Fin d))).map (a + ·))) := by
          rw [hcoe]
    _ = ∫⁻ x in (a + ·) ⁻¹' A,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-(a + x)) (PairFlow.act a y))))
              ∂(y.1 : Measure (EuclideanSpace ℝ (Fin d))) := by
          rw [setLIntegral_map hA hw_act (measurable_const_add a)]
    _ = ∫⁻ x in (a + ·) ⁻¹' A,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y)))
              ∂(y.1 : Measure (EuclideanSpace ℝ (Fin d))) := by
          refine setLIntegral_congr_fun ((measurable_const_add a) hA) fun x _ ↦ hwshift x
    _ = ∫⁻ x in (· + a) ⁻¹' A,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y)))
              ∂(y.1 : Measure (EuclideanSpace ℝ (Fin d))) := by
          rw [hset]
    _ = (weightedMeasure (d := d) (T := T) f y).translate a A := by
          rw [Measure.translate, Measure.map_apply (measurable_add_const a) hA,
            weightedMeasure, withDensity_apply _ ((measurable_add_const a) hA)]

omit [MeasurableSpace T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] in
/-- Weighting a boundedly finite measure by a bounded density remains boundedly finite. -/
private theorem weightedMeasure_isBoundedlyFinite
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} {C : ℝ} (hfC : ∀ z, |f z| ≤ C)
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    (weightedMeasure (d := d) (T := T) f y).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  have hbound : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y))) ≤
        ENNReal.ofReal (max C 0) := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self (f _)).trans ((hfC _).trans (le_max_left C 0))
  calc
    weightedMeasure (d := d) (T := T) f y B
        = ∫⁻ x in B,
            ENNReal.ofReal (f (PairFlow.incl (PairFlow.act (-x) y)))
              ∂(y.1 : Measure (EuclideanSpace ℝ (Fin d))) := by
          rw [weightedMeasure, withDensity_apply _ hB]
    _ ≤ ∫⁻ _ in B, ENNReal.ofReal (max C 0)
              ∂(y.1 : Measure (EuclideanSpace ℝ (Fin d))) :=
          setLIntegral_mono' hB fun x _ ↦ hbound x
    _ = ENNReal.ofReal (max C 0) *
              ((y.1 : Measure (EuclideanSpace ℝ (Fin d))) B) := by
          rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((Measure.isBoundedlyFinite_iff_measurable.1 y.1.2) B hB hBb)

end Weighted

end PointIntensity

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} [MeasurableSpace T]
  [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} [IsProbabilityMeasure P]

/-- Weighting a stationary random measure by a bounded measurable function of its jointly shifted
pair with a stationary mark gives a stationary random measure whose sample intensity is the
conditional expectation of the weighted unit-cube integral given the invariant sigma-field of the
pair. -/
theorem PointIntensity.weighted (hη : Measurable η) (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {f : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ} (hf : Measurable f) {C : ℝ}
    (hfC : ∀ z, |f z| ≤ C) :
    ∃ Y : Ω → Measure (EuclideanSpace ℝ (Fin d)), IsStationaryRandomMeasure Y P ∧
      (∀ᵐ ω ∂P, Y ω = (ξ ω).withDensity fun x ↦
        ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω)))) ∧
      sampleIntensity Y P =ᵐ[P]
        P⁻[fun ω ↦ ∫⁻ x in Kallenberg.euclideanCube 1,
            ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω))) ∂ξ ω |
          (Measure.vaddPairInvariants (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)) T).comap fun ω ↦ (ξ ω, η ω)] := by
  let Φ : Measure (EuclideanSpace ℝ (Fin d)) × T → Measure (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ PointIntensity.weightedMeasure (d := d) (T := T) f (PairFlow.retract z)
  have hm : Measurable Φ :=
    (PointIntensity.measurable_weightedMeasure (d := d) (T := T) hf).comp PairFlow.measurable_retract
  have he : ∀ x z, Φ (Measure.vaddPair x z) = (Φ z).translate x := by
    intro x z
    dsimp only [Φ]
    rw [PairFlow.retract_vaddPair, PointIntensity.weightedMeasure_act (d := d) hf]
  have hb : ∀ᵐ ω ∂P, (Φ (ξ ω, η ω)).IsBoundedlyFinite :=
    Eventually.of_forall fun ω ↦
      PointIntensity.weightedMeasure_isBoundedlyFinite (d := d) hfC _
  obtain ⟨hstat, hcond⟩ :=
    InvariantIntensity.functional (d := d) hη hξ hst hm he hb
  let Y : Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun ω ↦ Φ (ξ ω, η ω)
  have haeY : ∀ᵐ ω ∂P, Y ω = (ξ ω).withDensity fun x ↦
      ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω))) := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hz
    have hir : PairFlow.incl (PairFlow.retract (ξ ω, η ω)) = (ξ ω, η ω) := PairFlow.incl_retract hz
    have hfst : ((PairFlow.retract (ξ ω, η ω)).1 : Measure (EuclideanSpace ℝ (Fin d))) = ξ ω :=
      congrArg Prod.fst hir
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        PairFlow.incl (PairFlow.act (-x) (PairFlow.retract (ξ ω, η ω))) =
          Measure.vaddPair (-x) (ξ ω, η ω) := by
      intro x
      rw [PairFlow.incl_act, hir]
    dsimp only [Y, Φ, PointIntensity.weightedMeasure]
    rw [hfst]
    congr 1
    funext x
    rw [hinner x]
  have hcube : MeasurableSet (Kallenberg.euclideanCube (d := d) 1) :=
    Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hpoint : (fun ω ↦ Y ω (Kallenberg.euclideanCube 1)) =ᵐ[P]
      fun ω ↦ ∫⁻ x in Kallenberg.euclideanCube 1,
        ENNReal.ofReal (f (Measure.vaddPair (-x) (ξ ω, η ω))) ∂ξ ω := by
    filter_upwards [haeY] with ω hω
    rw [hω, withDensity_apply _ hcube]
  refine ⟨Y, hstat, haeY, hcond.trans ?_⟩
  exact condLExp_congr_ae hpoint

end Kallenberg.Internal.PalmMeasures
