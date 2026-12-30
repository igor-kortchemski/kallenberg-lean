/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # The joint shift, and a measurable integrand for the Palm measure

Shared lemmas of the proofs of Chapter 31 for the joint shift `θ_x (μ, t) = (θ_x μ, x + t)`, that is
`Measure.vaddPair`:

* the shifts are an action of the group, see `vaddPair_add` and `vaddPair_neg`;
* `(x, μ, t) ↦ θ_x (μ, t)` is jointly measurable if `μ` runs through the boundedly finite measures,
  or if `μ` is replaced by its boundedly finite version, see `boundedlyFinitePair`;
* `palmMeasureOnMap B` is a measurable version of the integrand `ξ ↦ ∫_B 1{θ_{-y} (ξ, η) ∈ ·} ξ(dy)`
  of `palmMeasureOn B`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PalmMeasures

/-! ### The algebra of the shifts -/

section Algebra

variable {E T : Type*} [MeasurableSpace E] [AddCommGroup E] [AddAction E T]

/-- The first coordinate of `θ_a z` is the translation of the first coordinate of `z`. -/
theorem vaddPair_fst (a : E) (z : Measure E × T) : (Measure.vaddPair a z).1 = z.1.map (a + ·) := rfl

variable [MeasurableAdd E]

/-- The composition law for shifts: `θ_a (θ_b z) = θ_{a + b} z`. -/
theorem vaddPair_add (a b : E) (z : Measure E × T) :
    Measure.vaddPair a (Measure.vaddPair b z) = Measure.vaddPair (a + b) z := by
  refine Prod.ext ?_ (add_vadd a b z.2).symm
  rw [vaddPair_fst, vaddPair_fst, vaddPair_fst, Measure.map_map (measurable_const_add a) (measurable_const_add b)]
  congr 1
  funext x
  exact (add_assoc a b x).symm

/-- Shifts cancel: `θ_{-a} (θ_a z) = z`. -/
theorem vaddPair_neg (a : E) (z : Measure E × T) :
    Measure.vaddPair (-a) (Measure.vaddPair a z) = z := by
  rw [vaddPair_add, neg_add_cancel, Measure.vaddPair]
  simp [vadd_eq_add]

/-- A fixed shift is measurable on all pairs of a measure and a mark. -/
theorem measurable_vaddPair_const [MeasurableSpace T] [MeasurableVAdd₂ E T] (a : E) :
    Measurable (Measure.vaddPair (S := E) (T := T) a) :=
  ((Measure.measurable_map _ (measurable_const_add a)).comp measurable_fst).prodMk (measurable_const.vadd measurable_snd)

end Algebra

/-! ### Joint measurability -/

section Measurability

variable {E T : Type*} [MeasurableSpace E] [AddCommGroup E] [Bornology E] [LocalizedSpace E] [MeasurableSpace T]

/-- The pair of a measure and a mark, with the measure replaced by its boundedly finite version. -/
noncomputable def boundedlyFinitePair (z : Measure E × T) : Measure E × T :=
  ((z.1.boundedlyFiniteVersion : Measure E), z.2)

omit [AddCommGroup E] in
/-- The map `boundedlyFinitePair` is measurable. -/
theorem measurable_boundedlyFinitePair : Measurable (boundedlyFinitePair (E := E) (T := T)) :=
  (measurable_subtype_coe.comp (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst)).prodMk
    measurable_snd

omit [AddCommGroup E] [LocalizedSpace E] [MeasurableSpace T] in
/-- If the measure of the pair `z` is boundedly finite, then `boundedlyFinitePair z` is `z`. -/
theorem boundedlyFinitePair_eq_self {z : Measure E × T} (hz : z.1.IsBoundedlyFinite) : boundedlyFinitePair z = z :=
  Prod.ext (Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz) rfl

variable [MeasurableAdd₂ E] [AddAction E T] [MeasurableVAdd₂ E T]

/-- The map `(x, μ, t) ↦ θ_x (μ, t)` is measurable when `μ` is boundedly finite. -/
theorem measurable_vaddPair_boundedlyFinite :
    Measurable (fun p : E × BoundedlyFiniteMeasure E × T =>
      Measure.vaddPair p.1 ((p.2.1 : Measure E), p.2.2)) := by
  have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := E)) := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  let K : Kernel (E × BoundedlyFiniteMeasure E × T) E := (BoundedlyFiniteMeasure.evalKernel (S := E)).comap
    (fun p ↦ p.2.1) measurable_snd.fst
  have hK : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap (κ := BoundedlyFiniteMeasure.evalKernel (S := E)) measurable_snd.fst
  refine Measurable.prodMk (Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_) (measurable_fst.vadd measurable_snd.snd)
  have hs : MeasurableSet {q : (E × BoundedlyFiniteMeasure E × T) × E | q.1.1 + q.2 ∈ A} :=
    (measurable_fst.fst.add measurable_snd) hA
  convert Kernel.measurable_kernel_prodMk_left (κ := K) hs using 1
  exact funext fun p ↦ Measure.map_apply (measurable_const_add p.1) hA

/-- The map `(x, z) ↦ θ_x z` is jointly measurable, if the measure of `z` is replaced by its
boundedly finite version. -/
theorem measurable_vaddPair_boundedlyFinitePair :
    Measurable fun p : E × (Measure E × T) ↦ Measure.vaddPair p.1 (boundedlyFinitePair p.2) :=
  measurable_vaddPair_boundedlyFinite.comp (measurable_fst.prodMk
    ((Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_snd.fst).prodMk measurable_snd.snd))

variable [MeasurableNeg E]

/-- If the measure of `z` is boundedly finite, then `y ↦ θ_{-y} z` is measurable. -/
theorem measurable_vaddPair_neg_of_isBoundedlyFinite {z : Measure E × T} (hz : z.1.IsBoundedlyFinite) :
    Measurable fun y : E ↦ Measure.vaddPair (-y) z := by
  have h : Measurable fun y : E ↦ Measure.vaddPair (-y) (boundedlyFinitePair z) :=
    measurable_vaddPair_boundedlyFinitePair.comp (measurable_neg.prodMk measurable_const)
  simpa only [boundedlyFinitePair_eq_self hz] using h

end Measurability

/-! ### The integrand of the Palm measure -/

section PalmMap

/-- The image of the restriction of `μ` to `B` under `y ↦ θ_{-y} (μ, t)`, as a function of the
boundedly finite measure `μ` and of the mark `t`. The measure `palmMeasureOn B ξ η P` is the mean of
this measure at `(ξ, η)`, see `palmMeasureOn_eq_bind_palmMeasureOnMap`. -/
noncomputable def palmMeasureOnMap {E T : Type*} [MeasurableSpace E] [AddGroup E] [Bornology E] [AddAction E T] [MeasurableSpace T]
    (B : Set E) (p : BoundedlyFiniteMeasure E × T) : Measure (Measure E × T) :=
  ((p.1 : Measure E).restrict B).map fun y ↦ Measure.vaddPair (-y) ((p.1 : Measure E), p.2)

variable {E T : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] [MeasurableNeg E] [Bornology E] [LocalizedSpace E]
  [MeasurableSpace T] [AddAction E T] [MeasurableVAdd₂ E T]

/-- The map `palmMeasureOnMap B` is measurable, for a measurable set `B`. -/
theorem measurable_palmMeasureOnMap {B : Set E} (hB : MeasurableSet B) : Measurable (palmMeasureOnMap (T := T) B) := by
  have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := E)) := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  let K : Kernel (BoundedlyFiniteMeasure E × T) E := (BoundedlyFiniteMeasure.evalKernel (S := E)).comap Prod.fst measurable_fst
  have hK : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap (κ := BoundedlyFiniteMeasure.evalKernel (S := E)) measurable_fst
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have hv : Measurable fun q : (BoundedlyFiniteMeasure E × T) × E ↦ Measure.vaddPair (-q.2) ((q.1.1 : Measure E), q.1.2) :=
    measurable_vaddPair_boundedlyFinite.comp (measurable_snd.neg.prodMk measurable_fst)
  convert Kernel.measurable_kernel_prodMk_left (κ := K) ((hv hA).inter (measurable_snd hB)) using 1
  funext p
  have hp : Measurable fun y : E ↦ Measure.vaddPair (-y) ((p.1 : Measure E), p.2) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite p.1.2
  rw [palmMeasureOnMap, Measure.map_apply hp hA, Measure.restrict_apply (hp hA)]
  rfl

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure E} {η : Ω → T}

omit [MeasurableAdd₂ E] [MeasurableNeg E] [LocalizedSpace E] [MeasurableVAdd₂ E T] in
/-- The measure `palmMeasureOn B ξ η P` is the mean of `palmMeasureOnMap B`, at the boundedly finite
version of `ξ` and at `η`. -/
theorem palmMeasureOn_eq_bind_palmMeasureOnMap (hξ : IsRandomMeasure ξ P) (B : Set E) :
    palmMeasureOn B ξ η P = P.bind fun ω ↦ palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω) := by
  refine Measure.bind_congr_right ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  simp [palmMeasureOnMap, Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]

/-- The integrand of `palmMeasureOn_eq_bind_palmMeasureOnMap` is almost everywhere measurable. -/
theorem aemeasurable_palmMeasureOnMap (hξ : IsRandomMeasure ξ P) (hη : Measurable η) {B : Set E} (hB : MeasurableSet B) :
    AEMeasurable (fun ω ↦ palmMeasureOnMap B ((ξ ω).boundedlyFiniteVersion, η ω)) P :=
  ((measurable_palmMeasureOnMap hB).comp
    ((Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable).prodMk hη)).aemeasurable

end PalmMap

end Kallenberg.Internal.PalmMeasures
