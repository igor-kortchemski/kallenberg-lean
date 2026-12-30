/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.SeparateShifts
-- `import all` for the private `measurable_diagShift`, `measurable_targetShift`
import all Kallenberg.Internal.ParticleSystems.SeparateShifts
-- `import all` for the private `measurable_vadd_flat`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Auxiliary results: Variance of translated masses

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open AffineSubspace Submodule
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.SpanningFlats

open AffineSubspace Submodule

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

local notation "F" => Flat D k

/-- The second moment measure is invariant under simultaneous translation on measurable
rectangles when the random measure is stationary. -/
private lemma map_diagShift_rectangle {η : Ω → Measure F}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ D) η P) (x : D) {A B : Set F}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (secondMomentMeasure η P).map (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) (A ×ˢ B) =
      secondMomentMeasure η P (A ×ˢ B) := by
  have hv : Measurable fun a : F => x +ᵥ a := measurable_vadd_flat x
  have hx : Measurable fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2) := Kallenberg.Internal.ParticleSystems.SeparateShifts.measurable_diagShift x
  have hA' : MeasurableSet ((x +ᵥ ·) ⁻¹' A) := hv hA
  have hB' : MeasurableSet ((x +ᵥ ·) ⁻¹' B) := hv hB
  have hpre : (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) ⁻¹' (A ×ˢ B) =
      ((x +ᵥ ·) ⁻¹' A) ×ˢ ((x +ᵥ ·) ⁻¹' B) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_prod]
  rw [Measure.map_apply hx (hA.prod hB), hpre]
  rw [MomentMeasure.rectangle hη.toIsRandomMeasure hA' hB',
    MomentMeasure.rectangle hη.toIsRandomMeasure hA hB]
  have hu : Measurable fun m : Measure F => m A * m B :=
    (Measure.measurable_coe hA).mul (Measure.measurable_coe hB)
  have hcomp := ((hη.identDistrib_vadd x (by simp)).comp hu).lintegral_eq
  calc ∫⁻ ω, η ω ((x +ᵥ ·) ⁻¹' A) * η ω ((x +ᵥ ·) ⁻¹' B) ∂P
      = ∫⁻ ω, (η ω).map (x +ᵥ ·) A * (η ω).map (x +ᵥ ·) B ∂P := by
        apply lintegral_congr
        intro ω
        rw [Measure.map_apply hv hA, Measure.map_apply hv hB]
    _ = ∫⁻ ω, η ω A * η ω B ∂P := by
        simpa only [Function.comp_apply] using hcomp

/-- The second moment measure is invariant under simultaneous translation when the random
measure is stationary. -/
private lemma map_diagShift_eq {η : Ω → Measure F}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ D) η P)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) (x : D) :
    (secondMomentMeasure η P).map (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) =
      secondMomentMeasure η P := by
  let C : Set (Set (F × F)) :=
    Set.image2 (fun (s : Set F) (t : Set F) => s ×ˢ t)
      { s : Set F | MeasurableSet s } { t : Set F | MeasurableSet t }
  let B : ℕ → Set (F × F) := fun n =>
    LocalizedSpace.seq F n ×ˢ LocalizedSpace.seq F n
  have hcover : ⋃ n, B n = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    have ha : a ∈ ⋃ n, LocalizedSpace.seq F n := by
      rw [LocalizedSpace.iUnion_seq]
      trivial
    have hb : b ∈ ⋃ n, LocalizedSpace.seq F n := by
      rw [LocalizedSpace.iUnion_seq]
      trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hb
    refine Set.mem_iUnion.2 ⟨max n m, ?_⟩
    exact ⟨LocalizedSpace.monotone_seq (le_max_left n m) hn,
      LocalizedSpace.monotone_seq (le_max_right n m) hm⟩
  have hB : ∀ n, B n ∈ C := fun n => by
    change LocalizedSpace.seq F n ×ˢ LocalizedSpace.seq F n ∈
      Set.image2 (fun (s : Set F) (t : Set F) => s ×ˢ t)
        { s : Set F | MeasurableSet s } { t : Set F | MeasurableSet t }
    exact Set.mem_image2_of_mem
      (LocalizedSpace.measurableSet_seq (S := F) n)
      (LocalizedSpace.measurableSet_seq (S := F) n)
  have hfinB : ∀ n, secondMomentMeasure η P (B n) ≠ ∞ := fun n =>
    ne_of_lt (hfin.measure_lt_top_of_isBounded
      (Bornology.IsBounded.prod (LocalizedSpace.isBounded_seq n)
        (LocalizedSpace.isBounded_seq n)))
  have heq : ∀ s ∈ C, secondMomentMeasure η P s =
      (secondMomentMeasure η P).map
        (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) s := by
    rintro _ ⟨A, hA, B', hB', rfl⟩
    exact (map_diagShift_rectangle hη x hA hB').symm
  have hEq : secondMomentMeasure η P =
      (secondMomentMeasure η P).map
        (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) :=
    Measure.ext_of_generateFrom_of_iUnion (μ := secondMomentMeasure η P)
      (ν := (secondMomentMeasure η P).map
        (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)))
      C B generateFrom_prod.symm isPiSystem_prod hcover hB hfinB heq
  exact hEq.symm

/-- Separate translation invariance of the second moment measure under the spanning condition. -/
private lemma separate_shift {η : Ω → Measure F}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ D) η P)
    (hspan : ∀ᵐ p ∂(secondMomentMeasure η P),
      p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) (x : D) :
    (secondMomentMeasure η P).map (fun p : F × F => (x +ᵥ p.1, p.2)) =
      secondMomentMeasure η P :=
  SeparateShifts.separate hfin (fun z => map_diagShift_eq hη hfin z) hspan x

/-- The elementary inequality `2 b a ≤ a² + b²` in `ℝ≥0∞`. -/
private lemma mul_add_le_add_mul (a b : ℝ≥0∞) :
    b * a + b * a ≤ a * a + b * b := by
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  have hL : b * a + b * a ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hb ha, ENNReal.mul_ne_top hb ha⟩
  have hR : a * a + b * b ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha ha, ENNReal.mul_ne_top hb hb⟩
  refine (ENNReal.toReal_le_toReal hL hR).mp ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hb ha) (ENNReal.mul_ne_top hb ha),
    ENNReal.toReal_add (ENNReal.mul_ne_top ha ha) (ENNReal.mul_ne_top hb hb)]
  simp only [ENNReal.toReal_mul]
  nlinarith [sq_nonneg (a.toReal - b.toReal)]

/-- The equality `2 b a = a² + b²` in `ℝ≥0∞` with finite `a` and `b` forces `a = b`. -/
private lemma eq_of_mul_add_eq_add_mul {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞)
    (h : b * a + b * a = a * a + b * b) : a = b := by
  have hreal : (b * a + b * a).toReal = (a * a + b * b).toReal := by rw [h]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hb ha) (ENNReal.mul_ne_top hb ha),
    ENNReal.toReal_add (ENNReal.mul_ne_top ha ha) (ENNReal.mul_ne_top hb hb)]
    at hreal
  simp only [ENNReal.toReal_mul] at hreal
  have hsq : (a.toReal - b.toReal) ^ 2 = 0 := by nlinarith
  have hdiff : a.toReal - b.toReal = 0 := sq_eq_zero_iff.mp hsq
  have hval : a.toReal = b.toReal := by linarith
  exact (ENNReal.toReal_eq_toReal_iff' ha hb).mp hval

/-- For a fixed shift and a bounded open set of flats, the translated mass agrees with the
original mass almost surely. -/
private lemma ae_mass_eq_of_open_bounded {η : Ω → Measure F}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ D) η P)
    (hspan : ∀ᵐ p ∂(secondMomentMeasure η P),
      p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) (x : D)
    {U : Set F} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) :
    ∀ᵐ ω ∂P, η ω U = (η ω).map (x +ᵥ ·) U := by
  have hU : MeasurableSet U := hUo.measurableSet
  have hv : Measurable fun a : F => x +ᵥ a := measurable_vadd_flat x
  let Ux : Set F := (x +ᵥ ·) ⁻¹' U
  have hUx : MeasurableSet Ux := hv hU
  have hUbx : Bornology.IsBounded Ux := FlatCoordinates.bounded_preimage x hUb
  let X : Ω → ℝ≥0∞ := fun ω => η ω U
  let Y : Ω → ℝ≥0∞ := fun ω => η ω Ux
  have hXm : Measurable X := (Measure.measurable_coe hU).comp hη.toIsRandomMeasure.measurable
  have hYm : Measurable Y := (Measure.measurable_coe hUx).comp hη.toIsRandomMeasure.measurable
  have hXX_fin : ∫⁻ ω, X ω * X ω ∂P < ∞ := by
    have hbdd : Bornology.IsBounded (U ×ˢ U) := Bornology.IsBounded.prod hUb hUb
    have hlt := hfin.measure_lt_top_of_isBounded hbdd
    rw [MomentMeasure.rectangle hη.toIsRandomMeasure hU hU] at hlt
    exact hlt
  have hXY_eq : ∫⁻ ω, Y ω * X ω ∂P = ∫⁻ ω, X ω * X ω ∂P := by
    have hrect : ∫⁻ ω, Y ω * X ω ∂P = secondMomentMeasure η P (Ux ×ˢ U) := by
      rw [MomentMeasure.rectangle hη.toIsRandomMeasure hUx hU]
    rw [hrect]
    have hmap := congrArg (fun ν : Measure (F × F) => ν (U ×ˢ U))
      (separate_shift hη hspan hfin x)
    rw [Measure.map_apply (Kallenberg.Internal.ParticleSystems.SeparateShifts.measurable_targetShift x) (hU.prod hU)] at hmap
    have hpre : (fun p : F × F => (x +ᵥ p.1, p.2)) ⁻¹' (U ×ˢ U) = Ux ×ˢ U := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Ux]
    rw [hpre] at hmap
    rw [hmap]
    exact MomentMeasure.rectangle hη.toIsRandomMeasure hU hU
  have hYY_eq : ∫⁻ ω, Y ω * Y ω ∂P = ∫⁻ ω, X ω * X ω ∂P := by
    have hrect : ∫⁻ ω, Y ω * Y ω ∂P = secondMomentMeasure η P (Ux ×ˢ Ux) := by
      rw [MomentMeasure.rectangle hη.toIsRandomMeasure hUx hUx]
    rw [hrect]
    have hmap := congrArg (fun ν : Measure (F × F) => ν (U ×ˢ U))
      (map_diagShift_eq hη hfin x)
    have hx : Measurable fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2) :=
      Kallenberg.Internal.ParticleSystems.SeparateShifts.measurable_diagShift x
    rw [Measure.map_apply hx (hU.prod hU)] at hmap
    have hpre : (fun p : F × F => (x +ᵥ p.1, x +ᵥ p.2)) ⁻¹' (U ×ˢ U) = Ux ×ˢ Ux := by
      ext p
      simp only [Set.mem_preimage, Set.mem_prod, Ux]
    rw [hpre] at hmap
    rw [hmap]
    exact MomentMeasure.rectangle hη.toIsRandomMeasure hU hU
  have hXfin : ∀ᵐ ω ∂P, X ω ≠ ∞ := by
    filter_upwards [hη.toIsRandomMeasure.ae_isBoundedlyFinite] with ω hω
    exact ne_of_lt (hω.measure_lt_top_of_isBounded hUb)
  have hYfin : ∀ᵐ ω ∂P, Y ω ≠ ∞ := by
    filter_upwards [hη.toIsRandomMeasure.ae_isBoundedlyFinite] with ω hω
    exact ne_of_lt (hω.measure_lt_top_of_isBounded hUbx)
  let f : Ω → ℝ≥0∞ := fun ω => Y ω * X ω + Y ω * X ω
  let g : Ω → ℝ≥0∞ := fun ω => X ω * X ω + Y ω * Y ω
  have hYXm : Measurable fun ω => Y ω * X ω := hYm.mul hXm
  have hXXm : Measurable fun ω => X ω * X ω := hXm.mul hXm
  have hYYm : Measurable fun ω => Y ω * Y ω := hYm.mul hYm
  have hfg : f ≤ᵐ[P] g := Filter.Eventually.of_forall fun ω =>
    mul_add_le_add_mul (X ω) (Y ω)
  have hf_int : ∫⁻ ω, f ω ∂P =
      ∫⁻ ω, Y ω * X ω ∂P + ∫⁻ ω, Y ω * X ω ∂P :=
    lintegral_add_left hYXm (fun ω => Y ω * X ω)
  have hg_int : ∫⁻ ω, g ω ∂P =
      ∫⁻ ω, X ω * X ω ∂P + ∫⁻ ω, Y ω * Y ω ∂P :=
    lintegral_add_left hXXm (fun ω => Y ω * Y ω)
  have hf_ne_top : ∫⁻ ω, f ω ∂P ≠ ∞ := by
    rw [hf_int, hXY_eq]
    exact ENNReal.add_ne_top.mpr ⟨ne_of_lt hXX_fin, ne_of_lt hXX_fin⟩
  have hgf : ∫⁻ ω, g ω ∂P ≤ ∫⁻ ω, f ω ∂P := by
    rw [hf_int, hg_int, hXY_eq, hYY_eq]
  have hEq_ae : f =ᵐ[P] g :=
    ae_eq_of_ae_le_of_lintegral_le hfg hf_ne_top (hXXm.add hYYm).aemeasurable hgf
  have hXY_ae : X =ᵐ[P] Y := by
    filter_upwards [hEq_ae, hXfin, hYfin] with ω hEqω hXω hYω
    exact eq_of_mul_add_eq_add_mul hXω hYω hEqω
  filter_upwards [hXY_ae] with ω hω
  rw [Measure.map_apply hv hU]
  exact hω

/-- For a fixed shift, a stationary random measure on flats with boundedly finite second moment
measure satisfying the spanning condition is almost surely invariant. -/
private lemma ae_map_vadd_eq {η : Ω → Measure F}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ D) η P)
    (hspan : ∀ᵐ p ∂(secondMomentMeasure η P),
      p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) (x : D) :
    ∀ᵐ ω ∂P, (η ω).map (x +ᵥ ·) = η ω := by
  have : ProperSpace F := (properSpace_and_standardBorelSpace_flat (E := D) (k := k)).1
  have hv : Measurable fun a : F => x +ᵥ a := measurable_vadd_flat x
  have hbdd_map : ∀ᵐ ω ∂P, ((η ω).map (x +ᵥ ·)).IsBoundedlyFinite := by
    filter_upwards [hη.toIsRandomMeasure.ae_isBoundedlyFinite] with ω hω
    rw [Measure.isBoundedlyFinite_iff_measurable]
    intro B hB hBb
    rw [Measure.map_apply hv hB]
    exact hω.measure_lt_top_of_isBounded (FlatCoordinates.bounded_preimage x hBb)
  have heq := CommonShifts.ae_ext_open (S := F)
    (μ := η) (ν := fun ω => (η ω).map (x +ᵥ ·))
    hη.toIsRandomMeasure.ae_isBoundedlyFinite hbdd_map
    (fun U hUo hUb => ae_mass_eq_of_open_bounded hη hspan hfin x hUo hUb)
  filter_upwards [heq] with ω hω
  exact hω.symm

end Kallenberg.Internal.ParticleSystems.SpanningFlats

namespace Kallenberg.Internal.ParticleSystems

/-- [kallenberg2021], Theorem 30.17: a stationary random measure on the `k`-flats of `ℝ^d` whose
second moment measure is boundedly finite is almost surely invariant under all translations when
almost every pair of flats in its second moment measure has directions spanning `ℝ^d`. -/
theorem ae_forall_map_vadd_eq_of_ae_direction_sup_direction_eq_top {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
    {η : Ω → Measure (Flat (EuclideanSpace ℝ (Fin d)) k)}
    (hη : IsStationaryAlong (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) η P)
    (hspan : ∀ᵐ p ∂(secondMomentMeasure η P),
      p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (hfin : (secondMomentMeasure η P).IsBoundedlyFinite) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin d), (η ω).map (x +ᵥ ·) = η ω := by
  exact (forall_ae_map_vadd_eq_iff_ae_forall hη.toIsRandomMeasure).mp
    (fun x => SpanningFlats.ae_map_vadd_eq hη hspan hfin x)

end Kallenberg.Internal.ParticleSystems
