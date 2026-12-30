/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.DirectionRatios
-- `import all` for the private `isFiniteMeasure_map_uniformMeasure`
import all Kallenberg.Internal.ParticleSystems.DirectionRatios
public import Kallenberg.Internal.ParticleSystems.ParallelValues
public import Kallenberg.Internal.ParticleSystems.CommonShifts
public import Kallenberg.Internal.ParticleSystems.ProjectionSpace
public import Kallenberg.Internal.ParticleSystems.FlatShifts
-- `import all` for the private `continuous_projection`, `measurable_vadd_flat`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates

import Kallenberg.VagueConvergence.VagueTopology
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Recovering masses from directional densities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

open AffineSubspace Submodule

namespace DensityFlats

variable {d k : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "F" => Flat D k
local notation "G" => Grassmannian D k

/-- The map sending a flat to the orthogonal projection on its direction is continuous. -/
private theorem continuous_dirProj :
    Continuous fun b : F => b.direction.projection :=
  continuous_projection.comp FlatShifts.continuous_direction

/-- The map sending a flat to the orthogonal projection on its direction is measurable. -/
private theorem measurable_dirProj :
    Measurable fun b : F => b.direction.projection :=
  continuous_dirProj.measurable

/-- The invariant measure on the Grassmannian is finite. -/
theorem isFiniteMeasure_uniformMeasure :
    IsFiniteMeasure (Grassmannian.uniformMeasure D k) := by
  unfold Grassmannian.uniformMeasure
  exact Measure.isFiniteMeasure_map _ _

/-- Shifting a boundedly finite measure on the flats by a fixed vector preserves bounded
finiteness. -/
theorem isBoundedlyFinite_map_vadd {μ : Measure F} (hμ : μ.IsBoundedlyFinite) (x : D) :
    (μ.map (x +ᵥ ·)).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hBmeas hBbdd
  rw [Measure.map_apply (measurable_vadd_flat x) hBmeas]
  exact hμ.measure_lt_top_of_isBounded (FlatCoordinates.bounded_preimage x hBbdd)

/-- The closed inner sets of the directional density increase with the stage. -/
private theorem monotone_inner (U : Set F) :
    Monotone fun j : ℕ => (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ := by
  intro j j' hjj'
  simp only [Set.compl_subset_compl]
  apply Metric.thickening_mono _ _
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.succ_le_succ hjj'

/-- Every closed inner set of the directional density is contained in `U`. -/
private theorem subset_inner (U : Set F) (j : ℕ) :
    (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ ⊆ U := by
  intro y hy
  by_contra hyn
  apply hy
  rw [Metric.mem_thickening_iff]
  exact ⟨y, hyn, by simpa using (show (0 : ℝ) < 1 / ((j : ℝ) + 1) by positivity)⟩

/-- For an open set `U`, the closed inner sets of the directional density exhaust `U`. -/
private theorem iUnion_inner (U : Set F) (hU : IsOpen U) :
    (⋃ j : ℕ, (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ) = U := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun j => subset_inner U j
  · intro y hy
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hnpos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / n := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.le_succ n
    have hlt : (1 : ℝ) / n < ε := by
      rw [div_lt_iff₀ hnpos]
      rw [div_lt_iff₀ hε] at hn
      linarith
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp only [Set.mem_compl_iff, Metric.mem_thickening_iff, not_exists, not_and, not_lt]
    intro z hz
    have hdist : ε ≤ dist y z := by
      by_contra hlt'
      push Not at hlt'
      have hmem : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, dist_comm]
        exact hlt'
      exact hz (hball hmem)
    exact hle.trans (hlt.le.trans hdist)

/-- The directional stage is increasing in the stage index. -/
private theorem monotone_stage (U : Set F) (t : G) (x : D) (m : Measure F) :
    Monotone fun j : ℕ => DirectionRatios.stage j U t x m := by
  intro j j' hjj'
  unfold DirectionRatios.stage
  refine limsup_le_limsup ?_
  filter_upwards with n
  refine ENNReal.div_le_div_right ?_ _
  refine measure_mono ?_
  rintro b ⟨hb, hxb⟩
  exact ⟨hb, monotone_inner U hjj' hxb⟩

/-- The directional stage is the limsup of the ratios of the pushed-forward restricted measure. -/
private theorem stage_eq_limsup_ratio (U : Set F) (j : ℕ) (t : G) (x : D) (m : Measure F) :
    DirectionRatios.stage j U t x m =
      limsup (fun n : ℕ =>
        ((m.restrict ((x +ᵥ ·) ⁻¹' (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ)).map
            (fun b : F => b.direction.projection))
          (Metric.closedBall t.projection (1 / ((n : ℝ) + 1))) /
        ((Grassmannian.uniformMeasure D k).map Grassmannian.projection)
          (Metric.closedBall t.projection (1 / ((n : ℝ) + 1)))) atTop := by
  unfold DirectionRatios.stage
  congr 1
  funext n
  congr 1
  set S : Set F := (x +ᵥ ·) ⁻¹' (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ
  set f : F → (D →L[ℝ] D) := fun b => b.direction.projection
  have hball : MeasurableSet (Metric.closedBall t.projection (1 / ((n : ℝ) + 1))) :=
    Metric.isClosed_closedBall.measurableSet
  have hpre : MeasurableSet (f ⁻¹' Metric.closedBall t.projection (1 / ((n : ℝ) + 1))) :=
    measurable_dirProj hball
  rw [Measure.map_apply measurable_dirProj hball, Measure.restrict_apply hpre]
  have hset : (f ⁻¹' Metric.closedBall t.projection (1 / ((n : ℝ) + 1))) ∩ S =
      {b : F | dist b.direction.projection t.projection ≤ 1 / ((n : ℝ) + 1) ∧
        x +ᵥ b ∈ (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ} := by
    ext b
    simp [f, S, Metric.mem_closedBall]
  rw [hset]

/-- The integral of the directional stage is the mass of the shifted inner set. -/
private theorem lintegral_stage_eq (U : Set F) (hUbdd : Bornology.IsBounded U)
    (j : ℕ) (x : D) {m : Measure F} (hm : m.IsBoundedlyFinite)
    (hac : m.map Flat.direction ≪ Grassmannian.uniformMeasure D k) :
    ∫⁻ t, DirectionRatios.stage j U t x m ∂(Grassmannian.uniformMeasure D k)
      = m ((x +ᵥ ·) ⁻¹' (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ) := by
  set lam0 : Measure G := Grassmannian.uniformMeasure D k
  set L : Measure (D →L[ℝ] D) :=
    lam0.map (Grassmannian.projection (E := D) (k := k)) with hL_def
  set f : F → (D →L[ℝ] D) := fun b => b.direction.projection
  set S : Set F := (x +ᵥ ·) ⁻¹' (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ
  set ρ : Measure (D →L[ℝ] D) := (m.restrict S).map f
  have hρ_fin : IsFiniteMeasure ρ := by
    have hmS : m S < ∞ := by
      have hsub : S ⊆ (x +ᵥ ·) ⁻¹' U := fun b hb => subset_inner U j hb
      exact (measure_mono hsub).trans_lt
        (hm.measure_lt_top_of_isBounded (FlatCoordinates.bounded_preimage x hUbdd))
    have hρ_univ : ρ Set.univ = m S := by
      rw [Measure.map_apply measurable_dirProj MeasurableSet.univ]
      simp only [Set.preimage_univ]
      rw [Measure.restrict_apply MeasurableSet.univ]
      simp
    exact ⟨by rwa [hρ_univ]⟩
  have hL_fin : IsFiniteMeasure L := by
    rw [hL_def]
    exact DirectionRatios.isFiniteMeasure_map_uniformMeasure
  have : IsFiniteMeasure L := hL_fin
  have : IsFiniteMeasure ρ := hρ_fin
  have hL_sigma : SigmaFinite L := inferInstance
  have hρ_sfinite : SFinite ρ := inferInstance
  have hρ_ac : ρ ≪ L := by
    intro A hA
    obtain ⟨B, hAB, hBmeas, hBzero⟩ := MeasureTheory.exists_measurable_superset_of_null hA
    have hprojB : MeasurableSet ((Grassmannian.projection (E := D) (k := k)) ⁻¹' B) :=
      continuous_projection.measurable hBmeas
    have hlamB : lam0 ((Grassmannian.projection (E := D) (k := k)) ⁻¹' B) = 0 := by
      have hmap : L B = 0 := hBzero
      rw [Measure.map_apply continuous_projection.measurable hBmeas] at hmap
      exact hmap
    have hmB : m (f ⁻¹' B) = 0 := by
      have h1 : (m.map Flat.direction) ((Grassmannian.projection (E := D) (k := k)) ⁻¹' B) = 0 :=
        hac hlamB
      rw [Measure.map_apply FlatShifts.continuous_direction.measurable hprojB] at h1
      have hfeq : f ⁻¹' B =
          Flat.direction ⁻¹' ((Grassmannian.projection (E := D) (k := k)) ⁻¹' B) := rfl
      rwa [hfeq]
    have hρB : ρ B = 0 := by
      rw [Measure.map_apply measurable_dirProj hBmeas]
      exact le_antisymm ((Measure.restrict_apply_le S (f ⁻¹' B)).trans (le_of_eq hmB))
        (by positivity)
    exact le_antisymm ((measure_mono hAB).trans (le_of_eq hρB)) (by positivity)
  have hbes : ∀ᵐ p ∂L,
      Tendsto (fun r : ℝ => ρ (Metric.closedBall p r) / L (Metric.closedBall p r))
        (𝓝[>] 0) (𝓝 ((Measure.rnDeriv ρ L) p)) :=
    Besicovitch.ae_tendsto_rnDeriv ρ L
  have hlim : ∀ᵐ p ∂L,
      limsup (fun n : ℕ => ρ (Metric.closedBall p (1 / ((n : ℝ) + 1))) /
        L (Metric.closedBall p (1 / ((n : ℝ) + 1)))) atTop =
      (Measure.rnDeriv ρ L) p := by
    have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Filter.Eventually.of_forall fun n => by
          rw [Set.mem_Ioi]
          positivity⟩
    filter_upwards [hbes] with p hp
    exact (hp.comp hr).limsup_eq
  have hlim_pull : ∀ᵐ t ∂lam0,
      limsup (fun n : ℕ => ρ (Metric.closedBall t.projection (1 / ((n : ℝ) + 1))) /
        L (Metric.closedBall t.projection (1 / ((n : ℝ) + 1)))) atTop =
      (Measure.rnDeriv ρ L) (t.projection) :=
    ae_of_ae_map continuous_projection.measurable.aemeasurable hlim
  have hstage_rn : ∀ᵐ t ∂lam0,
      DirectionRatios.stage j U t x m = (Measure.rnDeriv ρ L) (t.projection) := by
    filter_upwards [hlim_pull] with t ht
    rw [stage_eq_limsup_ratio U j t x m]
    exact ht
  calc
    ∫⁻ t, DirectionRatios.stage j U t x m ∂lam0
        = ∫⁻ t, (Measure.rnDeriv ρ L) (t.projection) ∂lam0 :=
          lintegral_congr_ae hstage_rn
    _ = ∫⁻ p, (Measure.rnDeriv ρ L) p ∂(lam0.map Grassmannian.projection) :=
          (lintegral_map (Measure.measurable_rnDeriv ρ L) continuous_projection.measurable).symm
    _ = ∫⁻ p, (Measure.rnDeriv ρ L) p ∂L := by rw [← hL_def]
    _ = (L.withDensity (Measure.rnDeriv ρ L)) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ]
          simp
    _ = ρ Set.univ := by rw [Measure.withDensity_rnDeriv_eq ρ L hρ_ac]
    _ = m S := by
          rw [Measure.map_apply measurable_dirProj MeasurableSet.univ]
          simp only [Set.preimage_univ]
          rw [Measure.restrict_apply MeasurableSet.univ]
          simp

/-- The directional density along a flat, as a function of the flat. -/
noncomputable def densityPath (U : Set F) (m : BoundedlyFiniteMeasure F) : F → ℝ≥0∞ :=
  fun a => DirectionRatios.density U a.direction a.nearestPoint (m : Measure F)

/-- The map sending a measure to its directional density path is measurable. -/
theorem measurable_densityPath (U : Set F) :
    Measurable fun m : Measure F => densityPath U m.boundedlyFiniteVersion := by
  rw [measurable_pi_iff]
  intro a
  have hstage : Measurable fun q : BoundedlyFiniteMeasure F =>
      DirectionRatios.density U a.direction a.nearestPoint (q : Measure F) := by
    have hd := DirectionRatios.measurable_density (d := d) (k := k) U
    have hpair : Measurable fun q : BoundedlyFiniteMeasure F =>
        ((a.direction, a.nearestPoint), q) :=
      (measurable_const.prodMk measurable_const).prodMk measurable_id
    have hres := hd.comp hpair
    exact hres
  have hver : Measurable (Measure.boundedlyFiniteVersion : Measure F → BoundedlyFiniteMeasure F) :=
    Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq.1
  have hres := hstage.comp hver
  exact hres

/-- The integral of the directional density over the invariant measure is the mass of the
shifted set. -/
theorem lintegral_density (U : Set F) (hUopen : IsOpen U) (hUbdd : Bornology.IsBounded U)
    (x : D) {m : Measure F} (hm : m.IsBoundedlyFinite)
    (hac : m.map Flat.direction ≪ Grassmannian.uniformMeasure D k) :
    ∫⁻ t, DirectionRatios.density U t x m ∂(Grassmannian.uniformMeasure D k)
      = m ((x +ᵥ ·) ⁻¹' U) := by
  set lam0 : Measure G := Grassmannian.uniformMeasure D k
  set Uj : ℕ → Set F := fun j => (Metric.thickening (1 / ((j : ℝ) + 1)) Uᶜ)ᶜ
  set S : ℕ → Set F := fun j => (x +ᵥ ·) ⁻¹' Uj j
  have hmeas_stage : ∀ j, Measurable fun t : G => DirectionRatios.stage j U t x m := by
    intro j
    have hstage : Measurable fun p : (G × D) × BoundedlyFiniteMeasure F =>
        DirectionRatios.stage j U p.1.1 p.1.2 p.2.toMeasure :=
      DirectionRatios.measurable_stage j U
    let m' : BoundedlyFiniteMeasure F := ⟨m, hm⟩
    have hpair : Measurable fun t : G => ((t, x), m') :=
      (measurable_id.prodMk measurable_const).prodMk measurable_const
    have hres := hstage.comp hpair
    exact hres
  have hlint_stage : ∀ j, ∫⁻ t, DirectionRatios.stage j U t x m ∂lam0 = m (S j) :=
    fun j => lintegral_stage_eq U hUbdd j x hm hac
  have hmono : Monotone S := by
    intro j j' hjj'
    exact Set.preimage_mono (monotone_inner U hjj')
  have hS_union : (⋃ j : ℕ, S j) = (x +ᵥ ·) ⁻¹' U := by
    have hpre : (⋃ j : ℕ, S j) = (x +ᵥ ·) ⁻¹' (⋃ j : ℕ, Uj j) := by
      ext b
      simp [S]
    rw [hpre, iUnion_inner U hUopen]
  calc
    ∫⁻ t, DirectionRatios.density U t x m ∂lam0
        = ∫⁻ t, ⨆ j, DirectionRatios.stage j U t x m ∂lam0 := rfl
    _ = ⨆ j, ∫⁻ t, DirectionRatios.stage j U t x m ∂lam0 := by
          apply lintegral_iSup hmeas_stage
          intro j j' hjj' t
          exact monotone_stage U t x m hjj'
    _ = ⨆ j, m (S j) := by simp_rw [hlint_stage]
    _ = m (⋃ j, S j) := (hmono.measure_iUnion).symm
    _ = m ((x +ᵥ ·) ⁻¹' U) := by rw [hS_union]

end DensityFlats

section DensityFlatsTarget

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d k : ℕ}
variable {u : Submodule ℝ (EuclideanSpace ℝ (Fin d))}

local notation "D" => EuclideanSpace ℝ (Fin d)
local notation "F" => Flat D k
local notation "G" => Grassmannian D k
local notation "lam0" => Grassmannian.uniformMeasure D k

/-- For [kallenberg2021], Theorem 30.18 (Papangelou, Kallenberg), let `u` be a linear subspace of
`ℝ^d` with `dim u + k = d + 1`, and let `η` be a `u`-stationary random measure on the space of
`k`-flats. If almost surely the image of `η` under the map sending each flat to its direction is
absolutely continuous with respect to the invariant measure `λ_k`, then outside one null event
`θ_x η = η` for every `x ∈ ℝ^d`. The dimension condition forces `k ≥ 1`. It is not needed that
`k < d`. -/
theorem ae_forall_map_vadd_eq_of_map_direction_absolutelyContinuous
    (hu : Module.finrank ℝ u + k = d + 1)
    {η : Ω → Measure (Flat (EuclideanSpace ℝ (Fin d)) k)} (hη : IsStationaryAlong u η P)
    (hac : ∀ᵐ ω ∂P, (η ω).map Flat.direction ≪
      Grassmannian.uniformMeasure (EuclideanSpace ℝ (Fin d)) k) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin d), (η ω).map (x +ᵥ ·) = η ω := by
  have : ProperSpace F := (properSpace_and_standardBorelSpace_flat (E := D) (k := k)).1
  have : CompactSpace G := compactSpace_grassmannian (E := D) (k := k)
  have hVersion := Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq (S := F)
  have hη_meas : Measurable η := hη.toIsRandomMeasure.measurable
  have hη_bf : ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite := hη.toIsRandomMeasure.ae_isBoundedlyFinite
  have hη'_meas : Measurable fun ω : Ω => (η ω).boundedlyFiniteVersion :=
    hVersion.1.comp hη_meas
  have hfor : ∀ x : D, ∀ᵐ ω ∂P, (η ω).map (x +ᵥ ·) = η ω := by
    intro x
    apply CommonShifts.ae_ext_open
    · filter_upwards [hη_bf] with ω hω
      exact DensityFlats.isBoundedlyFinite_map_vadd hω x
    · exact hη_bf
    · intro U hUopen hUbdd
      let X : F → Ω → ℝ≥0∞ := fun a ω =>
        DensityFlats.densityPath U ((η ω).boundedlyFiniteVersion) a
      have hX : Measurable fun p : F × Ω => X p.1 p.2 := by
        have hd := DirectionRatios.measurable_density (d := d) (k := k) U
        have hdir : Measurable fun p : F × Ω => p.1.direction :=
          FlatShifts.continuous_direction.measurable.comp measurable_fst
        have hnp : Measurable fun p : F × Ω => p.1.nearestPoint :=
          FlatShifts.continuous_nearestPoint.measurable.comp measurable_fst
        have hnf : Measurable fun p : F × Ω => (η p.2).boundedlyFiniteVersion :=
          hη'_meas.comp measurable_snd
        have hpair : Measurable fun p : F × Ω =>
            ((p.1.direction, p.1.nearestPoint), (η p.2).boundedlyFiniteVersion) :=
          (hdir.prodMk hnp).prodMk hnf
        have hres := hd.comp hpair
        exact hres
      have hstat : IsStationaryProcessAlong u X P := by
        intro h hh
        have hΦ : Measurable fun m : Measure F =>
            DensityFlats.densityPath U m.boundedlyFiniteVersion :=
          DensityFlats.measurable_densityPath U
        have hvadd_meas : Measurable fun b : F => h +ᵥ b :=
          measurable_vadd_flat h
        have hmap_meas : Measurable fun ω : Ω => (η ω).map (h +ᵥ ·) :=
          (Measure.measurable_map (fun b : F => h +ᵥ b) hvadd_meas).comp hη_meas
        let Y₁ : Ω → (F → ℝ≥0∞) := fun ω =>
          DensityFlats.densityPath U ((η ω).map (h +ᵥ ·)).boundedlyFiniteVersion
        let Y₂ : Ω → (F → ℝ≥0∞) := fun ω =>
          DensityFlats.densityPath U (η ω).boundedlyFiniteVersion
        let Z : Ω → (F → ℝ≥0∞) := fun ω a => X (h +ᵥ a) ω
        have hY₁_meas : Measurable Y₁ := hΦ.comp hmap_meas
        have hcomp : IdentDistrib Y₁ Y₂ P P := by
          have h := (hη.identDistrib_vadd h hh).comp hΦ
          exact h
        have hgood : ∀ᵐ ω ∂P,
            (η ω).IsBoundedlyFinite ∧ ((η ω).map (h +ᵥ ·)).IsBoundedlyFinite := by
          filter_upwards [hη_bf] with ω hω
          exact ⟨hω, DensityFlats.isBoundedlyFinite_map_vadd hω h⟩
        have heq : Y₁ =ᵐ[P] Z := by
          filter_upwards [hgood] with ω hω
          funext a
          have hver_η : ((η ω).boundedlyFiniteVersion : Measure F) = η ω :=
            hVersion.2 (η ω) hω.1
          have hver_map : (((η ω).map (h +ᵥ ·)).boundedlyFiniteVersion : Measure F) =
              (η ω).map (h +ᵥ ·) :=
            hVersion.2 ((η ω).map (h +ᵥ ·)) hω.2
          have hmain : DirectionRatios.density U a.direction a.nearestPoint
                ((η ω).map (h +ᵥ ·)) =
              DirectionRatios.density U a.direction
                (a.nearestPoint + (h - a.direction.projection h)) (η ω) := by
            have hmem : (a.nearestPoint + h) -
                (a.nearestPoint + (h - a.direction.projection h)) ∈
                (a.direction).toSubmodule := by
              have hdiff : (a.nearestPoint + h) -
                  (a.nearestPoint + (h - a.direction.projection h)) =
                  a.direction.projection h := by abel
              rw [hdiff]
              exact Submodule.starProjection_apply_mem (a.direction).toSubmodule h
            rw [DirectionRatios.shift U a.direction (η ω) a.nearestPoint h]
            exact DirectionRatios.fiber U a.direction (η ω) hmem
          calc
            Y₁ ω a = DirectionRatios.density U a.direction a.nearestPoint
                (((η ω).map (h +ᵥ ·)).boundedlyFiniteVersion : Measure F) := rfl
            _ = DirectionRatios.density U a.direction a.nearestPoint ((η ω).map (h +ᵥ ·)) := by
                  rw [hver_map]
            _ = DirectionRatios.density U a.direction
                  (a.nearestPoint + (h - a.direction.projection h)) (η ω) := hmain
            _ = DirectionRatios.density U a.direction
                  (a.nearestPoint + (h - a.direction.projection h))
                  ((η ω).boundedlyFiniteVersion : Measure F) := by
                  rw [hver_η]
            _ = DirectionRatios.density U (h +ᵥ a).direction (h +ᵥ a).nearestPoint
                  ((η ω).boundedlyFiniteVersion : Measure F) := by
                  rw [((vadd_flat_spec (E := D) (k := k)).1 h a).1,
                      ((vadd_flat_spec (E := D) (k := k)).1 h a).2]
            _ = Z ω a := rfl
        have hZY1 : IdentDistrib Z Y₁ P P :=
          (IdentDistrib.of_ae_eq hY₁_meas.aemeasurable heq).symm
        exact hZY1.trans hcomp
      have hpar := ae_forall_ae_eq_of_isStationaryProcessAlong (u := u) hu hX hstat
      have hpar_xy : ∀ᵐ t ∂lam0, ∀ᵐ ω ∂P,
          DirectionRatios.density U t 0 ((η ω).boundedlyFiniteVersion : Measure F) =
          DirectionRatios.density U t x ((η ω).boundedlyFiniteVersion : Measure F) := by
        filter_upwards [hpar] with t ht
        have hdir0 : (FlatShifts.origin t).direction = t := (FlatShifts.origin_spec t).1
        have hdirx : (x +ᵥ FlatShifts.origin t).direction = t := by
          rw [((vadd_flat_spec (E := D) (k := k)).1 x (FlatShifts.origin t)).1, hdir0]
        have hxy : X (FlatShifts.origin t) =ᵐ[P] X (x +ᵥ FlatShifts.origin t) :=
          ht _ _ hdir0 hdirx
        filter_upwards [hxy] with ω hω
        have hleft : X (FlatShifts.origin t) ω =
            DirectionRatios.density U t 0 ((η ω).boundedlyFiniteVersion : Measure F) := by
          simp only [X, DensityFlats.densityPath, (FlatShifts.origin_spec t).1,
            (FlatShifts.origin_spec t).2]
        have hright : X (x +ᵥ FlatShifts.origin t) ω =
            DirectionRatios.density U t x ((η ω).boundedlyFiniteVersion : Measure F) := by
          simp only [X, DensityFlats.densityPath,
            ((vadd_flat_spec (E := D) (k := k)).1 x (FlatShifts.origin t)).1,
            ((vadd_flat_spec (E := D) (k := k)).1 x (FlatShifts.origin t)).2,
            (FlatShifts.origin_spec t).1, (FlatShifts.origin_spec t).2, zero_add]
          have hmem : (x - t.projection x) - x ∈ t.toSubmodule := by
            have hdiff : (x - t.projection x) - x = - t.projection x := by abel
            rw [hdiff]
            exact t.toSubmodule.neg_mem (Submodule.starProjection_apply_mem t.toSubmodule x)
          exact DirectionRatios.fiber U t ((η ω).boundedlyFiniteVersion : Measure F) hmem
        rw [← hleft, ← hright, hω]
      have hlam_fin : IsFiniteMeasure lam0 := DensityFlats.isFiniteMeasure_uniformMeasure
      have hlam_sf : SFinite lam0 := inferInstance
      have hP_sf : SFinite P := inferInstance
      have hmeas_eq : MeasurableSet {q : G × Ω |
          DirectionRatios.density U q.1 0 ((η q.2).boundedlyFiniteVersion : Measure F) =
          DirectionRatios.density U q.1 x ((η q.2).boundedlyFiniteVersion : Measure F)} := by
        have hf0 : Measurable fun q : G × Ω =>
            DirectionRatios.density U q.1 0 ((η q.2).boundedlyFiniteVersion : Measure F) := by
          have hd := DirectionRatios.measurable_density (d := d) (k := k) U
          have hpair : Measurable fun q : G × Ω =>
              ((q.1, (0 : D)), (η q.2).boundedlyFiniteVersion) :=
            (measurable_fst.prodMk measurable_const).prodMk (hη'_meas.comp measurable_snd)
          have hres := hd.comp hpair
          exact hres
        have hfx : Measurable fun q : G × Ω =>
            DirectionRatios.density U q.1 x ((η q.2).boundedlyFiniteVersion : Measure F) := by
          have hd := DirectionRatios.measurable_density (d := d) (k := k) U
          have hpair : Measurable fun q : G × Ω =>
              ((q.1, x), (η q.2).boundedlyFiniteVersion) :=
            (measurable_fst.prodMk measurable_const).prodMk (hη'_meas.comp measurable_snd)
          have hres := hd.comp hpair
          exact hres
        exact measurableSet_eq_fun hf0 hfx
      have hcomm : ∀ᵐ ω ∂P, ∀ᵐ t ∂lam0,
          DirectionRatios.density U t 0 ((η ω).boundedlyFiniteVersion : Measure F) =
          DirectionRatios.density U t x ((η ω).boundedlyFiniteVersion : Measure F) :=
        (Measure.ae_ae_comm (μ := lam0) (ν := P) hmeas_eq).mp hpar_xy
      have hgoodU : ∀ᵐ ω ∂P, (η ω).IsBoundedlyFinite ∧
          (η ω).map Flat.direction ≪ lam0 := by
        filter_upwards [hη_bf, hac] with ω hω1 hω2
        exact ⟨hω1, hω2⟩
      filter_upwards [hcomm, hgoodU] with ω hω hωgood
      have hver : ((η ω).boundedlyFiniteVersion : Measure F) = η ω :=
        hVersion.2 (η ω) hωgood.1
      have hac' : ((η ω).boundedlyFiniteVersion : Measure F).map Flat.direction ≪ lam0 := by
        rw [hver]
        exact hωgood.2
      have hint0 := DensityFlats.lintegral_density (d := d) (k := k) U hUopen hUbdd 0
        (m := ((η ω).boundedlyFiniteVersion : Measure F)) (η ω).boundedlyFiniteVersion.2 hac'
      have hintx := DensityFlats.lintegral_density (d := d) (k := k) U hUopen hUbdd x
        (m := ((η ω).boundedlyFiniteVersion : Measure F)) (η ω).boundedlyFiniteVersion.2 hac'
      have hcongr :
          ∫⁻ t, DirectionRatios.density U t 0 ((η ω).boundedlyFiniteVersion : Measure F) ∂lam0 =
          ∫⁻ t, DirectionRatios.density U t x ((η ω).boundedlyFiniteVersion : Measure F) ∂lam0 :=
        lintegral_congr_ae hω
      rw [hint0, hintx] at hcongr
      rw [hver] at hcongr
      have hpre0 : ((fun b : F => (0 : D) +ᵥ b) ⁻¹' U) = U := by
        ext b
        simp
      rw [hpre0] at hcongr
      have hmap : ((η ω).map (x +ᵥ ·)) U = (η ω) ((x +ᵥ ·) ⁻¹' U) := by
        rw [Measure.map_apply (measurable_vadd_flat x) hUopen.measurableSet]
      rw [hmap, ← hcongr]
  exact (forall_ae_map_vadd_eq_iff_ae_forall hη.toIsRandomMeasure).mp hfor

end DensityFlatsTarget

end Kallenberg.Internal.ParticleSystems
