/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Kallenberg.Internal.PalmMeasures.StationaryPointMasses

/-! # Auxiliary results: Hitting probabilities of small sets

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### The trivial action on `Unit` and stationarity -/

private local instance addActionUnit (E : Type*) [AddMonoid E] : AddAction E Unit where
  vadd := fun _ _ => ()
  zero_vadd := fun _ => rfl
  add_vadd := fun _ _ _ => rfl

private local instance measurableVAdd₂Unit (E : Type*) [MeasurableSpace E] : MeasurableVAdd₂ E Unit where
  measurable_vadd := measurable_const

private lemma isVAddStationaryPair_unit {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hst : IsTranslationStationary ξ P) :
    IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ (fun _ : Ω => ()) P := by
  intro r
  let E := EuclideanSpace ℝ (Fin d)
  have hu : Measurable (fun μ : Measure E => (μ, ())) :=
    (measurable_id : Measurable (fun μ : Measure E => μ)).prodMk measurable_const
  have h := (hst r).comp (u := fun μ : Measure E => (μ, ())) hu
  simpa [Measure.vaddPair, vadd_eq_add, Function.comp_def] using h

/-! ### The intensity `E ξ` and the mass of the Palm measure -/

section Intensity

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P] {d : ℕ}
  [MeasurableSpace T] [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- Used for Theorem 31.5 of [kallenberg2021]: for a stationary pair, `E ξ(B) = λ^d(B) · M`, where
`M` is the mass of the Palm measure. -/
theorem bind_apply_eq_mul_palmMass (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    P.bind ξ B = volume B * palmMeasure ξ η P Set.univ := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc : MeasurableSet c := Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1
  have hvol : (volume : Measure E) c = 1 := volume_euclideanCube_one d
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  let h : (Measure E × T) × E → ℝ≥0∞ := fun p => (B.indicator (1 : E → ℝ≥0∞)) p.2
  have hh : Measurable h := (measurable_const.indicator hB).comp measurable_snd
  have hmain := lintegral_palmMeasureOn_eq_mul (lam := (volume : Measure E)) hborn hξ hη hst hc hh
  have hL : (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂(volume : Measure E)
        ∂(palmMeasureOn c ξ η P)) = volume B * palmMeasure ξ η P Set.univ := by
    have : (fun z : Measure E × T => ∫⁻ x, h (Measure.vaddPair x z, x) ∂(volume : Measure E)) =
        fun _ => volume B := by
      funext z
      simp only [h]
      exact lintegral_indicator_one hB
    rw [this, lintegral_const]
    rfl
  have hR : (∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P) = P.bind ξ B := by
    rw [Measure.bind_apply hB hξ.measurable.aemeasurable]
    apply lintegral_congr
    intro ω
    simp only [h]
    exact lintegral_indicator_one hB
  calc
    P.bind ξ B = (∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P) := hR.symm
    _ = (volume : Measure E) c * (∫⁻ ω, ∫⁻ x, h ((ξ ω, η ω), x) ∂(ξ ω) ∂P) := by
        rw [hvol, one_mul]
    _ = (∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂(volume : Measure E)
          ∂(palmMeasureOn c ξ η P)) := hmain.symm
    _ = volume B * palmMeasure ξ η P Set.univ := hL

/-- Used for Theorem 31.5 of [kallenberg2021]: if the intensity of a measurable set of positive
volume is finite, then the Palm measure has finite mass. -/
theorem palmMeasure_apply_univ_ne_top (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B₀ : Set (EuclideanSpace ℝ (Fin d))} (hB₀ : MeasurableSet B₀) (hB₀pos : volume B₀ ≠ 0)
    (hfin : P.bind ξ B₀ ≠ ∞) :
    palmMeasure ξ η P Set.univ ≠ ∞ := by
  intro htop
  apply hfin
  rw [bind_apply_eq_mul_palmMass hξ hη hst hB₀, htop]
  exact ENNReal.mul_eq_top.mpr (Or.inl ⟨hB₀pos, rfl⟩)

/-- Used for Theorem 31.5 of [kallenberg2021]: the intensity of a stationary pair on `ℝ^d` is a
multiple of Lebesgue measure, the factor being the mass of the Palm measure. -/
theorem bind_eq_smul_volume_of_isVAddStationaryPair (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P) :
    P.bind ξ = palmMeasure ξ η P Set.univ • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine Measure.ext fun B hB => ?_
  rw [bind_apply_eq_mul_palmMass hξ hη hst hB, Measure.smul_apply, smul_eq_mul, mul_comm]

end Intensity

/-! ### Nondegeneracy of the intensity -/

private lemma image_cube_eq_preimage_add_cube {d : ℕ} (k : Fin d → ℤ) :
    (fun y : EuclideanSpace ℝ (Fin d) =>
        Kallenberg.Internal.Measure.gridPoint (d := d) 1 k + y) ''
        Kallenberg.euclideanCube (d := d) 1 =
      Kallenberg.Internal.Measure.gridIndex (d := d) 1 ⁻¹' {k} :=
  Kallenberg.Internal.Measure.image_add_cube_eq_preimage_gridIndex (d := d) zero_lt_one k

private lemma eq_zero_of_forall_gridIndex_eq_zero {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ∀ k : Fin d → ℤ,
      μ (Kallenberg.Internal.Measure.gridIndex (d := d) 1 ⁻¹' {k}) = 0) :
    μ = 0 := by
  refine Measure.ext fun A hA => ?_
  let g : EuclideanSpace ℝ (Fin d) → (Fin d → ℤ) :=
    Kallenberg.Internal.Measure.gridIndex (d := d) 1
  have hg : Measurable g := Kallenberg.Internal.Measure.measurable_gridIndex (d := d) zero_lt_one
  have hmeas : ∀ k : Fin d → ℤ, MeasurableSet (A ∩ g ⁻¹' {k}) :=
    fun k => hA.inter (hg (measurableSet_singleton k))
  have hdisj : Pairwise fun k l : Fin d → ℤ => Disjoint (A ∩ g ⁻¹' {k}) (A ∩ g ⁻¹' {l}) := by
    intro k l hkl
    refine Set.disjoint_left.mpr fun x hx hxl => ?_
    exact hkl (hx.2.symm.trans hxl.2)
  have hunion : (⋃ k : Fin d → ℤ, A ∩ g ⁻¹' {k}) = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hkx⟩ := Set.mem_iUnion.mp hx
      exact hkx.1
    · intro hx
      exact Set.mem_iUnion.mpr ⟨g x, ⟨hx, rfl⟩⟩
  rw [← hunion, measure_iUnion hdisj hmeas]
  have hterm : ∀ k : Fin d → ℤ, μ (A ∩ g ⁻¹' {k}) = 0 := fun k =>
    le_antisymm ((measure_mono Set.inter_subset_right).trans_eq (h k)) zero_le
  simp [hterm]

/-- Step for Theorem 31.5 (i) of [kallenberg2021]: a translation-stationary random measure that is
not almost surely zero has positive intensity on the unit cube. -/
theorem bind_euclideanCube_ne_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsRandomMeasure ξ P) (hst : IsTranslationStationary ξ P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    P.bind ξ (Kallenberg.euclideanCube (d := d) 1) ≠ 0 := by
  intro hc
  let E := EuclideanSpace ℝ (Fin d)
  let cube : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc_m : MeasurableSet cube := by
    simpa only [cube, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hcube_ae : ∀ᵐ ω ∂P, ξ ω cube = 0 := by
    have hmeas : AEMeasurable (fun ω => ξ ω cube) P :=
      ((Measure.measurable_coe hc_m).comp hξ.measurable).aemeasurable
    have hbind : P.bind ξ cube = ∫⁻ ω, ξ ω cube ∂P :=
      Measure.bind_apply hc_m hξ.measurable.aemeasurable
    exact (lintegral_eq_zero_iff' hmeas).mp (by rw [← hbind]; exact hc)
  have hcell : ∀ k : Fin d → ℤ, ∀ᵐ ω ∂P,
      ξ ω (Kallenberg.Internal.Measure.gridIndex (d := d) 1 ⁻¹' {k}) = 0 := by
    intro k
    let p : E := Kallenberg.Internal.Measure.gridPoint (d := d) 1 k
    have hstep := ((hst (-p)).symm.ae_snd (p := fun μ : Measure E => μ cube = 0)
      ((Measure.measurable_coe hc_m) (measurableSet_singleton 0)) hcube_ae)
    filter_upwards [hstep] with ω hω
    rw [Measure.map_apply (measurable_const_add (-p)) hc_m] at hω
    have hpre : ((-p) + ·) ⁻¹' cube =
        Kallenberg.Internal.Measure.gridIndex (d := d) 1 ⁻¹' {k} := by
      rw [← image_cube_eq_preimage_add_cube (d := d) k]
      ext x
      constructor
      · intro hx
        refine ⟨(-p) + x, hx, ?_⟩
        change p + (-p + x) = x
        rw [← add_assoc, add_neg_cancel, zero_add]
      · rintro ⟨y, hy, rfl⟩
        simpa [p, neg_add_cancel_left] using hy
    rwa [hpre] at hω
  have hall : ∀ᵐ ω ∂P, ∀ k : Fin d → ℤ,
      ξ ω (Kallenberg.Internal.Measure.gridIndex (d := d) 1 ⁻¹' {k}) = 0 :=
    ae_all_iff.mpr hcell
  apply h0
  filter_upwards [hall] with ω hω
  exact eq_zero_of_forall_gridIndex_eq_zero hω

/-! ### The atoms of a point measure -/

private lemma measurable_measure_singleton {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsBoundedlyFinite) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) => μ {x} := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable fun x : E => evalKernelVersion (S := E) μ {x} :=
    measurable_evalKernelVersion_singleton.comp
      ((measurable_const : Measurable fun _ : E => μ).prodMk measurable_id)
  convert hm using 1
  funext x
  rw [evalKernelVersion_apply_of_isBoundedlyFinite hμ]

/-- A point measure gives mass `0` to the points of a bounded set that are not atoms. -/
private lemma ae_measure_singleton_ne_zero_of_isPointMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsPointMeasure) (hbf : μ.IsBoundedlyFinite)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∀ᵐ x ∂μ, x ∈ B → μ {x} ≠ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hsm : Measurable fun x : E => μ {x} := measurable_measure_singleton hbf
  let A : Set E := B ∩ {x | μ {x} = 0}
  have hAm : MeasurableSet A := hB.inter (hsm (measurableSet_singleton 0))
  have hA0 : μ A = 0 := by
    let ν : Measure E := μ.restrict A
    have hνsing : ∀ s : E, ν {s} = 0 := by
      intro s
      rw [Measure.restrict_apply (measurableSet_singleton s)]
      by_cases hs : s ∈ A
      · have hsub : ({s} : Set E) ⊆ A := by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          exact hs
        rw [Set.inter_eq_left.mpr hsub]
        exact hs.2
      · have hinter : ({s} : Set E) ∩ A = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy hyA
          subst hy
          exact hs hyA
        rw [hinter, measure_empty]
    have hBfin : μ B ≠ ∞ := (hbf.measure_lt_top_of_isBounded hBb).ne
    have hAfin : μ A ≠ ∞ := (measure_mono (Set.inter_subset_left : A ⊆ B)).trans_lt
      (lt_top_iff_ne_top.mpr hBfin) |>.ne
    have hνfin : ν A ≠ ∞ := by
      rw [Measure.restrict_apply hAm, Set.inter_self]
      exact hAfin
    have hνnat : ∀ C : Set E, MeasurableSet C → C ⊆ A → ∃ n : ℕ, ν C = n := by
      intro C hC hCA
      have hCB : C ⊆ B := hCA.trans (Set.inter_subset_left : A ⊆ B)
      have hCb : Bornology.IsBounded C := hBb.subset hCB
      obtain ⟨n, hn⟩ := hμ C hC hCb
      refine ⟨n, ?_⟩
      rw [Measure.restrict_apply hC, Set.inter_eq_left.mpr hCA]
      exact hn
    have hνA := Kallenberg.Internal.Measure.measure_eq_zero_of_natValued ν hνsing hAm hνfin hνnat
    rwa [Measure.restrict_apply hAm, Set.inter_self] at hνA
  rw [ae_iff]
  have hset : {x : E | ¬ (x ∈ B → μ {x} ≠ 0)} = A := by
    ext x
    simp [A, not_imp]
  rw [hset]
  exact hA0

private lemma inter_apply_singleton_eq_one_of_isSimplePointMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsSimplePointMeasure)
    (hbf : μ.IsBoundedlyFinite) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    μ (B ∩ {x | μ {x} = 1}) = μ B := by
  refine measure_congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_measure_singleton_ne_zero_of_isPointMeasure hμ.1 hbf hB hBb] with x hx
  exact ⟨fun h => h.1, fun h => ⟨h, (hμ.2 x).resolve_left (hx h)⟩⟩

/-! ### The Palm measure of a simple point process gives mass one to `{0}` -/

private lemma ae_isSimplePointMeasure_palmMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    ∀ᵐ z ∂(palmMeasure ξ (fun _ : Ω => ()) P), z.1.IsSimplePointMeasure := by
  let E := EuclideanSpace ℝ (Fin d)
  let cube : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc_m : MeasurableSet cube := by
    simpa only [cube, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hbf_meas : MeasurableSet {μ : Measure E | μ.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := E)
  have hsimple_meas : MeasurableSet {z : Measure E × Unit |
      ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure} := by
    have hm : Measurable fun z : Measure E × Unit =>
        (z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) :=
      Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst
    exact (Kallenberg.measurableSet_diffuse_point_simplePoint (S := E)).2.2.preimage hm
  let s : Set (Measure E × Unit) :=
    {z | z.1.IsBoundedlyFinite} ∩
      {z | ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure}
  have hs : MeasurableSet s := hbf_meas.preimage measurable_fst |>.inter hsimple_meas
  have hinv : ∀ (r : E) {z : Measure E × Unit}, z ∈ s → Measure.vaddPair r z ∈ s := by
    intro r z hz
    change z.1.IsBoundedlyFinite ∧
      ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure at hz
    rcases hz with ⟨hzbf, hzsim⟩
    have hcoe : (z.1.boundedlyFiniteVersion : Measure E) = z.1 :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hzbf
    rw [hcoe] at hzsim
    have hmem_bf : (Measure.vaddPair r z).1.IsBoundedlyFinite := by
      simpa [Measure.vaddPair, vadd_eq_add] using isBoundedlyFinite_map_add_left hzbf r
    refine ⟨hmem_bf, ?_⟩
    change (((Measure.vaddPair r z).1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure
    have hcoe' : (((Measure.vaddPair r z).1).boundedlyFiniteVersion : Measure E) =
        (Measure.vaddPair r z).1 :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hmem_bf
    rw [hcoe']
    simpa [Measure.vaddPair, vadd_eq_add] using isSimplePointMeasure_map_add_left hzsim r
  have hp : ∀ᵐ ω ∂P, (ξ ω, ()) ∈ s := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hsimple] with ω hbf hsimp
    change (ξ ω).IsBoundedlyFinite ∧
      (((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure
    refine ⟨hbf, ?_⟩
    have hcoe : ((ξ ω).boundedlyFiniteVersion : Measure E) = ξ ω :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
    rw [hcoe]
    exact hsimp
  have h := ae_of_forall_ae_palmMeasureOn (T := Unit) hξ.toIsRandomMeasure
    (measurable_const : Measurable fun _ : Ω => (())) (B := cube) hc_m hs hinv hp
  filter_upwards [h] with z hz
  change z.1.IsBoundedlyFinite ∧
    ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure at hz
  rcases hz with ⟨hzbf, hzsim⟩
  have hcoe : (z.1.boundedlyFiniteVersion : Measure E) = z.1 :=
    Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hzbf
  rw [hcoe] at hzsim
  exact hzsim

private lemma vaddPair_fst_apply_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (z : Measure (EuclideanSpace ℝ (Fin d)) × Unit) :
    (Measure.vaddPair x z).1 {x} = z.1 {0} := by
  change (z.1.map (fun y => x + y)) {x} = z.1 {0}
  rw [Measure.map_apply (measurable_const_add x) (measurableSet_singleton x)]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    exact add_left_cancel (a := x) (by simpa using h)
  · intro h
    rw [h, add_zero]

private lemma ae_apply_singleton_zero_palmMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsTranslationStationary ξ P)
    (hMtop : palmMeasure ξ (fun _ : Ω => ()) P Set.univ ≠ ∞) :
    ∀ᵐ z ∂(palmMeasure ξ (fun _ : Ω => ()) P), z.1 {0} = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  let cube : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc_m : MeasurableSet cube := by
    simpa only [cube, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hvol : (volume : Measure E) cube = 1 := volume_euclideanCube_one d
  have hc_b : Bornology.IsBounded cube := isBounded_euclideanCube_one d
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  have hη : Measurable (fun _ : Ω => ()) := measurable_const
  have hstpair : IsVAddStationaryPair E ξ (fun _ : Ω => ()) P :=
    isVAddStationaryPair_unit hst
  let Sx : Set ((Measure E × Unit) × E) := {q | evalKernelVersion (S := E) q.1.1 {q.2} = 1}
  have hSx : MeasurableSet Sx := by
    have hq11 : Measurable fun q : (Measure E × Unit) × E => q.1.1 :=
      (measurable_fst : Measurable fun p : Measure E × Unit => p.1).comp measurable_fst
    have hpair : Measurable fun q : (Measure E × Unit) × E => (q.1.1, q.2) :=
      hq11.prodMk measurable_snd
    have hm : Measurable fun q : (Measure E × Unit) × E =>
        evalKernelVersion (S := E) q.1.1 {q.2} :=
      measurable_evalKernelVersion_singleton.comp hpair
    exact hm (measurableSet_singleton 1)
  let Tx : Set ((Measure E × Unit) × E) := {q | q.2 ∈ cube}
  have hTx : MeasurableSet Tx := by
    exact hc_m.preimage measurable_snd
  let hfun : (Measure E × Unit) × E → ℝ≥0∞ :=
    (Sx ∩ Tx).indicator (1 : ((Measure E × Unit) × E) → ℝ≥0∞)
  have hhfun : Measurable hfun := measurable_const.indicator (hSx.inter hTx)
  have hmain := lintegral_palmMeasure_vaddPair (T := Unit) hξ.toIsRandomMeasure hη hstpair hhfun
  have hMbf : ∀ᵐ z ∂(palmMeasure ξ (fun _ : Ω => ()) P), z.1.IsBoundedlyFinite := by
    have h := ae_isBoundedlyFinite_palmMeasureOn (T := Unit) hξ.toIsRandomMeasure hη hborn hc_m
    simpa [palmMeasure, cube] using h
  have hhelp (z : Measure E × Unit) (hzbf : z.1.IsBoundedlyFinite) (x : E) :
      hfun (Measure.vaddPair x z, x) =
        (if z.1 {0} = 1 then (1 : ℝ≥0∞) else 0) * cube.indicator (1 : E → ℝ≥0∞) x := by
    have hμ' : (Measure.vaddPair x z).1.IsBoundedlyFinite := by
      simpa [Measure.vaddPair, vadd_eq_add] using isBoundedlyFinite_map_add_left hzbf x
    have heval : evalKernelVersion (S := E) (Measure.vaddPair x z).1 =
        (Measure.vaddPair x z).1 := evalKernelVersion_apply_of_isBoundedlyFinite hμ'
    have hsing : (Measure.vaddPair x z).1 {x} = z.1 {0} := vaddPair_fst_apply_singleton x z
    by_cases h0 : z.1 {0} = 1 <;> by_cases hx : x ∈ cube <;>
      simp [hfun, Sx, Tx, heval, hsing, h0, hx, Set.indicator]
  have hL : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
        ∂(palmMeasure ξ (fun _ : Ω => ()) P)) =
      palmMeasure ξ (fun _ : Ω => ()) P {z | z.1 {0} = 1} := by
    have hstep1 : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
          ∂(palmMeasure ξ (fun _ : Ω => ()) P)) =
        ∫⁻ z, (if z.1 {0} = 1 then (1 : ℝ≥0∞) else 0)
          ∂(palmMeasure ξ (fun _ : Ω => ()) P) := by
      apply lintegral_congr_ae
      filter_upwards [hMbf] with z hzbf
      have hfun_eq : (fun x : E => hfun (Measure.vaddPair x z, x)) =
          fun x : E => (if z.1 {0} = 1 then (1 : ℝ≥0∞) else 0) *
            cube.indicator (1 : E → ℝ≥0∞) x := by
        funext x
        exact hhelp z hzbf x
      rw [hfun_eq]
      by_cases h0 : z.1 {0} = 1
      · simp only [h0, ite_true, one_mul]
        simpa [hvol] using lintegral_indicator_one (μ := (volume : Measure E)) hc_m
      · simp only [h0, ite_false, zero_mul]
        simp
    have hS0m : MeasurableSet {z : Measure E × Unit | z.1 {0} = 1} :=
      ((Measure.measurable_coe (measurableSet_singleton (0 : E))).comp measurable_fst)
        (measurableSet_singleton 1)
    rw [hstep1, ← lintegral_indicator_one hS0m]
    refine lintegral_congr fun z => ?_
    by_cases h0 : z.1 {0} = 1 <;> simp [Set.indicator, h0]
  have hR : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, ()), x) ∂(ξ ω) ∂P) = P.bind ξ cube := by
    rw [Measure.bind_apply hc_m hξ.measurable.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite, hsimple] with ω hbf hsimp
    have heval : evalKernelVersion (S := E) (ξ ω) = ξ ω :=
      evalKernelVersion_apply_of_isBoundedlyFinite hbf
    have hfun_eq : (fun x : E => hfun ((ξ ω, ()), x)) =
        (cube ∩ {x | ξ ω {x} = 1}).indicator (1 : E → ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ cube <;> by_cases h1 : ξ ω {x} = 1 <;>
        simp [hfun, Sx, Tx, heval, hx, h1, Set.indicator]
    rw [hfun_eq]
    have hmeas : MeasurableSet (cube ∩ {x : E | ξ ω {x} = 1}) :=
      hc_m.inter ((measurable_measure_singleton hbf) (measurableSet_singleton 1))
    rw [lintegral_indicator_one hmeas]
    exact inter_apply_singleton_eq_one_of_isSimplePointMeasure hsimp hbf hc_m hc_b
  have hMS' : palmMeasure ξ (fun _ : Ω => ()) P {z | z.1 {0} = 1} =
      palmMeasure ξ (fun _ : Ω => ()) P Set.univ := by
    have hcube : palmMeasure ξ (fun _ : Ω => ()) P Set.univ = P.bind ξ cube :=
      palmMeasure_apply_univ_eq_bind_cube hξ.toIsRandomMeasure hη
    rw [← hL, hmain, hR, ← hcube]
  have hS0m : MeasurableSet {z : Measure E × Unit | z.1 {0} = 1} :=
    ((Measure.measurable_coe (measurableSet_singleton (0 : E))).comp measurable_fst)
      (measurableSet_singleton 1)
  have hMSfin : palmMeasure ξ (fun _ : Ω => ()) P {z | z.1 {0} = 1} ≠ ∞ := by
    rw [hMS']; exact hMtop
  have hcompl : (palmMeasure ξ (fun _ : Ω => ()) P) {z : Measure E × Unit | z.1 {0} = 1}ᶜ = 0 := by
    rw [measure_compl hS0m hMSfin, hMS', tsub_self]
  have hset : {a : Measure E × Unit | ¬ a.1 {0} = 1} =
      {z : Measure E × Unit | z.1 {0} = 1}ᶜ := by
    ext z
    simp
  rw [ae_iff, hset, hcompl]

/-! ### The hitting lower bound -/

private lemma vaddPair_fst_apply_ball {d : ℕ} {T : Type*}
    [AddAction (EuclideanSpace ℝ (Fin d)) T] (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (z : Measure (EuclideanSpace ℝ (Fin d)) × T) :
    (Measure.vaddPair x z).1 (Metric.ball x ε) = z.1 (Metric.ball 0 ε) := by
  change (z.1.map (fun y => x +ᵥ y)) (Metric.ball x ε) = z.1 (Metric.ball 0 ε)
  rw [show (fun y : EuclideanSpace ℝ (Fin d) => x +ᵥ y) = fun y => x + y from by
    funext y; exact vadd_eq_add x y]
  rw [Measure.map_apply (measurable_const_add x) measurableSet_ball]
  congr 1
  ext y
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]

/-- Step for Theorem 31.5 (i) of [kallenberg2021]: the Palm identity for the event that `ξ` has
exactly one point in a ball: `E ∫_B 1{ξ(ball x ε) = 1} ξ(dx) = M{z : z.1(ball 0 ε) = 1} · volume B`,
for any stationary pair `(ξ, η)`. -/
theorem lintegral_ball_eq_one_eq_mul_volume {Ω T : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} [MeasurableSpace T]
    [AddAction (EuclideanSpace ℝ (Fin d)) T] [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
    (hξ : IsPointProcess ξ P) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (ε : ℝ) :
    (∫⁻ ω, ∫⁻ x in B, (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) ∂(ξ ω) ∂P) =
      palmMeasure ξ η P {z | z.1 (Metric.ball 0 ε) = 1} * volume B := by
  let E := EuclideanSpace ℝ (Fin d)
  let cube : Set E := Kallenberg.euclideanCube (d := d) 1
  have hc_m : MeasurableSet cube := by
    simpa only [cube, Kallenberg.euclideanCube] using
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
  have hborn : ∀ a : E, ∀ {B : Set E}, Bornology.IsBounded B → Bornology.IsBounded ((a + ·) '' B) :=
    fun a _ hB => isBounded_image_add_left a hB
  let Sx : Set ((Measure E × T) × E) :=
    {q | evalKernelVersion (S := E) q.1.1 (Metric.ball q.2 ε) = 1}
  have hSx : MeasurableSet Sx := by
    have hq11 : Measurable fun q : (Measure E × T) × E => q.1.1 :=
      (measurable_fst : Measurable fun p : Measure E × T => p.1).comp measurable_fst
    have hpair : Measurable fun q : (Measure E × T) × E => (q.1.1, q.2) :=
      hq11.prodMk measurable_snd
    have hm : Measurable fun q : (Measure E × T) × E =>
        evalKernelVersion (S := E) q.1.1 (Metric.ball q.2 ε) :=
      measurable_evalKernelVersion_ball.comp (hpair.fst.prodMk (hpair.snd.prodMk measurable_const))
    exact hm (measurableSet_singleton 1)
  let Tx : Set ((Measure E × T) × E) := {q | q.2 ∈ B}
  have hTx : MeasurableSet Tx := hB.preimage measurable_snd
  let hfun : (Measure E × T) × E → ℝ≥0∞ :=
    (Sx ∩ Tx).indicator (1 : ((Measure E × T) × E) → ℝ≥0∞)
  have hhfun : Measurable hfun := measurable_const.indicator (hSx.inter hTx)
  have hmain := lintegral_palmMeasure_vaddPair (T := T) hξ.toIsRandomMeasure hη hst hhfun
  have hMbf : ∀ᵐ z ∂(palmMeasure ξ η P), z.1.IsBoundedlyFinite := by
    have h := ae_isBoundedlyFinite_palmMeasureOn (T := T) hξ.toIsRandomMeasure hη
      hborn (B := Kallenberg.euclideanCube (d := d) 1)
      (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
    simpa [palmMeasure] using h
  have hL : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
        ∂(palmMeasure ξ η P)) =
      palmMeasure ξ η P {z | z.1 (Metric.ball 0 ε) = 1} * volume B := by
    have hstep1 : (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
          ∂(palmMeasure ξ η P)) =
        ∫⁻ z, (if z.1 (Metric.ball 0 ε) = 1 then (1 : ℝ≥0∞) else 0) * volume B
          ∂(palmMeasure ξ η P) := by
      apply lintegral_congr_ae
      filter_upwards [hMbf] with z hzbf
      have hfun_eq : (fun x : E => hfun (Measure.vaddPair x z, x)) =
          fun x : E => (if z.1 (Metric.ball 0 ε) = 1 then (1 : ℝ≥0∞) else 0) *
            (B.indicator (1 : E → ℝ≥0∞) x) := by
        funext x
        have hμ' : (Measure.vaddPair x z).1.IsBoundedlyFinite := by
          simpa [Measure.vaddPair, vadd_eq_add] using isBoundedlyFinite_map_add_left hzbf x
        have heval : evalKernelVersion (S := E) (Measure.vaddPair x z).1 =
            (Measure.vaddPair x z).1 := evalKernelVersion_apply_of_isBoundedlyFinite hμ'
        have hball : (Measure.vaddPair x z).1 (Metric.ball x ε) =
            z.1 (Metric.ball 0 ε) := vaddPair_fst_apply_ball x ε z
        by_cases h0 : z.1 (Metric.ball 0 ε) = 1 <;> by_cases hx : x ∈ B <;>
          simp [hfun, Sx, Tx, heval, hball, h0, hx, Set.indicator]
      rw [hfun_eq]
      by_cases h0 : z.1 (Metric.ball 0 ε) = 1
      · simp only [h0, ite_true, one_mul]
        exact lintegral_indicator_one hB
      · simp only [h0, ite_false, zero_mul]
        simp
    rw [hstep1]
    have hc_meas : Measurable fun z : Measure E × T =>
        (if z.1 (Metric.ball 0 ε) = 1 then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite
        (((Measure.measurable_coe measurableSet_ball).comp measurable_fst) (measurableSet_singleton 1))
        measurable_const measurable_const
    rw [lintegral_mul_const (volume B) hc_meas]
    have hS_meas : MeasurableSet {z : Measure E × T | z.1 (Metric.ball 0 ε) = 1} :=
      ((Measure.measurable_coe measurableSet_ball).comp measurable_fst) (measurableSet_singleton 1)
    have hf_eq : (∫⁻ z, (if z.1 (Metric.ball 0 ε) = 1 then (1 : ℝ≥0∞) else 0)
          ∂(palmMeasure ξ η P)) =
        palmMeasure ξ η P {z | z.1 (Metric.ball 0 ε) = 1} := by
      rw [← lintegral_indicator_one hS_meas]
      refine lintegral_congr fun z => ?_
      by_cases h0 : z.1 (Metric.ball 0 ε) = 1 <;> simp [Set.indicator, h0]
    rw [hf_eq]
  have hR : (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) =
      ∫⁻ ω, ∫⁻ x in B, (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) ∂(ξ ω) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hbf
    have heval : evalKernelVersion (S := E) (ξ ω) = ξ ω :=
      evalKernelVersion_apply_of_isBoundedlyFinite hbf
    have hfun_eq : (fun x : E => hfun ((ξ ω, η ω), x)) =
        fun x : E => (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) *
          (B.indicator (1 : E → ℝ≥0∞) x) := by
      funext x
      by_cases h0 : ξ ω (Metric.ball x ε) = 1 <;> by_cases hx : x ∈ B <;>
        simp [hfun, Sx, Tx, heval, h0, hx, Set.indicator]
    rw [hfun_eq]
    have hprod : (fun x : E => (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) *
        (B.indicator (1 : E → ℝ≥0∞) x)) =
        B.indicator (fun x : E => if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) := by
      funext x
      by_cases hx : x ∈ B <;> simp [Set.indicator, hx]
    rw [hprod, lintegral_indicator hB]
  calc
    (∫⁻ ω, ∫⁻ x in B, (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) ∂(ξ ω) ∂P)
      = (∫⁻ ω, ∫⁻ x, hfun ((ξ ω, η ω), x) ∂(ξ ω) ∂P) := hR.symm
    _ = (∫⁻ z, ∫⁻ x, hfun (Measure.vaddPair x z, x) ∂(volume : Measure E)
          ∂(palmMeasure ξ η P)) := hmain.symm
    _ = palmMeasure ξ η P {z | z.1 (Metric.ball 0 ε) = 1} * volume B := hL

private lemma lintegral_ball_eq_one_le_indicator_measure_eq_one {d : ℕ} {ε : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ.IsPointMeasure) (hbf : μ.IsBoundedlyFinite)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B)
    (hsub : B ⊆ Metric.ball 0 (ε / 2)) :
    (∫⁻ x in B, (if μ (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) ∂μ) ≤
      if μ B = 1 then 1 else 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hBb : Bornology.IsBounded B := Metric.isBounded_ball.subset hsub
  have hae : ∀ᵐ x ∂μ, x ∈ B → μ {x} ≠ 0 :=
    ae_measure_singleton_ne_zero_of_isPointMeasure hμ hbf hB hBb
  have hmono : (fun x : E => B.indicator (fun x => if μ (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) x)
      ≤ᵐ[μ] fun x : E => if μ B = 1 then B.indicator (1 : E → ℝ≥0∞) x else 0 := by
    filter_upwards [hae] with x hx
    by_cases hmem : x ∈ B
    · by_cases hB1 : μ B = 1
      · simp only [Set.indicator_of_mem hmem, hB1, ite_true]
        by_cases hball : μ (Metric.ball x ε) = 1 <;> simp [hball]
      · have hball_ne : μ (Metric.ball x ε) ≠ 1 := by
          intro hball
          have hx0 : μ {x} ≠ 0 := hx hmem
          obtain ⟨n, hn⟩ := hμ {x} (measurableSet_singleton x) Bornology.isBounded_singleton
          have hn0 : n ≠ 0 := by
            intro hn0
            apply hx0
            rw [hn, hn0]
            simp
          have hx1 : (1 : ℝ≥0∞) ≤ μ {x} := by
            rw [hn]
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          have hBx : B ⊆ Metric.ball x ε := by
            intro y hy
            have hy0 : dist y 0 < ε / 2 := by
              have := hsub hy
              simpa [Metric.mem_ball] using this
            have hx0' : dist x 0 < ε / 2 := by
              have := hsub hmem
              simpa [Metric.mem_ball] using this
            rw [Metric.mem_ball]
            calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
              _ < ε / 2 + ε / 2 := by linarith [dist_comm 0 x]
              _ = ε := by ring
          have hle1 : μ {x} ≤ μ B := measure_mono (Set.singleton_subset_iff.mpr hmem)
          have hle2 : μ B ≤ μ (Metric.ball x ε) := measure_mono hBx
          rw [hball] at hle2
          have hB1' : μ B = 1 := le_antisymm hle2 (hle1.trans' hx1)
          exact absurd hB1' hB1
        simp [Set.indicator, hmem, hB1, hball_ne]
    · by_cases hB1 : μ B = 1 <;> simp [Set.indicator, hmem, hB1]
  have hle := lintegral_mono_ae hmono
  rw [lintegral_indicator hB] at hle
  refine hle.trans_eq ?_
  by_cases hB1 : μ B = 1
  · simp only [hB1, ite_true]
    rw [lintegral_indicator_one hB]
    exact hB1
  · simp only [hB1, ite_false]
    simp

private lemma tendsto_measure_ball_eq_one {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsTranslationStationary ξ P)
    (hMtop : palmMeasure ξ (fun _ : Ω => ()) P Set.univ ≠ ∞) :
    Tendsto (fun k : ℕ => palmMeasure ξ (fun _ : Ω => ()) P
        {z | z.1 (Metric.ball 0 (1 / (k + 1 : ℝ))) = 1})
      atTop (𝓝 (palmMeasure ξ (fun _ : Ω => ()) P Set.univ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let M : Measure (Measure E × Unit) := palmMeasure ξ (fun _ : Ω => ()) P
  let s : ℕ → Set E := fun k => Metric.ball (0 : E) (1 / (k + 1 : ℝ))
  let C : ℕ → Set (Measure E × Unit) := fun k => {z | z.1 (s k) = 1}
  have hbf_meas : MeasurableSet {μ : Measure E | μ.IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := E)
  have hsimple_meas : MeasurableSet {z : Measure E × Unit |
      ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure} := by
    have hm : Measurable fun z : Measure E × Unit =>
        (z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) :=
      Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst
    exact (Kallenberg.measurableSet_diffuse_point_simplePoint (S := E)).2.2.preimage hm
  have hS0_meas : MeasurableSet {z : Measure E × Unit | z.1 {0} = 1} :=
    ((Measure.measurable_coe (measurableSet_singleton (0 : E))).comp measurable_fst)
      (measurableSet_singleton 1)
  let E₀ : Set (Measure E × Unit) :=
    {z | z.1.IsBoundedlyFinite} ∩ ({z |
      ((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure} ∩
      {z | z.1 {0} = 1})
  have hE₀_meas : MeasurableSet E₀ :=
    (hbf_meas.preimage measurable_fst).inter
      (hsimple_meas.inter hS0_meas)
  have hE₀_ae : ∀ᵐ z ∂M, z ∈ E₀ := by
    have hMbf : ∀ᵐ z ∂M, z.1.IsBoundedlyFinite := by
      have h := ae_isBoundedlyFinite_palmMeasureOn (T := Unit) hξ.toIsRandomMeasure
        (measurable_const : Measurable fun _ : Ω => ())
        (fun a _ hB => isBounded_image_add_left a hB)
        (B := Kallenberg.euclideanCube (d := d) 1)
        (Kallenberg.Internal.Measure.measurableSet_euclideanCube (d := d) 1)
      simpa [M, palmMeasure] using h
    have hMsimp : ∀ᵐ z ∂M, z.1.IsSimplePointMeasure :=
      ae_isSimplePointMeasure_palmMeasure hξ hsimple
    have hM0 : ∀ᵐ z ∂M, z.1 {0} = 1 :=
      ae_apply_singleton_zero_palmMeasure hξ hsimple hst hMtop
    filter_upwards [hMbf, hMsimp, hM0] with z hzbf hzsim hz0
    change z.1.IsBoundedlyFinite ∧
      (((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure ∧
        z.1 {0} = 1)
    refine ⟨hzbf, ?_, hz0⟩
    have hcoe : (z.1.boundedlyFiniteVersion : Measure E) = z.1 :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hzbf
    rw [hcoe]
    exact hzsim
  have hE₀_compl : M E₀ᶜ = 0 := ae_iff.mp hE₀_ae
  have hE₀_props (z : Measure E × Unit) (hz : z ∈ E₀) :
      z.1.IsBoundedlyFinite ∧ z.1.IsSimplePointMeasure ∧ z.1 {0} = 1 := by
    change z.1.IsBoundedlyFinite ∧
      (((z.1.boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E).IsSimplePointMeasure ∧
        z.1 {0} = 1) at hz
    rcases hz with ⟨hzbf, hzss, hz0⟩
    have hcoe : (z.1.boundedlyFiniteVersion : Measure E) = z.1 :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hzbf
    rw [hcoe] at hzss
    exact ⟨hzbf, hzss, hz0⟩
  have hden : ∀ k : ℕ, (0 : ℝ) < (k + 1 : ℝ) := fun k => by positivity
  have hr_anti : Antitone fun k : ℕ => (1 : ℝ) / (k + 1 : ℝ) := by
    intro k l hkl
    apply one_div_le_one_div_of_le (hden k)
    exact_mod_cast Nat.add_le_add_right hkl 1
  have hs_anti : Antitone s := fun k l hkl => Metric.ball_subset_ball (hr_anti hkl)
  have hevent (z : Measure E × Unit) (hz : z ∈ E₀) :
      ∀ᶠ k in atTop, z.1 (s k) = 1 := by
    obtain ⟨hzbf, hzsimple, hz0⟩ := hE₀_props z hz
    have hpt : z.1.IsPointMeasure := hzsimple.1
    have hs_meas : ∀ k, NullMeasurableSet (s k) z.1 := fun k => measurableSet_ball.nullMeasurableSet
    have hfin : ∃ k, z.1 (s k) ≠ ∞ := by
      refine ⟨0, ?_⟩
      have hb : Bornology.IsBounded (s 0) := by
        simpa [s] using Metric.isBounded_ball (x := (0 : E)) (r := (1 : ℝ))
      exact (hzbf.measure_lt_top_of_isBounded hb).ne
    have hInter : (⋂ k : ℕ, s k) = {0} := by
      ext x
      simp only [Set.mem_iInter, s, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
      constructor
      · intro h
        by_contra hx
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (isOpen_Iio.mem_nhds hpos)
        obtain ⟨k, hk⟩ := ht.exists
        have hkx : ‖x‖ < 1 / (k + 1 : ℝ) := h k
        linarith
      · intro hx k
        rw [hx, norm_zero]
        exact one_div_pos.mpr (hden k)
    have hlim0 : Tendsto (fun k => z.1 (s k)) atTop (𝓝 (z.1 {0})) := by
      have hlim := tendsto_measure_iInter_atTop (μ := z.1) (s := s) hs_meas hs_anti hfin
      rw [hInter] at hlim
      exact hlim
    have hlim1 : Tendsto (fun k => z.1 (s k)) atTop (𝓝 1) := by
      simpa [hz0] using hlim0
    have hge : ∀ k, (1 : ℝ≥0∞) ≤ z.1 (s k) := by
      intro k
      rw [← hz0]
      refine measure_mono ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change (0 : E) ∈ Metric.ball 0 (1 / (k + 1 : ℝ))
      rw [Metric.mem_ball, dist_self]
      exact one_div_pos.mpr (hden k)
    have hev_lt2 : ∀ᶠ k in atTop, z.1 (s k) < 2 :=
      hlim1.eventually (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ≥0∞) < 2))
    filter_upwards [hev_lt2] with k hk
    obtain ⟨n, hn⟩ := hpt (s k) measurableSet_ball Metric.isBounded_ball
    have hn_ge : 1 ≤ n := by
      have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := hn ▸ hge k
      exact_mod_cast h1
    have hn_lt : n < 2 := by
      have h2 : (n : ℝ≥0∞) < (2 : ℝ≥0∞) := hn ▸ hk
      exact_mod_cast h2
    have hn1 : n = 1 := by omega
    rw [hn, hn1]
    norm_num
  have hmono : Monotone fun k => C k ∩ E₀ := by
    intro k l hkl z hz
    rcases hz with ⟨hzC, hzE₀⟩
    obtain ⟨-, -, hz0⟩ := hE₀_props z hzE₀
    refine ⟨?_, hzE₀⟩
    change z.1 (s l) = 1
    have hle : z.1 (s l) ≤ z.1 (s k) := measure_mono (hs_anti hkl)
    have hge : (1 : ℝ≥0∞) ≤ z.1 (s l) := by
      rw [← hz0]
      refine measure_mono ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      change (0 : E) ∈ Metric.ball 0 (1 / (l + 1 : ℝ))
      rw [Metric.mem_ball, dist_self]
      exact one_div_pos.mpr (hden l)
    have hk1 : z.1 (s k) = 1 := hzC
    rw [hk1] at hle
    exact le_antisymm hle hge
  have hUnion : (⋃ k : ℕ, C k ∩ E₀) = E₀ := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, -, hzE₀⟩ := Set.mem_iUnion.mp hz
      exact hzE₀
    · intro hzE₀
      obtain ⟨k, hk⟩ := (hevent z hzE₀).exists
      exact Set.mem_iUnion.mpr ⟨k, hk, hzE₀⟩
  have hseq_eq : ∀ k, M (C k ∩ E₀) = M (C k) := by
    intro k
    have hdisj : Disjoint (C k ∩ E₀) (C k ∩ E₀ᶜ) := by
      refine Set.disjoint_left.mpr fun z hz hz' => ?_
      exact hz'.2 hz.2
    have hCk_eq : C k = (C k ∩ E₀) ∪ (C k ∩ E₀ᶜ) := by
      ext z
      constructor
      · intro hz
        by_cases hzE : z ∈ E₀
        · exact Or.inl ⟨hz, hzE⟩
        · exact Or.inr ⟨hz, hzE⟩
      · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
    have hnull : M (C k ∩ E₀ᶜ) = 0 :=
      measure_mono_null Set.inter_subset_right hE₀_compl
    have hCk_meas : MeasurableSet (C k) := by
      have hm : Measurable fun z : Measure E × Unit => z.1 (s k) := by
        change Measurable fun z : Measure E × Unit =>
          z.1 (Metric.ball (0 : E) (1 / (k + 1 : ℝ)))
        exact (Measure.measurable_coe (measurableSet_ball (x := (0 : E))
          (ε := 1 / (k + 1 : ℝ)))).comp measurable_fst
      exact hm (measurableSet_singleton 1)
    have hmeasm : MeasurableSet (C k ∩ E₀ᶜ) := hCk_meas.inter hE₀_meas.compl
    have hM_Ck : M (C k) = M (C k ∩ E₀) := by
      conv_lhs => rw [hCk_eq]
      rw [measure_union hdisj hmeasm, hnull, add_zero]
    exact hM_Ck.symm
  have hM_E₀ : M E₀ = M Set.univ := by
    have h := measure_add_measure_compl₀ (μ := M) hE₀_meas.nullMeasurableSet
    rw [hE₀_compl, add_zero] at h
    exact h
  have hlim_union : Tendsto (fun k => M (C k ∩ E₀)) atTop (𝓝 (M E₀)) := by
    have h := tendsto_measure_iUnion_atTop (μ := M) (s := fun k => C k ∩ E₀) hmono
    have hcomp : (M ∘ fun k => C k ∩ E₀) = fun k => M (C k ∩ E₀) := rfl
    rw [hcomp, hUnion] at h
    exact h
  rw [hM_E₀] at hlim_union
  simpa only [M, C, s, hseq_eq] using hlim_union

private lemma tendsto_nhds_one_of_eventually_le_one_and_lower {ι : Type*} {l : Filter ι}
    {f : ι → ℝ≥0∞} (hupper : ∀ᶠ n in l, f n ≤ 1)
    {M : ℕ → ℝ≥0∞} (hM : Tendsto M atTop (𝓝 1))
    (hlower : ∀ k, ∀ᶠ n in l, M k ≤ f n) :
    Tendsto f l (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hM).1 a ha).exists
    filter_upwards [hlower k] with n hn
    exact hk.trans_le hn
  · intro b hb
    filter_upwards [hupper] with n hn
    exact hn.trans_lt hb

/-- [kallenberg2021], Theorem 31.5 (i): for a stationary simple point process `ξ ≠ 0` on `ℝ^d`, and
measurable sets `B n → {0}` of positive volume with `E ξ B_0 < ∞`, the probabilities `P{ξ B_n = 1}`
and `P{ξ B_n > 0}` are equivalent to each other and to `E ξ B_n`. Here `ξ` is not almost surely `0`.
-/
theorem tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hst : IsTranslationStationary ξ P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0)
    (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) :
    Tendsto (fun n ↦ P {ω | ξ ω (B n) = 1} / P {ω | 0 < ξ ω (B n)}) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ P {ω | 0 < ξ ω (B n)} / P.bind ξ (B n)) atTop (𝓝 1) := by
  let E := EuclideanSpace ℝ (Fin d)
  let M : Measure (Measure E × Unit) := palmMeasure ξ (fun _ : Ω => ()) P
  let c : ℝ≥0∞ := M Set.univ
  let p : ℕ → ℝ≥0∞ := fun n => P {ω | ξ ω (B n) = 1}
  let q : ℕ → ℝ≥0∞ := fun n => P {ω | 0 < ξ ω (B n)}
  let m : ℕ → ℝ≥0∞ := fun n => P.bind ξ (B n)
  have hη : Measurable (fun _ : Ω => ()) := measurable_const
  have hstpair : IsVAddStationaryPair E ξ (fun _ : Ω => ()) P :=
    isVAddStationaryPair_unit hst
  have hMtop : M Set.univ ≠ ∞ :=
    palmMeasure_apply_univ_ne_top hξ.toIsRandomMeasure hη hstpair (hB 0) (hBpos 0) hfin
  have hc_ne_top : c ≠ ∞ := hMtop
  have hc_ne_zero : c ≠ 0 := by
    have hb := bind_euclideanCube_ne_zero hξ.toIsRandomMeasure hst h0
    have hc_eq : c = P.bind ξ (Kallenberg.euclideanCube (d := d) 1) :=
      palmMeasure_apply_univ_eq_bind_cube hξ.toIsRandomMeasure hη
    rwa [hc_eq]
  have hm_eq (n : ℕ) : m n = volume (B n) * c :=
    bind_apply_eq_mul_palmMass hξ.toIsRandomMeasure hη hstpair (hB n)
  have hm_ne_zero (n : ℕ) : m n ≠ 0 := by
    rw [hm_eq n]
    exact mul_ne_zero (hBpos n) hc_ne_zero
  have hevent_bounded : ∀ᶠ n in atTop, B n ⊆ Metric.ball (0 : E) 1 :=
    hBlim 1 zero_lt_one
  have hevent_vol_fin : ∀ᶠ n in atTop, volume (B n) ≠ ∞ := by
    filter_upwards [hevent_bounded] with n hn
    have hvol_ball : volume (Metric.ball (0 : E) 1) ≠ ∞ :=
      measure_ball_lt_top.ne
    exact (lt_of_le_of_lt (measure_mono hn) measure_ball_lt_top).ne
  have hevent_m_fin : ∀ᶠ n in atTop, m n ≠ ∞ := by
    filter_upwards [hevent_vol_fin] with n hvol
    rw [hm_eq n]
    exact ENNReal.mul_ne_top hvol hc_ne_top
  have hp_le_q : ∀ n, p n ≤ q n := by
    intro n
    refine measure_mono ?_
    intro ω hω
    change ξ ω (B n) = 1 at hω
    change 0 < ξ ω (B n)
    rw [hω]
    exact zero_lt_one
  have hq_le_m_event : ∀ᶠ n in atTop, q n ≤ m n := by
    filter_upwards [hevent_bounded] with n hsub
    have hBb : Bornology.IsBounded (B n) := Metric.isBounded_ball.subset hsub
    let S : Set Ω := {ω | 0 < ξ ω (B n)}
    have hSm : MeasurableSet S := measurableSet_lt measurable_const
      ((Measure.measurable_coe (hB n)).comp hξ.measurable)
    have hq_eq : q n = ∫⁻ ω, S.indicator (1 : Ω → ℝ≥0∞) ω ∂P :=
      (lintegral_indicator_one hSm).symm
    have hm_lint : m n = ∫⁻ ω, ξ ω (B n) ∂P :=
      Measure.bind_apply (hB n) hξ.measurable.aemeasurable
    rw [hq_eq, hm_lint]
    refine lintegral_mono_ae ?_
    filter_upwards [hξ.ae_isPointMeasure] with ω hpt
    by_cases h : 0 < ξ ω (B n)
    · rw [Set.indicator_of_mem (show ω ∈ S from h), Pi.one_apply]
      obtain ⟨k, hk⟩ := hpt (B n) (hB n) hBb
      rw [hk] at h ⊢
      have hkpos : 0 < k := by exact_mod_cast h
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hkpos.ne')
    · rw [Set.indicator_of_notMem (show ω ∉ S from h)]
      exact zero_le
  have hMk_tendsto : Tendsto (fun k : ℕ => M
      {z | z.1 (Metric.ball 0 (1 / (k + 1 : ℝ))) = 1}) atTop (𝓝 c) :=
    tendsto_measure_ball_eq_one hξ hsimple hst hMtop
  have hMk_div : Tendsto (fun k : ℕ => M
      {z | z.1 (Metric.ball 0 (1 / (k + 1 : ℝ))) = 1} / c) atTop (𝓝 1) := by
    have h := ENNReal.Tendsto.div_const hMk_tendsto (Or.inr hc_ne_zero)
    rwa [ENNReal.div_self hc_ne_zero hc_ne_top] at h
  have hlower (k n : ℕ) (hsub : B n ⊆ Metric.ball 0 ((1 / (k + 1 : ℝ)) / 2))
      (hvol_fin : volume (B n) ≠ ∞) :
      M {z | z.1 (Metric.ball 0 (1 / (k + 1 : ℝ))) = 1} / c ≤ p n / m n := by
    let ε : ℝ := 1 / (k + 1 : ℝ)
    have hid := lintegral_ball_eq_one_eq_mul_volume hξ hη hstpair (hB n) ε
    have hineq :
        (∫⁻ ω, ∫⁻ x in B n, (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0)
          ∂(ξ ω) ∂P) ≤ p n := by
      have hmono : ∀ᵐ ω ∂P,
          (∫⁻ x in B n, (if ξ ω (Metric.ball x ε) = 1 then (1 : ℝ≥0∞) else 0) ∂(ξ ω)) ≤
            (if ξ ω (B n) = 1 then (1 : ℝ≥0∞) else 0) := by
        filter_upwards [hξ.ae_isPointMeasure, hξ.ae_isBoundedlyFinite] with ω hpt hbf
        exact lintegral_ball_eq_one_le_indicator_measure_eq_one hpt hbf (hB n) hsub
      have h := lintegral_mono_ae hmono
      have hmeas_event : MeasurableSet {ω | ξ ω (B n) = 1} :=
        ((Measure.measurable_coe (hB n)).comp hξ.measurable) (measurableSet_singleton 1)
      have hR : (∫⁻ ω, (if ξ ω (B n) = 1 then (1 : ℝ≥0∞) else 0) ∂P) = p n := by
        change (∫⁻ ω, (if ξ ω (B n) = 1 then (1 : ℝ≥0∞) else 0) ∂P) =
          P {ω | ξ ω (B n) = 1}
        rw [← lintegral_indicator_one hmeas_event]
        refine lintegral_congr fun ω => ?_
        by_cases h : ξ ω (B n) = 1 <;> simp [Set.indicator, h]
      exact h.trans_eq hR
    have hprod : M {z | z.1 (Metric.ball 0 ε) = 1} * volume (B n) ≤ p n := by
      rw [← hid]
      exact hineq
    change M {z | z.1 (Metric.ball 0 ε) = 1} / c ≤ p n / m n
    have hcancel : (M {z | z.1 (Metric.ball 0 ε) = 1} * volume (B n)) /
        (volume (B n) * c) = M {z | z.1 (Metric.ball 0 ε) = 1} / c := by
      rw [mul_comm (M {z | z.1 (Metric.ball 0 ε) = 1}) (volume (B n))]
      exact ENNReal.mul_div_mul_left _ _ (hBpos n) hvol_fin
    rw [← hcancel, ← hm_eq n]
    exact ENNReal.div_le_div_right hprod (m n)
  have hmain_lower (k : ℕ) :
      ∀ᶠ n in atTop, M {z | z.1 (Metric.ball 0 (1 / (k + 1 : ℝ))) = 1} / c ≤ p n / m n := by
    have hpos : 0 < (1 / (k + 1 : ℝ)) / 2 := by positivity
    filter_upwards [hBlim ((1 / (k + 1 : ℝ)) / 2) hpos, hevent_vol_fin] with n hsub hvol_fin
    exact hlower k n hsub hvol_fin
  have hpm : Tendsto (fun n => p n / m n) atTop (𝓝 1) := by
    refine tendsto_nhds_one_of_eventually_le_one_and_lower ?_ hMk_div hmain_lower
    filter_upwards [hevent_bounded, hevent_m_fin, hq_le_m_event] with n hsub hmfin hqm
    have hpm_le : p n ≤ m n := (hp_le_q n).trans hqm
    rw [ENNReal.div_le_iff (hm_ne_zero n) hmfin]
    simpa using hpm_le
  have hqm : Tendsto (fun n => q n / m n) atTop (𝓝 1) := by
    refine tendsto_nhds_one_of_eventually_le_one_and_lower ?_ hMk_div ?_
    · filter_upwards [hevent_m_fin, hq_le_m_event] with n hmfin hqm
      rw [ENNReal.div_le_iff (hm_ne_zero n) hmfin]
      simpa using hqm
    · intro k
      filter_upwards [hmain_lower k] with n hn
      exact hn.trans (ENNReal.div_le_div_right (hp_le_q n) (m n))
  have hq_event_pos : ∀ᶠ n in atTop, q n ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := ((tendsto_order.mp hMk_div).1 0 zero_lt_one).exists
    filter_upwards [hmain_lower k₀, hq_le_m_event, hevent_m_fin] with n hlow hqm hmfin
    have hpos : 0 < q n / m n := hk₀.trans_le (hlow.trans (ENNReal.div_le_div_right (hp_le_q n) (m n)))
    have hqne : q n ≠ 0 := by
      intro hq0
      have hzero : q n / m n = 0 := by
        rw [hq0, ENNReal.zero_div]
      exact hpos.ne' hzero
    exact hqne
  have hpq : Tendsto (fun n => p n / q n) atTop (𝓝 1) := by
    refine tendsto_nhds_one_of_eventually_le_one_and_lower ?_ hMk_div ?_
    · filter_upwards [hq_event_pos, hq_le_m_event, hevent_m_fin] with n hqne hqm hmfin
      have hqtop : q n ≠ ∞ := ne_top_of_le_ne_top hmfin hqm
      have hqpos : 0 < q n := pos_iff_ne_zero.mpr hqne
      rw [ENNReal.div_le_iff (pos_iff_ne_zero.mp hqpos) hqtop]
      simpa using hp_le_q n
    · intro k
      filter_upwards [hmain_lower k, hq_le_m_event] with n hn hqm
      exact hn.trans (ENNReal.div_le_div_left hqm (p n))
  exact ⟨hpq, hqm⟩

/-- Used for Theorem 31.5 (iii) of [kallenberg2021]: for a translation-stationary simple point
process `ξ ≠ 0` on `ℝ^d` and measurable sets `B n → {0}` of positive volume with finite `E ξ B_0`,
the probability that `ξ B_n = 1` is eventually positive. -/
theorem eventually_measure_apply_eq_one_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsTranslationStationary ξ P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0)
    (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) :
    ∀ᶠ n in atTop, 0 < P {ω | ξ ω (B n) = 1} := by
  have h := tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div hξ hsimple hst h0 hB hBpos hBlim hfin
  have h1 := h.1.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [h1] with n hn
  exact pos_iff_ne_zero.mpr (ENNReal.div_pos_iff.mp hn).1

/-- A form of Theorem 31.5 (i) of [kallenberg2021]: the probability `P{ξ B_n = 1}` is asymptotically
equivalent to the intensity `E ξ B_n`. -/
theorem tendsto_measure_apply_eq_one_div_bind {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : IsPointProcess ξ P) (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsTranslationStationary ξ P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0)
    (hB : ∀ n, MeasurableSet (B n)) (hBpos : ∀ n, volume (B n) ≠ 0)
    (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) :
    Tendsto (fun n ↦ P {ω | ξ ω (B n) = 1} / P.bind ξ (B n)) atTop (𝓝 1) := by
  have h := tendsto_measure_apply_eq_one_div_and_measure_apply_pos_div hξ hsimple hst h0 hB hBpos hBlim hfin
  have h1 := h.1.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have h2 := h.2.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hev : ∀ᶠ n in atTop,
      (P {ω | ξ ω (B n) = 1} / P {ω | 0 < ξ ω (B n)}) *
        (P {ω | 0 < ξ ω (B n)} / P.bind ξ (B n)) =
      P {ω | ξ ω (B n) = 1} / P.bind ξ (B n) := by
    filter_upwards [h1, h2] with n hn1 hn2
    have hq_ne_zero : P {ω | 0 < ξ ω (B n)} ≠ 0 := (ENNReal.div_pos_iff.mp hn2).1
    have hq_ne_top : P {ω | 0 < ξ ω (B n)} ≠ ∞ := (ENNReal.div_pos_iff.mp hn1).2
    exact ENNReal.div_mul_div_cancel hq_ne_zero hq_ne_top
  have hprod := ENNReal.Tendsto.mul h.1 (Or.inl one_ne_zero) h.2 (Or.inl one_ne_zero)
  have hprod1 : Tendsto (fun n => (P {ω | ξ ω (B n) = 1} / P {ω | 0 < ξ ω (B n)}) *
      (P {ω | 0 < ξ ω (B n)} / P.bind ξ (B n))) atTop (𝓝 1) := by
    simpa using hprod
  exact hprod1.congr' hev

end Kallenberg.Internal.PalmMeasures
