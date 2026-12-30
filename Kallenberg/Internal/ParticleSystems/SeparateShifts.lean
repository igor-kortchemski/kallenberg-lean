/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.MotionLaws
public import Kallenberg.ParticleSystems.FlatGeometry
public import Kallenberg.Internal.ParticleSystems.CommonShifts
public import Kallenberg.Internal.ParticleSystems.FlatShifts
-- `import all` for the private `continuous_projection`, `isometry_coordinates`
import all Kallenberg.Internal.ParticleSystems.FlatShifts
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Topology.Bases

/-! # Auxiliary results: From diagonal shifts to separate shifts

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.StationaryFlats`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology Pointwise

namespace Kallenberg.Internal.ParticleSystems.SeparateShifts

open AffineSubspace Submodule

variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

variable {k : ℕ}

local notation "F" => Flat D k

/-- The component of a vector orthogonal to the direction of a flat. -/
private noncomputable def Q (a : F) : D →L[ℝ] D :=
  ContinuousLinearMap.id ℝ D - a.direction.projection

/-- The orthogonal component of a fixed vector is continuous in the flat. -/
private theorem continuous_Q_apply (y : D) :
    Continuous fun a : F => Q a y := by
  have hproj : Continuous fun a : F => a.direction.projection :=
    continuous_projection.comp (FlatShifts.continuous_direction (E := D) (k := k))
  have h : Continuous fun a : F => a.direction.projection y :=
    hproj.clm_apply continuous_const
  have hsub : Continuous fun a : F => y - a.direction.projection y :=
    continuous_const.sub h
  exact hsub

/-- The orthogonal component is norm non-increasing. -/
private theorem norm_Q_le (a : F) (y : D) : ‖Q a y‖ ≤ ‖y‖ := by
  have h : Q a y = (a.direction.toSubmodule)ᗮ.starProjection y := by
    rw [Submodule.starProjection_orthogonal_val]
    rfl
  rw [h]
  exact Submodule.norm_starProjection_apply_le _ y

/-- Shifting a flat does not change its orthogonal component map. -/
private theorem Q_vadd (z : D) (a : F) (y : D) :
    Q (z +ᵥ a) y = Q a y := by
  have hdir : (z +ᵥ a).direction = a.direction :=
    ((vadd_flat_spec (E := D) (k := k)).1 z a).1
  simp [Q, hdir]

/-- The vector associated with an optional index of the dense sequence. -/
private noncomputable def shiftOf : Option ℕ → D
  | none => 0
  | some i => TopologicalSpace.denseSeq D i

/-- The pair of a flat and the flat shifted by a common vector. -/
private noncomputable def diagShift (z : D) (p : F × F) : F × F :=
  (z +ᵥ p.1, z +ᵥ p.2)

/-- A diagonal shift is measurable. -/
private theorem measurable_diagShift (z : D) : Measurable (diagShift (k := k) z) := by
  have hv : Measurable fun a : F => z +ᵥ a :=
    ((vadd_flat_spec (E := D) (k := k)).2.comp
      (continuous_const.prodMk continuous_id)).measurable
  exact (hv.comp measurable_fst).prodMk (hv.comp measurable_snd)

/-- Shifting only the first flat by a fixed vector is measurable. -/
private theorem measurable_targetShift (x : D) :
    Measurable fun p : F × F => (x +ᵥ p.1, p.2) := by
  have hv : Measurable fun a : F => x +ᵥ a :=
    ((vadd_flat_spec (E := D) (k := k)).2.comp
      (continuous_const.prodMk continuous_id)).measurable
  exact (hv.comp measurable_fst).prodMk measurable_snd

/-- The condition that the dense sequence hits a pair of flats at a given index. -/
private def good (n i : ℕ) (x : D) (p : F × F) : Prop :=
  ‖Q p.1 (TopologicalSpace.denseSeq D i - x)‖ < 1 / ((n : ℝ) + 1) ∧
    ‖Q p.2 (TopologicalSpace.denseSeq D i)‖ < 1 / ((n : ℝ) + 1)

/-- The first-hit piece at an index. -/
private def piece (n i : ℕ) (x : D) : Set (F × F) :=
  {p | good n i x p ∧ ∀ j < i, ¬ good n j x p}

/-- The set of pairs of flats without any hit. -/
private def noHit (n : ℕ) (x : D) : Set (F × F) :=
  {p | ∀ i, ¬ good n i x p}

/-- The pieces indexed by `Option ℕ`: first hits and the complement of all hits. -/
private def region (n : ℕ) (x : D) : Option ℕ → Set (F × F)
  | none => noHit n x
  | some i => piece n i x

/-- The label of a pair of flats: the first hitting index, or `none` if there is no hit. -/
private noncomputable def label (n : ℕ) (x : D) (p : F × F) : Option ℕ := by
  classical
  exact if h : ∃ i, good n i x p then some (Nat.find h) else none

/-- The `good` condition is measurable. -/
private theorem measurableSet_good (n i : ℕ) (x : D) :
    MeasurableSet {p : F × F | good n i x p} := by
  have h1 : Measurable fun p : F × F =>
      ‖Q p.1 (TopologicalSpace.denseSeq D i - x)‖ :=
    ((continuous_norm.comp (continuous_Q_apply _)).measurable).comp measurable_fst
  have h2 : Measurable fun p : F × F =>
      ‖Q p.2 (TopologicalSpace.denseSeq D i)‖ :=
    ((continuous_norm.comp (continuous_Q_apply _)).measurable).comp measurable_snd
  exact (measurableSet_lt h1 measurable_const).inter
    (measurableSet_lt h2 measurable_const)

/-- The first-hit piece at an index is measurable. -/
private theorem measurableSet_piece (n i : ℕ) (x : D) :
    MeasurableSet (piece (k := k) n i x) := by
  have hlt : MeasurableSet {p : F × F | ∃ j < i, good n j x p} := by
    have hset : {p : F × F | ∃ j < i, good n j x p} =
        ⋃ j ∈ Finset.range i, {p : F × F | good n j x p} := by
      ext p
      simp
    rw [hset]
    exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_good n j x
  have hpiece : piece n i x = {p : F × F | good n i x p} \ {p | ∃ j < i, good n j x p} := by
    ext p
    simp [piece, not_exists]
  rw [hpiece]
  exact (measurableSet_good n i x).diff hlt

/-- The no-hit set is measurable. -/
private theorem measurableSet_noHit (n : ℕ) (x : D) :
    MeasurableSet (noHit (k := k) n x) := by
  have hset : noHit n x = (⋃ i : ℕ, {p : F × F | good n i x p})ᶜ := by
    ext p
    simp [noHit]
  rw [hset]
  exact (MeasurableSet.iUnion fun i => measurableSet_good n i x).compl

/-- The regions indexed by `Option ℕ` are measurable. -/
private theorem measurableSet_region (n : ℕ) (x : D) (o : Option ℕ) :
    MeasurableSet (region (k := k) n x o) := by
  cases o with
  | none => exact measurableSet_noHit n x
  | some i => exact measurableSet_piece n i x

/-- The label is `none` iff there is no hit. -/
private theorem label_eq_none_iff (n : ℕ) (x : D) (p : F × F) :
    label n x p = none ↔ ∀ i, ¬ good n i x p := by
  classical
  by_cases h : ∃ i, good n i x p
  · have hlabel : label n x p = some (Nat.find h) := by
      unfold label
      rw [dite_eq_left h]
    rw [hlabel]
    constructor
    · intro hcon
      cases hcon
    · intro hnone
      obtain ⟨i, hi⟩ := h
      exact False.elim (hnone i hi)
  · have hlabel : label n x p = none := by
      unfold label
      rw [dite_eq_right h]
    rw [hlabel]
    constructor
    · intro _ i
      exact fun hgood => h ⟨i, hgood⟩
    · intro _
      rfl

/-- The label is `some i` iff `i` is the first hit. -/
private theorem label_eq_some_iff (n i : ℕ) (x : D) (p : F × F) :
    label n x p = some i ↔ good n i x p ∧ ∀ j < i, ¬ good n j x p := by
  classical
  by_cases h : ∃ i, good n i x p
  · have hlabel : label n x p = some (Nat.find h) := by
      unfold label
      rw [dite_eq_left h]
    rw [hlabel]
    constructor
    · intro heq
      have hi : Nat.find h = i := Option.some.inj heq
      subst hi
      exact (Nat.find_eq_iff h).mp rfl
    · rintro ⟨hgi, hnot⟩
      rw [Option.some.injEq]
      exact (Nat.find_eq_iff h).mpr ⟨hgi, hnot⟩
  · have hlabel : label n x p = none := by
      unfold label
      rw [dite_eq_right h]
    rw [hlabel]
    constructor
    · intro hcon
      cases hcon
    · rintro ⟨hgi, _⟩
      exact False.elim (h ⟨i, hgi⟩)

/-- The fiber of the label over `o` is the region `o`. -/
private theorem label_mem_region_iff (n : ℕ) (x : D) (o : Option ℕ) (p : F × F) :
    label n x p = o ↔ p ∈ region n x o := by
  cases o with
  | none => simpa [region, noHit, Set.mem_ofPred_eq] using label_eq_none_iff n x p
  | some i => simpa [region, piece, Set.mem_ofPred_eq] using label_eq_some_iff n i x p

/-- A diagonal shift preserves the `good` condition. -/
private theorem good_diagShift (n i : ℕ) (x : D) (z : D) (p : F × F) :
    good n i x (diagShift z p) ↔ good n i x p := by
  have h1 : Q (z +ᵥ p.1) = Q p.1 :=
    ContinuousLinearMap.ext fun y => Q_vadd z p.1 y
  have h2 : Q (z +ᵥ p.2) = Q p.2 :=
    ContinuousLinearMap.ext fun y => Q_vadd z p.2 y
  simp only [good, diagShift, h1, h2]

/-- A diagonal shift preserves the first-hit pieces. -/
private theorem preimage_diagShift_piece (n i : ℕ) (x : D) (z : D) :
    diagShift (k := k) z ⁻¹' piece n i x = piece n i x := by
  ext p
  simp only [Set.mem_preimage, piece, Set.mem_ofPred_eq, good_diagShift]

/-- A diagonal shift preserves the no-hit set. -/
private theorem preimage_diagShift_noHit (n : ℕ) (x : D) (z : D) :
    diagShift (k := k) z ⁻¹' noHit n x = noHit n x := by
  ext p
  simp only [Set.mem_preimage, noHit, Set.mem_ofPred_eq, good_diagShift]

/-- A diagonal shift preserves each region. -/
private theorem preimage_diagShift_region (n : ℕ) (x : D) (z : D) (o : Option ℕ) :
    diagShift (k := k) z ⁻¹' region n x o = region n x o := by
  cases o with
  | none => exact preimage_diagShift_noHit n x z
  | some i => exact preimage_diagShift_piece n i x z

/-- The label is invariant under diagonal shifts. -/
private theorem label_diagShift (n : ℕ) (x : D) (z : D) (p : F × F) :
    label n x (diagShift z p) = label n x p := by
  have hmem : p ∈ region n x (label n x p) :=
    (label_mem_region_iff n x (label n x p) p).mp rfl
  have hmem' : diagShift z p ∈ region n x (label n x p) := by
    have hpre := preimage_diagShift_region (k := k) n x z (label n x p)
    rw [← hpre] at hmem
    exact hmem
  exact (label_mem_region_iff n x (label n x p) (diagShift z p)).mpr hmem'

/-- The shift used at step `n`. -/
private noncomputable def shiftAt (n : ℕ) (x : D) (p : F × F) : D :=
  shiftOf (label n x p)

/-- The approximating diagonal translation at step `n`. -/
private noncomputable def shifted (n : ℕ) (x : D) (p : F × F) : F × F :=
  diagShift (shiftAt n x p) p

/-- On a pair with spanning directions, the dense sequence has a good index. -/
private theorem exists_good_of_span (n : ℕ) (x : D) {p : F × F}
    (hspan : p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤) :
    ∃ i, good n i x p := by
  let a : F := p.1
  let b : F := p.2
  have hx : x ∈ a.direction.toSubmodule ⊔ b.direction.toSubmodule := by
    rw [hspan]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hx
  obtain ⟨v, hv, w, hw, hvw⟩ := hx
  have hwxa : w - x ∈ a.direction.toSubmodule := by
    have hwx : w - x = -v := by
      rw [← hvw]
      abel
    rw [hwx]
    exact a.direction.toSubmodule.neg_mem hv
  have hQa : Q a (w - x) = 0 := by
    have hproj : a.direction.projection (w - x) = w - x := by
      change a.direction.toSubmodule.starProjection (w - x) = w - x
      exact Submodule.starProjection_eq_self_iff.mpr hwxa
    simp [Q, hproj]
  have hQb : Q b w = 0 := by
    have hproj : b.direction.projection w = w := by
      change b.direction.toSubmodule.starProjection w = w
      exact Submodule.starProjection_eq_self_iff.mpr hw
    simp [Q, hproj]
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq D).exists_dist_lt w hεpos
  have hi' : dist (TopologicalSpace.denseSeq D i) w < ε := by
    simpa [dist_comm] using hi
  refine ⟨i, ?_, ?_⟩
  · have hdiff : TopologicalSpace.denseSeq D i - x = (w - x) + (TopologicalSpace.denseSeq D i - w) := by
      abel
    have hQ : Q a (TopologicalSpace.denseSeq D i - x) =
        Q a (TopologicalSpace.denseSeq D i - w) := by
      rw [hdiff, map_add, hQa, zero_add]
    calc ‖Q a (TopologicalSpace.denseSeq D i - x)‖
        = ‖Q a (TopologicalSpace.denseSeq D i - w)‖ := by rw [hQ]
      _ ≤ ‖TopologicalSpace.denseSeq D i - w‖ := norm_Q_le a _
      _ = dist (TopologicalSpace.denseSeq D i) w := by rw [dist_eq_norm]
      _ < ε := hi'
  · have hdiff : TopologicalSpace.denseSeq D i = w + (TopologicalSpace.denseSeq D i - w) := by
      abel
    have hQ : Q b (TopologicalSpace.denseSeq D i) =
        Q b (TopologicalSpace.denseSeq D i - w) := by
      conv_lhs => rw [hdiff]
      rw [map_add, hQb, zero_add]
    calc ‖Q b (TopologicalSpace.denseSeq D i)‖
        = ‖Q b (TopologicalSpace.denseSeq D i - w)‖ := by rw [hQ]
      _ ≤ ‖TopologicalSpace.denseSeq D i - w‖ := norm_Q_le b _
      _ = dist (TopologicalSpace.denseSeq D i) w := by rw [dist_eq_norm]
      _ < ε := hi'

/-- The distance between two translates of the same flat is the norm of the orthogonal
component of the difference of the shifts. -/
private theorem dist_vadd_eq_norm_Q (a : F) (y z : D) :
    dist (z +ᵥ a) (y +ᵥ a) = ‖Q a (z - y)‖ := by
  have hdirz : (z +ᵥ a).direction = a.direction :=
    ((vadd_flat_spec (E := D) (k := k)).1 z a).1
  have hdiry : (y +ᵥ a).direction = a.direction :=
    ((vadd_flat_spec (E := D) (k := k)).1 y a).1
  have hnpz : (z +ᵥ a).nearestPoint = a.nearestPoint + Q a z := by
    rw [((vadd_flat_spec (E := D) (k := k)).1 z a).2]
    rfl
  have hnpy : (y +ᵥ a).nearestPoint = a.nearestPoint + Q a y := by
    rw [((vadd_flat_spec (E := D) (k := k)).1 y a).2]
    rfl
  rw [← isometry_coordinates.dist_eq]
  rw [Prod.dist_eq]
  have hcoord : Flat.coordinates (z +ᵥ a) = (a.direction.projection,
      a.nearestPoint + Q a z) := by
    simp [Flat.coordinates, hdirz, hnpz]
  have hcoord' : Flat.coordinates (y +ᵥ a) = (a.direction.projection,
      a.nearestPoint + Q a y) := by
    simp [Flat.coordinates, hdiry, hnpy]
  rw [hcoord, hcoord']
  simp only [dist_self, max_eq_right dist_nonneg]
  rw [dist_eq_norm]
  have hsub : (a.nearestPoint + Q a z) - (a.nearestPoint + Q a y) = Q a (z - y) := by
    rw [map_sub]
    abel
  rw [hsub]

/-- If the orthogonal components of the shifts converge to zero, the translates converge. -/
private theorem tendsto_vadd_of_tendsto_Q (a : F) {t : ℕ → D} {y : D}
    (h : Tendsto (fun n => ‖Q a (t n - y)‖) atTop (𝓝 0)) :
    Tendsto (fun n => t n +ᵥ a) atTop (𝓝 (y +ᵥ a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_vadd_eq_norm_Q] using h

/-- Under the spanning condition, the approximating translations converge to the one-sided
shift. -/
private theorem tendsto_shifted_of_span (x : D) (p : F × F)
    (hspan : p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤) :
    Tendsto (fun n => shifted n x p) atTop (𝓝 (x +ᵥ p.1, p.2)) := by
  let t : ℕ → D := fun n => shiftAt n x p
  have ht_good : ∀ n, ∃ i, label n x p = some i ∧ good n i x p := by
    intro n
    cases hlab : label n x p with
    | none =>
        have hnone := (label_eq_none_iff n x p).mp hlab
        obtain ⟨i, hi⟩ := exists_good_of_span n x hspan
        exact False.elim (hnone i hi)
    | some i =>
        exact ⟨i, rfl, ((label_eq_some_iff n i x p).mp hlab).1⟩
  have ht_bound_a : ∀ n, ‖Q p.1 (t n - x)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨i, hlab, hgood⟩ := ht_good n
    have ht_eq : t n = TopologicalSpace.denseSeq D i := by
      change shiftOf (label n x p) = TopologicalSpace.denseSeq D i
      rw [hlab]
      rfl
    rw [ht_eq]
    exact hgood.1
  have ht_bound_b : ∀ n, ‖Q p.2 (t n)‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨i, hlab, hgood⟩ := ht_good n
    have ht_eq : t n = TopologicalSpace.denseSeq D i := by
      change shiftOf (label n x p) = TopologicalSpace.denseSeq D i
      rw [hlab]
      rfl
    rw [ht_eq]
    exact hgood.2
  have ha : Tendsto (fun n => ‖Q p.1 (t n - x)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (ht_bound_a n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hb : Tendsto (fun n => ‖Q p.2 (t n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) (fun n => (ht_bound_b n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h1 : Tendsto (fun n => t n +ᵥ p.1) atTop (𝓝 (x +ᵥ p.1)) :=
    tendsto_vadd_of_tendsto_Q p.1 ha
  have hb' : Tendsto (fun n => ‖Q p.2 (t n - 0)‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using hb
  have h2' : Tendsto (fun n => t n +ᵥ p.2) atTop (𝓝 ((0 : D) +ᵥ p.2)) :=
    tendsto_vadd_of_tendsto_Q p.2 (y := 0) hb' 
  have h2 : Tendsto (fun n => t n +ᵥ p.2) atTop (𝓝 p.2) := by
    have hzero : (0 : D) +ᵥ p.2 = p.2 := zero_vadd D p.2
    rw [hzero] at h2'
    exact h2'
  change Tendsto (fun n => (t n +ᵥ p.1, t n +ᵥ p.2)) atTop (𝓝 (x +ᵥ p.1, p.2))
  exact Filter.Tendsto.prodMk_nhds h1 h2

/-- The preimage of a measurable set under the approximating diagonal translation is a disjoint
countable union of diagonal preimages. -/
private theorem preimage_shifted (n : ℕ) (x : D) {A : Set (F × F)} :
    shifted n x ⁻¹' A =
      ⋃ o : Option ℕ, (region n x o ∩ (diagShift (shiftOf o)) ⁻¹' A) := by
  ext p
  constructor
  · intro hp
    have hmem : p ∈ region n x (label n x p) :=
      (label_mem_region_iff n x (label n x p) p).mp rfl
    refine Set.mem_iUnion.mpr ⟨label n x p, hmem, ?_⟩
    simpa [shifted, diagShift, shiftAt] using hp
  · intro hp
    rw [Set.mem_iUnion] at hp
    obtain ⟨o, hpo, hApre⟩ := hp
    have hlab : label n x p = o := (label_mem_region_iff n x o p).mpr hpo
    simpa [shifted, diagShift, shiftAt, hlab] using hApre

/-- The approximating diagonal translation is measurable. -/
private theorem measurable_shifted (n : ℕ) (x : D) : Measurable (shifted (k := k) n x) := by
  intro A hA
  rw [preimage_shifted n x]
  exact MeasurableSet.iUnion fun o =>
    (measurableSet_region n x o).inter
      ((measurable_diagShift (k := k) (shiftOf o)) hA)

/-- The approximating diagonal translation preserves any boundedly finite measure invariant under
all diagonal shifts. -/
private theorem map_shifted (M : Measure (F × F))
    (hd : ∀ z : D, M.map (diagShift (k := k) z) = M) (n : ℕ) (x : D) :
    M.map (shifted n x) = M := by
  ext A hA
  rw [Measure.map_apply (measurable_shifted (k := k) n x) hA, preimage_shifted n x]
  let G : Option ℕ → Set (F × F) := fun o =>
    region n x o ∩ (diagShift (shiftOf o)) ⁻¹' A
  have hGmeas : ∀ o, MeasurableSet (G o) := fun o =>
    (measurableSet_region n x o).inter ((measurable_diagShift (k := k) (shiftOf o)) hA)
  have hGdisj : Pairwise fun o₁ o₂ => Disjoint (G o₁) (G o₂) := by
    intro o₁ o₂ hne
    rw [Set.disjoint_left]
    intro p hp1 hp2
    have h1 : p ∈ region n x o₁ := hp1.1
    have h2 : p ∈ region n x o₂ := hp2.1
    have hl1 : label n x p = o₁ := (label_mem_region_iff n x o₁ p).mpr h1
    have hl2 : label n x p = o₂ := (label_mem_region_iff n x o₂ p).mpr h2
    exact hne (hl1.symm.trans hl2)
  rw [measure_iUnion hGdisj hGmeas]
  have hterm : ∀ o : Option ℕ, M (G o) = M (region n x o ∩ A) := by
    intro o
    have hinv : (diagShift (k := k) (shiftOf o)) ⁻¹' region (k := k) n x o =
        region (k := k) n x o :=
      preimage_diagShift_region (k := k) n x (shiftOf o) o
    have hset : G o = (diagShift (k := k) (shiftOf o)) ⁻¹' (region n x o ∩ A) := by
      change region n x o ∩ (diagShift (k := k) (shiftOf o)) ⁻¹' A =
        (diagShift (k := k) (shiftOf o)) ⁻¹' (region n x o ∩ A)
      rw [Set.preimage_inter, hinv]
    calc M (G o) = M ((diagShift (k := k) (shiftOf o)) ⁻¹' (region n x o ∩ A)) := by rw [hset]
      _ = M (region n x o ∩ A) := by
        have hmap := congrArg (fun ν : Measure (F × F) => ν (region n x o ∩ A))
          (hd (shiftOf o))
        rw [Measure.map_apply (measurable_diagShift (k := k) (shiftOf o))
          ((measurableSet_region n x o).inter hA)] at hmap
        exact hmap
  calc ∑' o : Option ℕ, M (G o)
      = ∑' o : Option ℕ, M (region n x o ∩ A) := tsum_congr hterm
    _ = M (⋃ o : Option ℕ, region n x o ∩ A) := by
        rw [measure_iUnion]
        · intro o₁ o₂ hne
          change Disjoint (region n x o₁ ∩ A) (region n x o₂ ∩ A)
          rw [Set.disjoint_left]
          intro p hp1 hp2
          have hl1 : label n x p = o₁ := (label_mem_region_iff n x o₁ p).mpr hp1.1
          have hl2 : label n x p = o₂ := (label_mem_region_iff n x o₂ p).mpr hp2.1
          exact hne (hl1.symm.trans hl2)
        · exact fun o => (measurableSet_region n x o).inter hA
    _ = M A := by
        congr 1
        ext p
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        constructor
        · rintro ⟨o, ho, hpA⟩
          exact hpA
        · intro hpA
          exact ⟨label n x p, (label_mem_region_iff n x (label n x p) p).mp rfl, hpA⟩

/-- Project helper for the proof of [kallenberg2021], Theorem 30.17: diagonal translation
invariance and the spanning condition imply separate translation invariance of the first flat. -/
theorem separate {M : Measure (F × F)} (hf : M.IsBoundedlyFinite)
    (hd : ∀ z : D, M.map (fun p ↦ (z +ᵥ p.1, z +ᵥ p.2)) = M)
    (hs : ∀ᵐ p ∂M, p.1.direction.toSubmodule ⊔ p.2.direction.toSubmodule = ⊤)
    (x : D) : M.map (fun p ↦ (x +ᵥ p.1, p.2)) = M := by
  have hProper : ProperSpace (Flat D k) :=
    (properSpace_and_standardBorelSpace_flat (E := D) (k := k)).1
  have hStd : StandardBorelSpace (Flat D k) :=
    (properSpace_and_standardBorelSpace_flat (E := D) (k := k)).2
  let g : F × F → F × F := fun p => (x +ᵥ p.1, p.2)
  have hg : Measurable g := measurable_targetShift x
  have hle_x : M.map g ≤ M := by
    refine CommonShifts.limit_map hf (f := fun n => shifted n x) (g := g)
      (fun n => measurable_shifted (k := k) n x) hg ?_ ?_
    · intro n
      exact map_shifted M hd n x
    · filter_upwards [hs] with p hp
      exact tendsto_shifted_of_span x p hp
  let gneg : F × F → F × F := fun p => ((-x) +ᵥ p.1, p.2)
  have hgneg : Measurable gneg := measurable_targetShift (-x)
  have hle_neg : M.map gneg ≤ M := by
    refine CommonShifts.limit_map hf (f := fun n => shifted n (-x)) (g := gneg)
      (fun n => measurable_shifted (k := k) n (-x)) hgneg ?_ ?_
    · intro n
      exact map_shifted M hd n (-x)
    · filter_upwards [hs] with p hp
      exact tendsto_shifted_of_span (-x) p hp
  have hmono : (M.map gneg).map g ≤ M.map g :=
    Measure.map_mono hle_neg hg
  have hleft : (M.map gneg).map g = M := by
    rw [Measure.map_map hg hgneg]
    have hcomp : g ∘ gneg = id := by
      funext p
      ext <;> simp [g, gneg, ← add_vadd]
    rw [hcomp, Measure.map_id]
  have hMle : M ≤ M.map g := by
    conv_lhs => rw [← hleft]
    exact hmono
  exact le_antisymm hle_x hMle

end Kallenberg.Internal.ParticleSystems.SeparateShifts
