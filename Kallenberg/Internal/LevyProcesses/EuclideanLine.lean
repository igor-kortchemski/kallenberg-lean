/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.LevyProcesses.Definitions

/-! # The isometry between `ℝ` and one-dimensional Euclidean space

Algebraic and topological properties of `toEuclideanOne`, and the transfer of Lévy processes and
Lévy measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The map `toEuclideanOne` is continuous. -/
lemma continuous_toEuclideanOne : Continuous toEuclideanOne := by
  change Continuous fun x : ℝ ↦ WithLp.toLp 2 (Pi.single (0 : Fin 1) x : Fin 1 → ℝ)
  apply continuous_induced_rng.2
  change Continuous fun x : ℝ ↦ (Pi.single (0 : Fin 1) x : Fin 1 → ℝ)
  exact continuous_single (A := fun _ : Fin 1 ↦ ℝ) 0

/-- The map `toEuclideanOne` is measurable. -/
lemma measurable_toEuclideanOne : Measurable (toEuclideanOne : ℝ → EuclideanSpace ℝ (Fin 1)) :=
  continuous_toEuclideanOne.measurable

/-- The map `toEuclideanOne` sends zero to zero. -/
lemma toEuclideanOne_zero : toEuclideanOne (0 : ℝ) = 0 := by
  ext i
  fin_cases i
  rfl

/-- The coordinate of `toEuclideanOne x` is `x`. -/
lemma toEuclideanOne_apply (x : ℝ) : toEuclideanOne x 0 = x := by
  simp [toEuclideanOne]

/-- A vector of the one-dimensional Euclidean space is the image of its coordinate. -/
lemma toEuclideanOne_coordinate (u : EuclideanSpace ℝ (Fin 1)) :
    toEuclideanOne (u 0) = u := by
  ext i
  fin_cases i
  exact toEuclideanOne_apply _

/-- The map `toEuclideanOne` preserves the norm. -/
lemma norm_toEuclideanOne (x : ℝ) : ‖toEuclideanOne x‖ = ‖x‖ := by
  simp [toEuclideanOne, PiLp.norm_single, Real.norm_eq_abs]

/-- The map `toEuclideanOne` is additive. -/
lemma toEuclideanOne_add (x y : ℝ) :
    toEuclideanOne (x + y) = toEuclideanOne x + toEuclideanOne y := by
  ext i
  fin_cases i
  simp [toEuclideanOne]

/-- The map `toEuclideanOne` as a continuous linear map. -/
noncomputable def realToEuclidean : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun := toEuclideanOne
  map_add' x y := by
    ext i
    fin_cases i
    simp [toEuclideanOne_apply]
  map_smul' c x := by
    ext i
    fin_cases i
    simp [toEuclideanOne_apply]
  cont := continuous_toEuclideanOne

/-- The map `toEuclideanOne` preserves differences. -/
lemma toEuclideanOne_sub (x y : ℝ) :
    toEuclideanOne x - toEuclideanOne y = toEuclideanOne (x - y) := by
  exact (map_sub realToEuclidean x y).symm

/-- The image of `x` is zero if and only if `x` is zero. -/
lemma toEuclideanOne_eq_zero_iff (x : ℝ) : toEuclideanOne x = 0 ↔ x = 0 := by
  rw [← norm_eq_zero, norm_toEuclideanOne, norm_eq_zero]

/-- The inner product of the images is the product of the numbers. -/
lemma inner_toEuclideanOne (r x : ℝ) :
    (inner ℝ (toEuclideanOne r) (toEuclideanOne x) : ℝ) = r * x := by
  simp [toEuclideanOne, EuclideanSpace.inner_single_left]

/-! The next lemmas are the forms of the lemmas on `toEuclideanOne` for the continuous linear map
`realToEuclidean`, for rewriting. -/

/-- The only coordinate of `realToEuclidean x` is `x`. -/
lemma realToEuclidean_apply (x : ℝ) (i : Fin 1) : realToEuclidean x i = x := by
  rw [Subsingleton.elim i 0]
  exact toEuclideanOne_apply x

/-- A vector of the one-dimensional Euclidean space is the image of its coordinate by
`realToEuclidean`. -/
lemma realToEuclidean_coordinate (u : EuclideanSpace ℝ (Fin 1)) : realToEuclidean (u 0) = u :=
  toEuclideanOne_coordinate u

/-- The inner product of the images by `realToEuclidean` is the product of the numbers. -/
lemma inner_realToEuclidean (x y : ℝ) : (inner ℝ (realToEuclidean x) (realToEuclidean y) : ℝ) = x * y :=
  inner_toEuclideanOne x y

/-- The map `realToEuclidean` preserves the norm. -/
lemma norm_realToEuclidean (x : ℝ) : ‖realToEuclidean x‖ = |x| := norm_toEuclideanOne x

/-- The map `realToEuclidean` preserves the distances. -/
lemma edist_realToEuclidean (x y : ℝ) : edist (realToEuclidean x) (realToEuclidean y) = edist x y := by
  rw [edist_dist, edist_dist, dist_eq_norm, ← map_sub, norm_realToEuclidean, Real.dist_eq]

/-- The image of a nonnegative number is in the nonnegative orthant. -/
lemma toEuclideanOne_mem_nonnegOrthant {r : ℝ} (hr : 0 ≤ r) : toEuclideanOne r ∈ nonnegOrthant 1 := by
  intro i
  fin_cases i
  exact hr.trans_eq (toEuclideanOne_apply r).symm

/-- The map `toEuclideanOne` is a topological embedding. -/
lemma isEmbedding_toEuclideanOne : Topology.IsEmbedding toEuclideanOne := by
  refine Topology.IsEmbedding.of_leftInverse (f := fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    (g := toEuclideanOne) (fun x ↦ ?_) (by fun_prop) continuous_toEuclideanOne
  exact toEuclideanOne_apply x

/-- The map `toEuclideanOne` is a measurable embedding. -/
lemma measurableEmbedding_toEuclideanOne : MeasurableEmbedding toEuclideanOne := by
  apply isEmbedding_toEuclideanOne.measurableEmbedding
  rw [Set.range_eq_univ.mpr (fun u ↦ ⟨u 0, toEuclideanOne_coordinate u⟩)]
  exact MeasurableSet.univ

/-- A measure on `ℝ` is a Lévy measure if its image in the one-dimensional Euclidean space is one.
-/
lemma isLevyMeasure_of_map_toEuclideanOne {ν : Measure ℝ}
    (hν : (ν.map toEuclideanOne).IsLevyMeasure) : ν.IsLevyMeasure := by
  constructor
  · have hz : (ν.map toEuclideanOne) {0} = 0 := hν.zero
    rw [Measure.map_apply continuous_toEuclideanOne.measurable (measurableSet_singleton 0)] at hz
    have heq : toEuclideanOne ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
      ext x
      exact toEuclideanOne_eq_zero_iff x
    rwa [heq] at hz
  · have h := hν.lintegral_lt_top
    have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ min (‖x‖ₑ ^ 2) 1 := by fun_prop
    rw [lintegral_map hmeas continuous_toEuclideanOne.measurable] at h
    have heq : (fun x : ℝ ↦ min (‖toEuclideanOne x‖ₑ ^ 2) 1) =
        fun x ↦ min (‖x‖ₑ ^ 2) 1 := by
      funext x
      have hnorm := congrArg ENNReal.ofReal (norm_toEuclideanOne x)
      rw [ofReal_norm, ofReal_norm] at hnorm
      rw [hnorm]
    rwa [heq] at h

/-- A multiple of a real Lévy process plus a linear drift is a Lévy process. -/
lemma isLevyProcess_smul_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P) (c d : ℝ) :
    IsLevyProcess (fun t ω ↦ c * X t ω + d * (t : ℝ)) P where
  zero := by
    filter_upwards [hX.zero] with ω hω
    simp [hω]
  hasStationaryIncrements := by
    intro s t h
    let u : ℝ → ℝ := fun x ↦ c * x + d * (h : ℝ)
    have hu : Measurable u := (measurable_const_mul c).add measurable_const
    have hh := (hX.hasStationaryIncrements s t h).comp hu
    convert hh using 1 <;> ext ω <;> simp only [Function.comp_apply, u] <;> push_cast <;> ring
  hasIndepIncrements := by
    intro n t ht
    have hh := (hX.hasIndepIncrements n t ht).comp
      (fun i x ↦ c * x + d * ((t i.succ : ℝ) - (t i.castSucc : ℝ)))
      (fun _ ↦ (measurable_const_mul c).add measurable_const)
    convert hh using 1
    all_goals
      ext i ω
      simp only [Function.comp_apply]
      ring
  tendstoInMeasure := by
    intro t
    exact tendstoInMeasure_add (tendstoInMeasure_const_mul (hX.tendstoInMeasure t) c)
      (tendstoInMeasure_mul_time d t)

/-- The image in the one-dimensional Euclidean space of a real Lévy process is a Lévy process. -/
lemma isLevyProcess_toEuclideanOne {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P) :
    IsLevyProcess (fun t ω ↦ toEuclideanOne (X t ω)) P where
  zero := by
    filter_upwards [hX.zero] with ω hω
    rw [hω]
    exact toEuclideanOne_zero
  hasStationaryIncrements := by
    intro s t h
    have hh := (hX.hasStationaryIncrements s t h).comp realToEuclidean.measurable
    convert hh using 1 <;> ext ω i <;> fin_cases i <;>
      simp [realToEuclidean, toEuclideanOne_apply]
  hasIndepIncrements := hX.hasIndepIncrements.map realToEuclidean
  tendstoInMeasure := by
    intro t
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hh := (tendstoInMeasure_iff_norm.mp (hX.tendstoInMeasure t)) ε hε
    apply hh.congr'
    filter_upwards with s
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [toEuclideanOne_sub, norm_toEuclideanOne]

end Kallenberg.Internal.LevyProcesses
