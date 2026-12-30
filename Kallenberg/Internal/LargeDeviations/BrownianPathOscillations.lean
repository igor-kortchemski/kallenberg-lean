/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Kallenberg.Internal.BrownianCalculus.BrownianPaths
import Kallenberg.Internal.Markov.MaximalInequality
import Kallenberg.Internal.Brownian.BrownianMotion
import Kallenberg.Internal.Brownian.StrongMarkov
import Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.SubGaussian

/-! # Auxiliary results: Brownian paths as random elements, oscillations

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`.

* `exists_continuousMap_of_isBrownianVec`: a Brownian motion in `ℝᵈ` as a random element of
  `C(ℝ≥0, ℝᵈ)`.
* `map_continuousMap_eq_of_isBrownianVec`: its law is unique.
* `isBrownianVec_smul`, `map_iteratedLogScaling_eq`: Brownian scaling.
* `hasLaw_normalizedIncrements`: the normalized increments on a regular grid are standard Gaussian.
* `measure_exists_le_norm_sub_le`: the oscillations in the cells of a regular grid.
* `iIndepFun_stoppedIncrement`: the increments over successive intervals are independent random
  paths. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-! ### The rescaled path -/

/-- Check of `iteratedLogScaling`: it is [kallenberg2021], formula (34) of Chapter 24, at every time
`s`. -/
theorem iteratedLogScaling_apply (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (t s : ℝ≥0) :
    iteratedLogScaling x t s = (√(2 * (t : ℝ) * Real.log (Real.log (t : ℝ))))⁻¹ • x (s * t) :=
  rfl

/-! ### Brownian motion as a random element of the space of continuous paths -/

/-- The measure under which a process is a Brownian motion in `ℝᵈ` is a probability measure, also
for `d = 0`. -/
theorem isProbabilityMeasure_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsProbabilityMeasure P :=
  hB.iIndepFun.isProbabilityMeasure

/-- A process that is almost surely equal to a Brownian motion, at all times together, is a Brownian
motion. -/
theorem isBrownianVec_congr {B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (h : ∀ᵐ ω ∂P, ∀ t, B' t ω = B t ω) : IsBrownianVec B' P where
  isBrownianReal i := by
    refine ⟨(hB.isBrownianReal i).toIsPreBrownianReal.congr fun t ↦ ?_, ?_⟩
    · filter_upwards [h] with ω hω
      rw [hω t]
    · filter_upwards [h, (hB.isBrownianReal i).cont] with ω hω hc
      simpa only [hω] using hc
  iIndepFun := by
    refine hB.iIndepFun.congr fun i ↦ ?_
    filter_upwards [h] with ω hω
    funext t
    rw [hω t]

/-- The values of a Brownian motion in `ℝᵈ` are almost everywhere measurable. -/
theorem aemeasurable_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) (t : ℝ≥0) :
    AEMeasurable (B t) P :=
  (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t).aemeasurable

/-- A random continuous path is almost everywhere measurable if all its values are. The time set is
any second countable locally compact space, for instance `ℝ≥0` or `Set.Iic T`. -/
theorem aemeasurable_continuousMap_of_forall_eval {T E : Type*} [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : Ω → C(T, E)}
    (h : ∀ t, AEMeasurable (fun ω ↦ X ω t) P) : AEMeasurable X P := by
  refine NullMeasurable.aemeasurable ?_
  have h1 : Measurable (fun ω : NullMeasurableSpace Ω P ↦ X ω) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact (h t).nullMeasurable
  exact h1

/-- A Brownian motion in `ℝᵈ` has a version `W` that is a random element of the space of continuous
paths. It starts from `0` for every `ω`, and almost surely it is equal to the given process at all
times together. -/
theorem exists_continuousMap_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    ∃ W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)), AEMeasurable W P ∧ (∀ ω, W ω 0 = 0) ∧ (∀ᵐ ω ∂P, ∀ t, W ω t = B t ω) ∧
      IsBrownianVec (fun t ω ↦ W ω t) P := by
  classical
  have hP := isProbabilityMeasure_of_isBrownianVec hB
  let W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦
    if h : Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0 then ⟨fun t ↦ B t ω, h.1⟩ else 0
  have hWB : ∀ᵐ ω ∂P, ∀ t, W ω t = B t ω := by
    filter_upwards [(Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.2,
      Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hB] with ω h1 h2 t
    simp only [W, dite_eq_left (And.intro h1 h2)]
    rfl
  have hW : IsBrownianVec (fun t ω ↦ W ω t) P := isBrownianVec_congr hB hWB
  refine ⟨W, aemeasurable_continuousMap_of_forall_eval fun t ↦ aemeasurable_of_isBrownianVec hW t, fun ω ↦ ?_, hWB, hW⟩
  by_cases h : Continuous (fun t ↦ B t ω) ∧ B 0 ω = 0
  · simp only [W, dite_eq_left h]
    exact h.2
  · simp only [W, dite_eq_right h]
    rfl

/-- A random continuous path that is a Brownian motion is almost everywhere measurable. -/
theorem aemeasurable_continuousMap_of_isBrownianVec {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hW : IsBrownianVec (fun t ω ↦ W ω t) P) : AEMeasurable W P :=
  aemeasurable_continuousMap_of_forall_eval fun t ↦ aemeasurable_of_isBrownianVec hW t

/-- The law of a Brownian motion on the space of continuous paths is unique. -/
theorem map_continuousMap_eq_of_isBrownianVec {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {W' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hW' : IsBrownianVec (fun t ω ↦ W' ω t) P') : P.map W = P'.map W' := by
  have hP := isProbabilityMeasure_of_isBrownianVec hW
  have hP' := isProbabilityMeasure_of_isBrownianVec hW'
  have hm := aemeasurable_continuousMap_of_isBrownianVec hW
  have hm' := aemeasurable_continuousMap_of_isBrownianVec hW'
  let V := hm.mk W
  let V' := hm'.mk W'
  have hV : IsBrownianVec (fun t ω ↦ V ω t) P := isBrownianVec_congr hW (by
    filter_upwards [hm.ae_eq_mk] with ω hω t
    rw [hω])
  have hV' : IsBrownianVec (fun t ω ↦ V' ω t) P' := isBrownianVec_congr hW' (by
    filter_upwards [hm'.ae_eq_mk] with ω hω t
    rw [hω])
  have hVm : Measurable V := hm.measurable_mk
  have hVm' : Measurable V' := hm'.measurable_mk
  have hVt := ContinuousMap.measurable_iff_eval.1 hVm
  have hVt' := ContinuousMap.measurable_iff_eval.1 hVm'
  rw [Measure.map_congr hm.ae_eq_mk, Measure.map_congr hm'.ae_eq_mk]
  have h1 := Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec hVt' hV' hVt hV
  have hPV : IsProbabilityMeasure (P.map V) := (Measure.isProbabilityMeasure_map_iff hVm.aemeasurable).2 hP
  have hPV' : IsProbabilityMeasure (P'.map V') := (Measure.isProbabilityMeasure_map_iff hVm'.aemeasurable).2 hP'
  refine Kallenberg.Internal.FunctionalConvergence.map_continuousMap_eq_of_forall_finset dense_univ (μ := P.map V) (ν := P'.map V')
    fun k t _ ↦ ?_
  have he : Measurable fun (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (j : Fin k) ↦ x (t j) :=
    measurable_pi_iff.2 fun j ↦ (continuous_eval_const (t j)).measurable
  have hr : Measurable fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (j : Fin k) ↦ x (t j) := by fun_prop
  have h2 := congrArg (Measure.map fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (j : Fin k) ↦ x (t j)) h1
  rw [Measure.map_map hr (measurable_pi_iff.2 hVt), Measure.map_map hr (measurable_pi_iff.2 hVt')] at h2
  rw [Measure.map_map he hVm, Measure.map_map he hVm']
  exact h2

/-- A random continuous path on `[0, T]` with the finite-dimensional laws of a Brownian motion is
almost everywhere measurable, and it has the law of the restriction to `[0, T]` of a path version
`W` of that Brownian motion. -/
theorem map_eq_map_restrict_of_identDistrib {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {T : ℝ≥0}
    {B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} {W : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P')
    (hWB : ∀ᵐ ω ∂P', ∀ t, W ω t = B t ω) {X : Ω → C(Set.Iic T, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ (k : ℕ) (t : Fin k → Set.Iic T), IdentDistrib (fun ω j ↦ X ω (t j)) (fun ω j ↦ B (t j) ω) P P') :
    AEMeasurable X P ∧ P.map X = P'.map fun ω ↦ (W ω).restrict (Set.Iic T) := by
  have hP' := isProbabilityMeasure_of_isBrownianVec hW
  have hP : IsProbabilityMeasure P := by
    have h := hX 0 Fin.elim0
    refine (Measure.isProbabilityMeasure_map_iff h.aemeasurable_fst).1 ?_
    rw [h.map_eq]
    exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable_snd).2 hP'
  have hT : LocallyCompactSpace (Set.Iic T) := isClosed_Iic.locallyCompactSpace
  have hXm : AEMeasurable X P := aemeasurable_continuousMap_of_forall_eval fun t ↦
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hX 1 fun _ ↦ t).aemeasurable_fst
  have hWm : AEMeasurable (fun ω ↦ (W ω).restrict (Set.Iic T)) P' :=
    aemeasurable_continuousMap_of_forall_eval fun t ↦ aemeasurable_of_isBrownianVec hW t
  refine ⟨hXm, ?_⟩
  have h1 : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 hP
  have h2 : IsProbabilityMeasure (P'.map fun ω ↦ (W ω).restrict (Set.Iic T)) := (Measure.isProbabilityMeasure_map_iff hWm).2 hP'
  refine Kallenberg.Internal.FunctionalConvergence.map_continuousMap_eq_of_forall_finset dense_univ fun k t _ ↦ ?_
  have he : Measurable fun (x : C(Set.Iic T, EuclideanSpace ℝ (Fin d))) (j : Fin k) ↦ x (t j) :=
    measurable_pi_iff.2 fun j ↦ (continuous_eval_const (t j)).measurable
  rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hXm, AEMeasurable.map_map_of_aemeasurable he.aemeasurable hWm]
  refine (hX k t).map_eq.trans (Measure.map_congr ?_)
  filter_upwards [hWB] with ω hω
  funext j
  exact (hω _).symm

/-! ### Scaling -/

/-- Brownian scaling in `ℝᵈ`: for `t > 0`, the process `s ↦ B (s t) / √t` is a Brownian motion. -/
theorem isBrownianVec_smul {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {t : ℝ≥0} (ht : t ≠ 0) :
    IsBrownianVec (fun s ω ↦ (√(t : ℝ))⁻¹ • B (s * t) ω) P where
  isBrownianReal i := by
    simpa [mul_comm] using (hB.isBrownianReal i).smul ht
  iIndepFun :=
    hB.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) s ↦ (√(t : ℝ))⁻¹ * f (s * t)) fun _ ↦ by fun_prop

/-- For `t > 0`, the rescaled path of [kallenberg2021], formula (34) of Chapter 24, of a Brownian
motion `W` has the law of `(2 log log t)^(-1/2) W`. -/
theorem map_iteratedLogScaling_eq {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) {t : ℝ≥0}
    (ht : t ≠ 0) :
    P.map (fun ω ↦ iteratedLogScaling (W ω) t) = P.map fun ω ↦ (√(2 * Real.log (Real.log (t : ℝ))))⁻¹ • W ω := by
  let V : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦ (√(t : ℝ))⁻¹ • (W ω).comp ⟨fun s ↦ s * t, by fun_prop⟩
  have hV : IsBrownianVec (fun s ω ↦ V ω s) P := isBrownianVec_smul hW ht
  let c : ℝ := (√(2 * Real.log (Real.log (t : ℝ))))⁻¹
  have hc : Measurable fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ c • x := (continuous_const_smul c).measurable
  have h1 : (fun ω ↦ iteratedLogScaling (W ω) t) = (fun x ↦ c • x) ∘ V := by
    funext ω
    ext1 s
    simp only [iteratedLogScaling_apply, Function.comp_apply, ContinuousMap.smul_apply, V, c, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, smul_smul]
    rw [show 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) = t * (2 * Real.log (Real.log (t : ℝ))) by ring,
      Real.sqrt_mul t.coe_nonneg, mul_inv, mul_comm]
  rw [h1, ← AEMeasurable.map_map_of_aemeasurable hc.aemeasurable (aemeasurable_continuousMap_of_isBrownianVec hV),
    map_continuousMap_eq_of_isBrownianVec hV hW,
    AEMeasurable.map_map_of_aemeasurable hc.aemeasurable (aemeasurable_continuousMap_of_isBrownianVec hW)]
  rfl

/-! ### Increments -/

/-- Increments of a Brownian motion in `ℝᵈ` are uncorrelated for different coordinates, or over
successive intervals. -/
theorem covariance_sub_sub_eq_zero_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {i j : Fin d}
    {s t u v : ℝ≥0} (hst : s ≤ t) (huv : u ≤ v) (h : i ≠ j ∨ t ≤ u) :
    cov[fun ω ↦ B t ω i - B s ω i, fun ω ↦ B v ω j - B u ω j; P] = 0 := by
  have hP := isProbabilityMeasure_of_isBrownianVec hB
  have hL (i : Fin d) (t : ℝ≥0) : MemLp (fun ω ↦ B t ω i) 2 P :=
    ((hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  by_cases hij : i = j
  · subst hij
    have htu : t ≤ u := h.resolve_left fun h ↦ h rfl
    rw [covariance_fun_sub_fun_sub (hL i t) (hL i s) (hL i v) (hL i u), (hB.isBrownianReal i).covariance_fun_eval,
      (hB.isBrownianReal i).covariance_fun_eval, (hB.isBrownianReal i).covariance_fun_eval, (hB.isBrownianReal i).covariance_fun_eval,
      min_eq_left (htu.trans huv), min_eq_left htu, min_eq_left (hst.trans (htu.trans huv)), min_eq_left (hst.trans htu)]
    ring
  · refine IndepFun.covariance_eq_zero ?_ ((hL i t).sub (hL i s)) ((hL j v).sub (hL j u))
    exact (hB.iIndepFun.indepFun hij).comp (φ := fun f : ℝ≥0 → ℝ ↦ f t - f s) (ψ := fun f : ℝ≥0 → ℝ ↦ f v - f u)
      (by fun_prop) (by fun_prop)

/-- Families of increments of a Brownian motion in `ℝᵈ` are independent if the increments of
different families are for different coordinates, or over successive intervals. -/
private lemma iIndepFun_increments {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {T : Type*} {S : T → Type*}
    (i : ∀ t, S t → Fin d) (u v : ∀ t, S t → ℝ≥0) (huv : ∀ t s, u t s ≤ v t s)
    (h : ∀ t t', t ≠ t' → ∀ s s', i t s ≠ i t' s' ∨ v t s ≤ u t' s' ∨ v t' s' ≤ u t s) :
    iIndepFun (fun t ω s ↦ B (v t s) ω (i t s) - B (u t s) ω (i t s)) P := by
  classical
  have hP := isProbabilityMeasure_of_isBrownianVec hB
  have hG := Kallenberg.Internal.Brownian.isGaussianProcess_coord_of_isBrownianVec hB
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
    (X := fun t s ω ↦ B (v t s) ω (i t s) - B (u t s) ω (i t s)) ?_ (fun t s ↦ ?_) fun t t' htt s s' ↦ ?_
  · refine hG.of_isGaussianProcess fun p ↦ ⟨{⟨i p.1 p.2, v p.1 p.2⟩, ⟨i p.1 p.2, u p.1 p.2⟩},
      { toFun x := x ⟨⟨i p.1 p.2, v p.1 p.2⟩, by simp⟩ - x ⟨⟨i p.1 p.2, u p.1 p.2⟩, by simp⟩
        map_add' x y := by simp; ring
        map_smul' c x := by simp; ring }, fun ω ↦ by simp⟩
  · exact ((hB.isBrownianReal _).aemeasurable _).sub ((hB.isBrownianReal _).aemeasurable _)
  · rcases h t t' htt s s' with h | h | h
    · exact covariance_sub_sub_eq_zero_of_isBrownianVec hB (huv _ _) (huv _ _) (Or.inl h)
    · exact covariance_sub_sub_eq_zero_of_isBrownianVec hB (huv _ _) (huv _ _) (Or.inr h)
    · rw [covariance_comm]
      exact covariance_sub_sub_eq_zero_of_isBrownianVec hB (huv _ _) (huv _ _) (Or.inr h)

/-- The increments of a Brownian motion in `ℝᵈ` over the first `N` cells of the grid of step
`δ > 0`, divided by `√δ`, form a standard Gaussian vector with `N d` coordinates. -/
theorem hasLaw_normalizedIncrements {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) (N : ℕ) {δ : ℝ≥0} (hδ : δ ≠ 0) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun p : Fin N × Fin d ↦
        (√(δ : ℝ))⁻¹ * (B ((((p.1 : ℕ) : ℝ≥0) + 1) * δ) ω p.2 - B (((p.1 : ℕ) : ℝ≥0) * δ) ω p.2))
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) P := by
  have hmono (k : ℕ) : (k : ℝ≥0) * δ ≤ ((k : ℝ≥0) + 1) * δ := by
    gcongr
    exact le_self_add
  have h1 := iIndepFun_increments hB (T := Fin N × Fin d) (S := fun _ ↦ Unit) (fun p _ ↦ p.2) (fun p _ ↦ ((p.1 : ℕ) : ℝ≥0) * δ)
    (fun p _ ↦ (((p.1 : ℕ) : ℝ≥0) + 1) * δ) (fun p _ ↦ hmono _) (fun p q hpq _ _ ↦ by
      by_cases h : p.2 = q.2
      · right
        have h' : p.1 ≠ q.1 := fun h' ↦ hpq (Prod.ext h' h)
        rcases lt_or_gt_of_ne h' with h' | h'
        · left
          have : ((p.1 : ℕ) : ℝ≥0) + 1 ≤ ((q.1 : ℕ) : ℝ≥0) := by exact_mod_cast h'
          gcongr
        · right
          have : ((q.1 : ℕ) : ℝ≥0) + 1 ≤ ((p.1 : ℕ) : ℝ≥0) := by exact_mod_cast h'
          gcongr
      · exact Or.inl h)
  have h2 := h1.comp (fun _ f ↦ (√(δ : ℝ))⁻¹ * f ()) fun _ ↦ by fun_prop
  have h3 (p : Fin N × Fin d) : HasLaw (fun ω ↦
      (√(δ : ℝ))⁻¹ * (B ((((p.1 : ℕ) : ℝ≥0) + 1) * δ) ω p.2 - B (((p.1 : ℕ) : ℝ≥0) * δ) ω p.2)) (gaussianReal 0 1) P := by
    have h4 := (((hB.isBrownianReal p.2).shift (((p.1 : ℕ) : ℝ≥0) * δ)).smul hδ).hasLaw_eval 1
    simpa [add_mul] using h4
  have h5 := iIndepFun.hasLaw_pi h3 h2
  have h6 : HasLaw (WithLp.toLp 2 : (Fin N × Fin d → ℝ) → EuclideanSpace ℝ (Fin N × Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) (Measure.pi fun _ ↦ gaussianReal 0 1) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact h6.comp h5

/-! ### Independence of the increments over successive intervals -/

/-- The increments of the path `x` after the time `a`, stopped at the time `b`: the path
`s ↦ x (a + min s (b - a)) - x a`. -/
def stoppedIncrement (a b : ℝ≥0) (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s ↦ x (a + min s (b - a)) - x a, by fun_prop⟩

/-- The value of `stoppedIncrement` at every time. -/
theorem stoppedIncrement_apply (a b : ℝ≥0) (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (s : ℝ≥0) :
    stoppedIncrement a b x s = x (a + min s (b - a)) - x a :=
  rfl

/-- The value of `stoppedIncrement a b x` at the time `t - a`, for `t` in `[a, b]`. -/
theorem stoppedIncrement_apply_sub {a b t : ℝ≥0} (hat : a ≤ t) (htb : t ≤ b) (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    stoppedIncrement a b x (t - a) = x t - x a := by
  rw [stoppedIncrement_apply, min_eq_left (tsub_le_tsub_right htb a), add_tsub_cancel_of_le hat]

/-- The map `stoppedIncrement a b` is measurable on the space of continuous paths. -/
theorem measurable_stoppedIncrement (a b : ℝ≥0) :
    Measurable (stoppedIncrement a b : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  ContinuousMap.measurable_iff_eval.2 fun _ ↦
    (continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable

/-- Random continuous paths are independent as random elements of the path space if they are
independent as processes. -/
private lemma iIndepFun_continuousMap_of_coe {ι : Type*} {X : ι → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : iIndepFun (fun n ω (t : ℝ≥0) ↦ X n ω t) P) : iIndepFun X P := by
  rw [iIndepFun_iff_iIndep] at h ⊢
  have h1 (n : ι) : MeasurableSpace.comap (X n) inferInstance =
      MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X n ω t) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
  simpa only [h1] using h

/-- The increments of a Brownian motion in `ℝᵈ` over successive intervals `[a n, b n]`, with
`b n ≤ a (n + 1)`, are independent random elements of the space of continuous paths. -/
theorem iIndepFun_stoppedIncrement {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) {a b : ℕ → ℝ≥0}
    (hab : ∀ n, a n ≤ b n) (hb : ∀ n, b n ≤ a (n + 1)) : iIndepFun (fun n ω ↦ stoppedIncrement (a n) (b n) (W ω)) P := by
  have hmono : Monotone a := monotone_nat_of_le_succ fun n ↦ (hab n).trans (hb n)
  have hv (n : ℕ) (s : ℝ≥0) : a n + min s (b n - a n) ≤ b n :=
    (add_le_add_right (min_le_right _ _) _).trans (add_tsub_cancel_of_le (hab n)).le
  have h1 := iIndepFun_increments hW (T := ℕ) (S := fun _ ↦ Fin d × ℝ≥0) (fun _ p ↦ p.1) (fun n _ ↦ a n)
    (fun n p ↦ a n + min p.2 (b n - a n)) (fun _ _ ↦ le_self_add) (fun n k hnk p q ↦ by
      right
      rcases lt_or_gt_of_ne hnk with h | h
      · exact Or.inl ((hv n _).trans ((hb n).trans (hmono h)))
      · exact Or.inr ((hv k _).trans ((hb k).trans (hmono h))))
  exact iIndepFun_continuousMap_of_coe (h1.comp
    (fun _ f (s : ℝ≥0) ↦ (WithLp.toLp 2 fun i ↦ f (i, s) : EuclideanSpace ℝ (Fin d))) fun _ ↦ by fun_prop)

/-! ### Oscillations -/

/-- A centered Gaussian variable is nonnegative with probability at least `1/2`. -/
private lemma inv_two_le_gaussianReal_Ici (v : ℝ≥0) : 2⁻¹ ≤ gaussianReal 0 v (Set.Ici 0) := by
  have h : gaussianReal 0 v (Set.Iic 0) = gaussianReal 0 v (Set.Ici 0) := by
    calc gaussianReal 0 v (Set.Iic 0)
        = (gaussianReal 0 v).map (fun x ↦ -x) (Set.Iic 0) := by rw [gaussianReal_map_neg, neg_zero]
      _ = gaussianReal 0 v (Set.Ici 0) := by
        rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp
  have h1 : (1 : ℝ≥0∞) ≤ 2 * gaussianReal 0 v (Set.Ici 0) := by
    calc (1 : ℝ≥0∞) = gaussianReal 0 v (Set.Iic 0 ∪ Set.Ici 0) := by
          rw [Set.Iic_union_Ici, measure_univ]
      _ ≤ gaussianReal 0 v (Set.Iic 0) + gaussianReal 0 v (Set.Ici 0) := measure_union_le _ _
      _ = 2 * gaussianReal 0 v (Set.Ici 0) := by rw [h, two_mul]
  have h2 := (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).2 h1
  rwa [mul_one] at h2

/-- The Gaussian upper tail bound. -/
private lemma measure_ge_le_of_hasLaw_gaussianReal [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * v))) := by
  have h : HasSubgaussianMGF X v P := by
    refine ⟨fun t ↦ ?_, fun t ↦ (mgf_gaussianReal hX t).le.trans (by simp)⟩
    have h1 : Integrable (fun x ↦ Real.exp (t * x)) (P.map X) := by
      rw [hX.map_eq]
      exact integrable_exp_mul_gaussianReal t
    exact h1.comp_aemeasurable hX.aemeasurable
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h.measure_ge_le hx)

/-- The maximal inequality along a finite sequence of times. -/
private lemma measure_exists_lt_le_of_monotone {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {t : ℕ → ℝ≥0} (ht : Monotone t) (x : ℝ) (n : ℕ) :
    P {ω | ∃ k ≤ n, x < B (t k) ω - B (t 0) ω} ≤ 2 * P {ω | x < B (t n) ω - B (t 0) ω} := by
  have hζ (i : ℕ) : AEMeasurable (fun ω ↦ B (t (i + 1)) ω - B (t i) ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hq (k : ℕ) (hk : k ≤ n) : (2⁻¹ : ℝ≥0∞) ≤
      P {ω | ∑ i ∈ Finset.Ico k n, (B (t (i + 1)) ω - B (t i) ω) ∈ Set.Ici (0 : ℝ)} := by
    have h := hB.hasLaw_sub (t n) (t k)
    have hset : {ω | ∑ i ∈ Finset.Ico k n, (B (t (i + 1)) ω - B (t i) ω) ∈ Set.Ici (0 : ℝ)} =
        (B (t n) - B (t k)) ⁻¹' Set.Ici 0 := by
      ext ω
      rw [Set.mem_ofPred_eq, Finset.sum_Ico_sub (fun i ↦ B (t i) ω) hk]
      rfl
    rw [hset, ← Measure.map_apply_of_aemeasurable h.aemeasurable measurableSet_Ici, h.map_eq]
    exact inv_two_le_gaussianReal_Ici _
  have key := Internal.Markov.mul_measure_exists_sum_mem_le (hB.hasIndepIncrements.nat ht) hζ
    (A := Set.Ioi x) (B := Set.Ici 0) (C := Set.Ioi x) measurableSet_Ioi measurableSet_Ici
    (fun a ha b hb ↦ lt_add_of_lt_of_nonneg ha hb) hq
  have hsum (k : ℕ) (ω : Ω) :
      ∑ i ∈ Finset.range k, (B (t (i + 1)) ω - B (t i) ω) = B (t k) ω - B (t 0) ω :=
    Finset.sum_range_sub (fun i ↦ B (t i) ω) k
  simp only [hsum, Set.mem_Ioi] at key
  exact (ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top).1 key

/-- The tail bound for the maximum of a Brownian motion on `[0, T]`. -/
private lemma measure_exists_le_lt_le [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (T : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    P {ω | ∃ s ≤ T, x < B s ω} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) := by
  let t (n k : ℕ) : ℝ≥0 := T * (k / (n + 1))
  let E (n : ℕ) : Set Ω := {ω | ∃ k ≤ n + 1, x < B (t n k) ω - B (t n 0) ω}
  have ht (n : ℕ) : Monotone (t n) := fun i j hij ↦ by
    simp only [t]
    gcongr
  have ht0 (n : ℕ) : t n 0 = 0 := by simp [t]
  have htn (n : ℕ) : t n (n + 1) = T := by
    simp only [t]
    push_cast
    rw [div_self (by positivity), mul_one]
  have hE (n : ℕ) : P (E n) ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) := by
    refine (measure_exists_lt_le_of_monotone hB.toIsPreBrownianReal (ht n) x (n + 1)).trans ?_
    gcongr
    refine le_trans (measure_mono_ae ?_)
      (measure_ge_le_of_hasLaw_gaussianReal (hB.hasLaw_eval T) hx)
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω h0 hω
    have hω' : x < B (t n (n + 1)) ω - B (t n 0) ω := hω
    rw [htn, ht0, h0, sub_zero] at hω'
    exact hω'.le
  have hmono : Monotone fun N ↦ ⋂ n, ⋂ (_ : N ≤ n), E n := fun N N' h ↦
    Set.iInter_mono fun n ↦ Set.iInter_mono' fun hn ↦ ⟨h.trans hn, le_rfl⟩
  calc P {ω | ∃ s ≤ T, x < B s ω} ≤ P (⋃ N, ⋂ n, ⋂ (_ : N ≤ n), E n) := by
        refine measure_mono_ae ?_
        filter_upwards [hB.eval_zero_ae_eq_zero, hB.cont] with ω h0 hcont hω
        obtain ⟨s, hsT, hs⟩ : ∃ s ≤ T, x < B s ω := hω
        have hT : T ≠ 0 := by
          rintro rfl
          rw [nonpos_iff_eq_zero.1 hsT, h0] at hs
          exact hs.not_ge hx
        have hT0 : (0 : ℝ) < T := by exact_mod_cast pos_of_ne_zero hT
        let a : ℝ := s / T
        have ha0 : 0 ≤ a := by positivity
        have ha1 : a ≤ 1 := (div_le_one hT0).2 (by exact_mod_cast hsT)
        let k (n : ℕ) : ℕ := ⌊a * ((n : ℝ) + 1)⌋₊
        have hk (n : ℕ) : k n ≤ n + 1 := by
          refine Nat.floor_le_of_le ?_
          push_cast
          exact mul_le_of_le_one_left (by positivity) ha1
        have hlim : Tendsto (fun n ↦ t n (k n)) atTop (𝓝 s) := by
          rw [← NNReal.tendsto_coe]
          have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          have h2 := ((tendsto_nat_floor_mul_div_atTop ha0).comp h1).const_mul (T : ℝ)
          have h3 : (T : ℝ) * a = s := by
            simp only [a]
            field_simp
          rw [h3] at h2
          refine h2.congr fun n ↦ ?_
          simp [t, k]
        have hev : ∀ᶠ n in atTop, x < B (t n (k n)) ω :=
          ((hcont.tendsto s).comp hlim).eventually (lt_mem_nhds hs)
        obtain ⟨N, hN⟩ := eventually_atTop.1 hev
        refine Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 fun n hn ↦ ⟨k n, hk n, ?_⟩⟩
        rw [ht0, h0, sub_zero]
        exact hN n hn
    _ = ⨆ N, P (⋂ n, ⋂ (_ : N ≤ n), E n) := hmono.measure_iUnion
    _ ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (2 * T))) :=
        iSup_le fun N ↦ (measure_mono (Set.iInter₂_subset N le_rfl)).trans (hE N)

/-- The tail bound for the maximal absolute value of a real Brownian motion on `[0, T]`, with a
large inequality in the event. -/
theorem measure_exists_le_abs_le {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    P {ω | ∃ s ≤ T, x ≤ |B s ω|} ≤ ENNReal.ofReal (4 * Real.exp (-x ^ 2 / (2 * T))) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have h1 (y : ℝ) (hy : y ∈ Set.Ioo 0 x) :
      P {ω | ∃ s ≤ T, x ≤ |B s ω|} ≤ ENNReal.ofReal (4 * Real.exp (-y ^ 2 / (2 * T))) := by
    calc P {ω | ∃ s ≤ T, x ≤ |B s ω|} ≤ P ({ω | ∃ s ≤ T, y < B s ω} ∪ {ω | ∃ s ≤ T, y < (-B) s ω}) := by
          refine measure_mono ?_
          rintro ω ⟨s, hs, h⟩
          rcases lt_abs.1 (hy.2.trans_le h) with h | h
          · exact Or.inl ⟨s, hs, h⟩
          · exact Or.inr ⟨s, hs, h⟩
      _ ≤ 2 * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * T))) + 2 * ENNReal.ofReal (Real.exp (-y ^ 2 / (2 * T))) :=
          (measure_union_le _ _).trans
            (add_le_add (measure_exists_le_lt_le hB T hy.1.le) (measure_exists_le_lt_le hB.neg T hy.1.le))
      _ = ENNReal.ofReal (4 * Real.exp (-y ^ 2 / (2 * T))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ← add_mul, ENNReal.ofReal_ofNat]
          norm_num
  have h2 : Continuous fun y : ℝ ↦ ENNReal.ofReal (4 * Real.exp (-y ^ 2 / (2 * T))) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine ge_of_tendsto ((h2.tendsto x).mono_left (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with y hy using h1 y hy

/-- A vector of `ℝᵈ` of norm at least `h > 0` has a coordinate of absolute value at least `h / √d`.
-/
private lemma exists_div_sqrt_le_abs {h : ℝ} (hh : 0 < h) {x : EuclideanSpace ℝ (Fin d)} (hx : h ≤ ‖x‖) :
    ∃ i, h / √(d : ℝ) ≤ |x i| := by
  by_contra! hlt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
    linarith
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have h1 : ‖x‖ ^ 2 < h ^ 2 := by
      calc ‖x‖ ^ 2 = ∑ i, x i ^ 2 := EuclideanSpace.real_norm_sq_eq x
        _ < ∑ _i : Fin d, (h / √(d : ℝ)) ^ 2 := by
            refine Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ ?_
            rw [← sq_abs (x i)]
            exact pow_lt_pow_left₀ (hlt i) (abs_nonneg _) two_ne_zero
        _ = h ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt hd'.le]
            field_simp
    exact absurd (pow_le_pow_left₀ hh.le hx 2) (not_le.2 h1)

/-- The oscillations of a Brownian motion in `ℝᵈ` in the first `N` cells of the grid of step `δ`:
the probability that in one of the cells the distance to the value at the left end reaches `h` is at
most `4 d N exp (-h² / (2 d δ))`. -/
theorem measure_exists_le_norm_sub_le {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) (N : ℕ) (δ : ℝ≥0) {h : ℝ}
    (hh : 0 < h) :
    P {ω | ∃ k < N, ∃ s ∈ Set.Icc ((k : ℝ≥0) * δ) (((k : ℝ≥0) + 1) * δ), h ≤ ‖B s ω - B ((k : ℝ≥0) * δ) ω‖} ≤
      ENNReal.ofReal (4 * d * N * Real.exp (-h ^ 2 / (2 * d * δ))) := by
  let A (k : ℕ) (i : Fin d) : Set Ω := {ω | ∃ s ≤ δ, h / √(d : ℝ) ≤ |B ((k : ℝ≥0) * δ + s) ω i - B ((k : ℝ≥0) * δ) ω i|}
  have hA (k : ℕ) (i : Fin d) : P (A k i) ≤ ENNReal.ofReal (4 * Real.exp (-h ^ 2 / (2 * d * δ))) := by
    have hd : (0 : ℝ) < d := by exact_mod_cast i.pos
    refine (measure_exists_le_abs_le ((hB.isBrownianReal i).shift ((k : ℝ≥0) * δ)) δ
      (div_pos hh (Real.sqrt_pos.2 hd))).trans_eq ?_
    congr 3
    rw [div_pow, Real.sq_sqrt hd.le, ← neg_div, div_div]
    ring
  calc P {ω | ∃ k < N, ∃ s ∈ Set.Icc ((k : ℝ≥0) * δ) (((k : ℝ≥0) + 1) * δ), h ≤ ‖B s ω - B ((k : ℝ≥0) * δ) ω‖}
      ≤ P (⋃ k ∈ Finset.range N, ⋃ i ∈ (Finset.univ : Finset (Fin d)), A k i) := by
        refine measure_mono ?_
        rintro ω ⟨k, hk, s, hs, hsh⟩
        obtain ⟨i, hi⟩ := exists_div_sqrt_le_abs hh hsh
        refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ _, s - (k : ℝ≥0) * δ, ?_, ?_⟩⟩
        · rw [tsub_le_iff_left]
          exact hs.2.trans_eq (by ring)
        · rw [add_tsub_cancel_of_le hs.1]
          exact hi
    _ ≤ ∑ _k ∈ Finset.range N, ∑ _i : Fin d, ENNReal.ofReal (4 * Real.exp (-h ^ 2 / (2 * d * δ))) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ ↦
          (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hA k i))
    _ = ENNReal.ofReal (4 * d * N * Real.exp (-h ^ 2 / (2 * d * δ))) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_nsmul,
          ← ENNReal.ofReal_nsmul]
        congr 1
        simp only [nsmul_eq_mul]
        ring

end Kallenberg.Internal.LargeDeviations
