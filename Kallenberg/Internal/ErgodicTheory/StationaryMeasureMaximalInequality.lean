/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.DisjointConvexTranslations
public import Kallenberg.Measure.Localized
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: The maximal inequality for stationary random measures

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ}

/-- The shift of a measure on `ℝ^d` evaluated at a measurable set: `(θ_s μ) B = μ {x | x + s ∈ B}`.
-/
private lemma translate_apply {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    (μ : Measure E) (s : E) {B : Set E} (hB : MeasurableSet B) :
    μ.translate s B = μ {x | x + s ∈ B} := by
  unfold Measure.translate
  rw [Measure.map_apply (measurable_add_const s) hB]
  rfl

/-- Applying the translate by `-x` to a measurable set gives the translate of that set by `x`. -/
private lemma translate_neg_apply_vadd (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    μ.translate (-x) B = μ (x +ᵥ B) := by
  rw [translate_apply μ (-x) hB]
  congr 1
  ext y
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp [add_comm]

/-- For an s-finite kernel `κ : Ω → Measure ℝ^d` and a measurable set `B`, the map
`(ω, x) ↦ κ ω (x +ᵥ B)` is jointly measurable. -/
private lemma measurable_apply_vadd_of_isSFiniteKernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel κ]
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ κ p.1 (p.2 +ᵥ B) := by
  let κ' : Kernel (Ω × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    κ.comap Prod.fst measurable_fst
  let t : Set ((Ω × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
    {q | q.2 - q.1.2 ∈ B}
  have ht : MeasurableSet t := by
    exact hB.preimage (by fun_prop)
  have hmeas : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
      κ' p (Prod.mk p ⁻¹' t) :=
    Kernel.measurable_kernel_prodMk_left (κ := κ') ht
  convert hmeas using 1
  funext p
  congr 1
  ext y
  simp only [t, Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  simp [sub_eq_add_neg, add_comm]

/-- The ratio of the volumes of the balls of radii `a + b` and `a` in `ℝ^d`. -/
private lemma volume_ball_div_volume_ball {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b)) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) =
      ENNReal.ofReal (((a + b) / a) ^ d) := by
  let v1 : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv1pos : 0 < v1 := Metric.measure_ball_pos volume 0 one_pos
  have hv1ne : v1 ≠ 0 := hv1pos.ne'
  have hv1top : v1 ≠ ∞ := measure_ball_lt_top.ne
  have hva : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) =
      ENNReal.ofReal (a ^ d) * v1 := by
    rw [Measure.addHaar_ball_of_pos _ 0 ha, finrank_euclideanSpace_fin]
  have hvab : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b)) =
      ENNReal.ofReal ((a + b) ^ d) * v1 := by
    rw [Measure.addHaar_ball_of_pos _ 0 (by linarith), finrank_euclideanSpace_fin]
  calc
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b)) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)
        = (ENNReal.ofReal ((a + b) ^ d) * v1) / (ENNReal.ofReal (a ^ d) * v1) := by
          rw [hvab, hva]
    _ = ENNReal.ofReal ((a + b) ^ d) / ENNReal.ofReal (a ^ d) := by
          exact ENNReal.mul_div_mul_right _ _ hv1ne hv1top
    _ = ENNReal.ofReal (((a + b) ^ d) / (a ^ d)) := by
          rw [ENNReal.ofReal_div_of_pos (pow_pos ha d)]
    _ = ENNReal.ofReal (((a + b) / a) ^ d) := by
          rw [div_pow]

/-- Pathwise packing estimate: for a fixed measure `ξ`, a finite family `B 0 ⊆ ⋯ ⊆ B n` and
`a > 0`, the set of points `x` in the ball of radius `a` where `ξ` exceeds `r` times the volume
on some `x +ᵥ B k` (with `k ≤ n`) is controlled by `ξ` on the ball of radius `a + b`, where `b`
bounds the norms of the points of `B n`. -/
private lemma pathwise_packing_bound {d : ℕ}
    {ξ : Measure (EuclideanSpace ℝ (Fin d))}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : Monotone B) (hconv : ∀ k, Convex ℝ (B k))
    (hmeas : ∀ k, MeasurableSet (B k)) (hbdd : ∀ k, Bornology.IsBounded (B k))
    (h0 : 0 < volume (B 0)) {r : ℝ≥0∞} {n : ℕ} {a b : ℝ}
    (hBn : ∀ z ∈ B n, ‖z‖ ≤ b) :
    r * volume {x | x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a ∧
        ∃ k ≤ n, r * volume (B k) < ξ (x +ᵥ B k)} ≤
      ((2 * d).choose d : ℝ≥0∞) *
        ξ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let G : Set E := {x | x ∈ Metric.ball (0 : E) a ∧
    ∃ k ≤ n, r * volume (B k) < ξ (x +ᵥ B k)}
  let hω : E → Fin (n + 1) := fun x ↦
    if hx : ∃ k, k ≤ n ∧ r * volume (B k) < ξ (x +ᵥ B k) then
      ⟨Nat.find hx, Nat.lt_succ_of_le (Nat.find_spec hx).1⟩
    else 0
  have hhω : ∀ x ∈ G, r * volume (B (hω x)) < ξ (x +ᵥ B (hω x)) := by
    intro x hxG
    have hx : ∃ k, k ≤ n ∧ r * volume (B k) < ξ (x +ᵥ B k) := hxG.2
    have hval : (hω x).val = Nat.find hx := by
      simp [hω, hx]
    rw [hval]
    exact (Nat.find_spec hx).2
  have hBmono : Monotone (fun i : Fin (n + 1) ↦ B i) :=
    fun i j hij ↦ hmono (Fin.le_iff_val_le_val.mp hij)
  have hGbdd : Bornology.IsBounded G :=
    (Metric.isBounded_ball (x := (0 : E)) (r := a)).subset fun x hx ↦ hx.1
  obtain ⟨M, hMG, hMdisj, hMvol⟩ :=
    exists_finset_pairwiseDisjoint_volume_le_choose_mul_sum
      (B := fun i : Fin (n + 1) ↦ B i) hBmono (fun i ↦ hconv i) (fun i ↦ hbdd i) h0 hGbdd hω
  have hsub : (⋃ x ∈ M, x +ᵥ B (hω x)) ⊆ Metric.ball (0 : E) (a + b) := by
    intro y hy
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨x, hxM, hyx⟩ := hy
    have hxG : x ∈ G := hMG (Finset.mem_coe.mpr hxM)
    have hxnorm : ‖x‖ < a := by
      simpa [Metric.mem_ball, dist_zero_right] using hxG.1
    rw [Set.mem_vadd_set] at hyx
    obtain ⟨z, hz, rfl⟩ := hyx
    have hzn : z ∈ B n := hmono (Nat.le_of_lt_succ (hω x).isLt) hz
    have hznorm : ‖z‖ ≤ b := hBn z hzn
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖x +ᵥ z‖ = ‖x + z‖ := by rw [vadd_eq_add]
      _ ≤ ‖x‖ + ‖z‖ := norm_add_le x z
      _ < a + b := by linarith
  have hsum_eq : ∑ x ∈ M, ξ (x +ᵥ B (hω x)) = ξ (⋃ x ∈ M, x +ᵥ B (hω x)) := by
    refine (measure_biUnion_finset ?_ ?_).symm
    · exact hMdisj
    · intro x _
      exact (hmeas (hω x)).const_vadd x
  have hS_bound : r * (∑ x ∈ M, volume (B (hω x))) ≤
      ξ (Metric.ball (0 : E) (a + b)) := by
    rw [Finset.mul_sum]
    calc
      ∑ x ∈ M, r * volume (B (hω x))
          ≤ ∑ x ∈ M, ξ (x +ᵥ B (hω x)) := by
            refine Finset.sum_le_sum fun x hxM ↦ ?_
            exact (hhω x (hMG (Finset.mem_coe.mpr hxM))).le
      _ = ξ (⋃ x ∈ M, x +ᵥ B (hω x)) := hsum_eq
      _ ≤ ξ (Metric.ball (0 : E) (a + b)) := measure_mono hsub
  calc
    r * volume G ≤ r * (((2 * d).choose d : ℝ≥0∞) * ∑ x ∈ M, volume (B (hω x))) :=
      mul_le_mul_right hMvol r
    _ = ((2 * d).choose d : ℝ≥0∞) * (r * ∑ x ∈ M, volume (B (hω x))) := by ring
    _ ≤ ((2 * d).choose d : ℝ≥0∞) * ξ (Metric.ball (0 : E) (a + b)) :=
      mul_le_mul_right hS_bound ((2 * d).choose d : ℝ≥0∞)

/-- For a measurable stationary random measure with boundedly finite values and intensity `c`,
the event that the shifted measure on `B k` exceeds `r` times its volume for some `k ≤ n` has
probability controlled by `c` and the volumes of the balls. -/
private lemma fixed_n_integral_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξmeas : Measurable ξ) (hξbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hstat : ∀ s, IdentDistrib (fun ω ↦ (ξ ω).translate s) ξ P P)
    {c : ℝ≥0∞} (hc : P.bind ξ = c • volume)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : Monotone B) (hconv : ∀ k, Convex ℝ (B k))
    (hmeas : ∀ k, MeasurableSet (B k)) (hbdd : ∀ k, Bornology.IsBounded (B k))
    (h0 : 0 < volume (B 0)) {r : ℝ≥0∞} {n : ℕ} {a b : ℝ}
    (hBn : ∀ z ∈ B n, ‖z‖ ≤ b) :
    r * P {ω | ∃ k ≤ n, r * volume (B k) < ξ ω (B k)} *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) ≤
      ((2 * d).choose d : ℝ≥0∞) * (c * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b))) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let F : Set Ω := {ω | ∃ k ≤ n, r * volume (B k) < ξ ω (B k)}
  let G : Set (Ω × E) := {p | p.2 ∈ Metric.ball (0 : E) a ∧
    ∃ k ≤ n, r * volume (B k) < ξ p.1 (p.2 +ᵥ B k)}
  let κ : Kernel Ω E := ⟨ξ, hξmeas⟩
  have : IsSFiniteKernel κ :=
    Kernel.isSFiniteKernel_of_isBoundedlyFinite κ (fun ω ↦ hξbf ω)
  have hjoint : ∀ k, Measurable fun p : Ω × E ↦ ξ p.1 (p.2 +ᵥ B k) := by
    intro k
    simpa [κ] using measurable_apply_vadd_of_isSFiniteKernel κ (hmeas k)
  have hGmeas : MeasurableSet G := by
    have hball : MeasurableSet {p : Ω × E | p.2 ∈ Metric.ball (0 : E) a} :=
      measurableSet_ball.preimage measurable_snd
    have hunion : MeasurableSet {p : Ω × E |
        ∃ k ≤ n, r * volume (B k) < ξ p.1 (p.2 +ᵥ B k)} := by
      have hset : {p : Ω × E | ∃ k ≤ n, r * volume (B k) < ξ p.1 (p.2 +ᵥ B k)} =
          ⋃ k ∈ Finset.range (n + 1),
            {p : Ω × E | r * volume (B k) < ξ p.1 (p.2 +ᵥ B k)} := by
        ext p
        simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, hp⟩
          exact ⟨k, Nat.lt_succ_of_le hk, hp⟩
        · rintro ⟨k, hk, hp⟩
          exact ⟨k, Nat.le_of_lt_succ hk, hp⟩
      rw [hset]
      refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
      exact measurableSet_lt measurable_const (hjoint k)
    exact hball.inter hunion
  have hGsec_meas : Measurable fun ω ↦ volume (Prod.mk ω ⁻¹' G) :=
    measurable_measure_prodMk_left hGmeas
  have hGsec_eq : ∀ ω, volume (Prod.mk ω ⁻¹' G) =
      ∫⁻ x, G.indicator (1 : Ω × E → ℝ≥0∞) (ω, x) ∂volume := by
    intro ω
    have hsec : MeasurableSet (Prod.mk ω ⁻¹' G) := measurable_prodMk_left hGmeas
    rw [← lintegral_indicator_one hsec]
    refine lintegral_congr fun x ↦ ?_
    by_cases h : (ω, x) ∈ G <;> simp [Set.indicator, h]
  have hswapped :
      ∫⁻ ω, volume (Prod.mk ω ⁻¹' G) ∂P =
        ∫⁻ x, P {ω | (ω, x) ∈ G} ∂volume := by
    calc
      ∫⁻ ω, volume (Prod.mk ω ⁻¹' G) ∂P
          = ∫⁻ ω, ∫⁻ x, G.indicator (1 : Ω × E → ℝ≥0∞) (ω, x) ∂volume ∂P := by
            refine lintegral_congr fun ω ↦ hGsec_eq ω
      _ = ∫⁻ x, ∫⁻ ω, G.indicator (1 : Ω × E → ℝ≥0∞) (ω, x) ∂P ∂volume := by
            refine lintegral_lintegral_swap ?_
            exact (measurable_const.indicator hGmeas).aemeasurable
      _ = ∫⁻ x, P {ω | (ω, x) ∈ G} ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            have hsec : MeasurableSet {ω | (ω, x) ∈ G} :=
              hGmeas.preimage measurable_prodMk_right
            have hfun : (fun ω ↦ G.indicator (1 : Ω × E → ℝ≥0∞) (ω, x)) =
                ({ω | (ω, x) ∈ G}).indicator 1 := by
              funext ω
              by_cases h : (ω, x) ∈ G <;> simp [Set.indicator, h]
            rw [hfun, lintegral_indicator_one hsec]
  have hprob_eq : ∀ x ∈ Metric.ball (0 : E) a,
      P {ω | (ω, x) ∈ G} = P F := by
    intro x hx
    let A : Set (Measure E) := {ν | ∃ k ≤ n, r * volume (B k) < ν (B k)}
    have hAmeas : MeasurableSet A := by
      have hset : A = ⋃ k ∈ Finset.range (n + 1),
          {ν : Measure E | r * volume (B k) < ν (B k)} := by
        ext ν
        simp only [A, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨k, hk, hv⟩
          exact ⟨k, Nat.lt_succ_of_le hk, hv⟩
        · rintro ⟨k, hk, hv⟩
          exact ⟨k, Nat.le_of_lt_succ hk, hv⟩
      rw [hset]
      refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
      exact measurableSet_lt measurable_const (Measure.measurable_coe (hmeas k))
    have hpre : (fun ω ↦ (ξ ω).translate (-x)) ⁻¹' A = {ω | (ω, x) ∈ G} := by
      ext ω
      simp only [A, G, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, hk, hlt⟩
        refine ⟨hx, k, hk, ?_⟩
        rwa [translate_neg_apply_vadd (ξ ω) x (hmeas k)] at hlt
      · rintro ⟨-, k, hk, hlt⟩
        refine ⟨k, hk, ?_⟩
        rwa [translate_neg_apply_vadd (ξ ω) x (hmeas k)]
    have hstatx := (hstat (-x)).measure_mem_eq hAmeas
    calc
      P {ω | (ω, x) ∈ G} = P ((fun ω ↦ (ξ ω).translate (-x)) ⁻¹' A) := by rw [hpre]
      _ = P (ξ ⁻¹' A) := hstatx
      _ = P F := rfl
  have hvol_integral :
      ∫⁻ ω, volume (Prod.mk ω ⁻¹' G) ∂P =
        P F * volume (Metric.ball (0 : E) a) := by
    rw [hswapped]
    have hcongr : (fun x ↦ P {ω | (ω, x) ∈ G}) =
        (Metric.ball (0 : E) a).indicator (fun _ ↦ P F) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : E) a
      · simp [Set.indicator, hx, hprob_eq x hx]
      · have hx' : ¬ ‖x‖ < a := by
          simpa [Metric.mem_ball, dist_zero_right] using hx
        have hemp : {ω | (ω, x) ∈ G} = ∅ := by
          ext ω
          simp [G, hx']
        simp [Set.indicator, hx, hemp]
    rw [hcongr, lintegral_indicator measurableSet_ball, setLIntegral_const]
  have hpoint : ∀ ω, r * volume (Prod.mk ω ⁻¹' G) ≤
      ((2 * d).choose d : ℝ≥0∞) * ξ ω (Metric.ball (0 : E) (a + b)) := by
    intro ω
    simpa [G] using pathwise_packing_bound (ξ := ξ ω) hmono hconv hmeas hbdd h0 hBn
  have hint : ∫⁻ ω, r * volume (Prod.mk ω ⁻¹' G) ∂P ≤
      ∫⁻ ω, ((2 * d).choose d : ℝ≥0∞) *
        ξ ω (Metric.ball (0 : E) (a + b)) ∂P :=
    lintegral_mono hpoint
  have hRHS : ∫⁻ ω, ((2 * d).choose d : ℝ≥0∞) *
      ξ ω (Metric.ball (0 : E) (a + b)) ∂P =
      ((2 * d).choose d : ℝ≥0∞) *
        (c * volume (Metric.ball (0 : E) (a + b))) := by
    have hballmeas : Measurable fun ω ↦ ξ ω (Metric.ball (0 : E) (a + b)) :=
      (Measure.measurable_coe measurableSet_ball).comp hξmeas
    rw [lintegral_const_mul _ hballmeas]
    congr 1
    rw [← Measure.bind_apply measurableSet_ball hξmeas.aemeasurable, hc]
    simp [Measure.smul_apply]
  calc
    r * P F * volume (Metric.ball (0 : E) a)
        = r * (P F * volume (Metric.ball (0 : E) a)) := by ring
    _ = r * ∫⁻ ω, volume (Prod.mk ω ⁻¹' G) ∂P := by rw [hvol_integral]
    _ = ∫⁻ ω, r * volume (Prod.mk ω ⁻¹' G) ∂P := by
          rw [lintegral_const_mul _ hGsec_meas]
    _ ≤ ∫⁻ ω, ((2 * d).choose d : ℝ≥0∞) *
        ξ ω (Metric.ball (0 : E) (a + b)) ∂P := hint
    _ = ((2 * d).choose d : ℝ≥0∞) *
        (c * volume (Metric.ball (0 : E) (a + b))) := hRHS

/-- Cancelling the volume of the ball of radius `a` from an inequality with balls of radii `a`
and `a + b`. -/
private lemma mul_le_mul_volume_div {A B : ℝ≥0∞} {a b : ℝ} (ha : 0 < a)
    (h : A * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) ≤
      B * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b))) :
    A ≤ B * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b)) /
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)) := by
  have hVa0 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 ha).ne'
  have hVatop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a) ≠ ∞ :=
    measure_ball_lt_top.ne
  let Va := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)
  let Vab := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (a + b))
  have h' : Va⁻¹ * (A * Va) ≤ Va⁻¹ * (B * Vab) :=
    mul_le_mul_right h Va⁻¹
  have hA : Va⁻¹ * (A * Va) = A := by
    rw [← mul_assoc, mul_comm Va⁻¹ A]
    exact ENNReal.inv_mul_cancel_right hVa0 hVatop
  have hB : Va⁻¹ * (B * Vab) = B * (Vab / Va) := by
    rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm Va⁻¹ B, mul_assoc]
  calc
    A = Va⁻¹ * (A * Va) := hA.symm
    _ ≤ Va⁻¹ * (B * Vab) := h'
    _ = B * (Vab / Va) := hB

/-- Along the radii `m + 1`, the ratio of the volumes of the balls of radii `a + b` and `a`
tends to `1`. -/
private lemma tendsto_volume_ball_div_volume_ball {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun m : ℕ ↦
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + b)) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)))
      atTop (𝓝 1) := by
  have hreal : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1 + b) / ((m : ℝ) + 1)))
      atTop (𝓝 1) := by
    have hbdiv : Tendsto (fun m : ℕ ↦ b / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) b).comp
        (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h
    have hsum : Tendsto (fun m : ℕ ↦ (1 : ℝ) + b / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hbdiv)
    have heq : (fun m : ℕ ↦ (1 : ℝ) + b / ((m : ℝ) + 1)) =ᶠ[atTop]
        (fun m : ℕ ↦ (((m : ℝ) + 1 + b) / ((m : ℝ) + 1))) := by
      filter_upwards with m
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact Filter.Tendsto.congr' heq hsum
  have hpow : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1 + b) / ((m : ℝ) + 1)) ^ d)
      atTop (𝓝 1) := by
    simpa using hreal.pow d
  have hof : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((((m : ℝ) + 1 + b) / ((m : ℝ) + 1)) ^ d))
      atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal hpow
  have heq : (fun m : ℕ ↦ ENNReal.ofReal ((((m : ℝ) + 1 + b) / ((m : ℝ) + 1)) ^ d)) =ᶠ[atTop]
      (fun m : ℕ ↦ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + b)) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1))) := by
    filter_upwards with m
    rw [volume_ball_div_volume_ball (d := d) (by positivity : (0 : ℝ) < (m : ℝ) + 1) hb]
  exact Filter.Tendsto.congr' heq hof

/-- The fixed-`n` maximal inequality: for a measurable stationary random measure `ξ` with
boundedly finite values and intensity `c`, and for every `r`, the probability that
`ξ (B k) > r λ^d (B k)` for some `k ≤ n` is at most `c * (2d choose d)`. -/
private lemma fixed_n_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξmeas : Measurable ξ) (hξbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hstat : ∀ s, IdentDistrib (fun ω ↦ (ξ ω).translate s) ξ P P)
    {c : ℝ≥0∞} (hc : P.bind ξ = c • volume)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hmono : Monotone B) (hconv : ∀ k, Convex ℝ (B k))
    (hmeas : ∀ k, MeasurableSet (B k)) (hbdd : ∀ k, Bornology.IsBounded (B k))
    (h0 : 0 < volume (B 0)) {r : ℝ≥0∞} (n : ℕ) :
    r * P {ω | ∃ k ≤ n, r * volume (B k) < ξ ω (B k)} ≤
      ((2 * d).choose d : ℝ≥0∞) * c := by
  classical
  obtain ⟨b, hbpos, hBn⟩ := (hbdd n).exists_pos_norm_le
  have hb_bounds : ∀ m : ℕ, r * P {ω | ∃ k ≤ n, r * volume (B k) < ξ ω (B k)} ≤
      (((2 * d).choose d : ℝ≥0∞) * c) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + b)) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1))) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h := fixed_n_integral_bound (d := d) hξmeas hξbf hstat hc hmono hconv hmeas hbdd h0
      (r := r) (n := n) (a := (m : ℝ) + 1) (b := b) hBn
    have h' : r * P {ω | ∃ k ≤ n, r * volume (B k) < ξ ω (B k)} *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1)) ≤
        (((2 * d).choose d : ℝ≥0∞) * c) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + b)) := by
      simpa only [mul_assoc] using h
    exact mul_le_mul_volume_div hm h'
  have hlim := tendsto_volume_ball_div_volume_ball (d := d) hbpos.le
  have hlim_mul : Tendsto (fun m : ℕ ↦ (((2 * d).choose d : ℝ≥0∞) * c) *
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + b)) /
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1))))
      atTop (𝓝 (((2 * d).choose d : ℝ≥0∞) * c)) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inl (one_ne_zero : (1 : ℝ≥0∞) ≠ 0))
  exact ge_of_tendsto hlim_mul (Eventually.of_forall hb_bounds)

/-- [kallenberg2021], Lemma 25.16: the maximal inequality for a stationary random measure on
`ℝ^d`. -/
theorem mul_measure_lt_iSup_div_volume_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    (hξ : IsStationaryRandomMeasure ξ P) {c : ℝ≥0∞} (hc : P.bind ξ = c • volume)
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hmono : Monotone B)
    (hconv : ∀ k, Convex ℝ (B k)) (hmeas : ∀ k, MeasurableSet (B k))
    (hbdd : ∀ k, Bornology.IsBounded (B k)) (h0 : 0 < volume (B 0)) (r : ℝ≥0∞) :
    r * P {ω | r < ⨆ k, ξ ω (B k) / volume (B k)} ≤ c * (2 * d).choose d := by
  by_cases hr0 : r = 0
  · subst r
    simp
  by_cases hrtop : r = ∞
  · subst r
    have hempty : {ω | (∞ : ℝ≥0∞) < ⨆ k, ξ ω (B k) / volume (B k)} = ∅ := by
      ext ω
      simp
    rw [hempty, measure_empty, mul_zero]
    exact zero_le
  by_cases hctop : c = ∞
  · subst c
    have hκpos : 0 < (2 * d).choose d := Nat.choose_pos (by omega)
    have hκne : ((2 * d).choose d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hκpos.ne'
    rw [ENNReal.top_mul hκne]
    exact le_top
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let ξ' : Ω → Measure E := fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure E)
  have hξ'meas : Measurable ξ' := by
    have hcomp : Measurable (fun ω ↦ ((ξ ω).boundedlyFiniteVersion : Measure E)) :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp
        (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable)
    simpa [ξ'] using hcomp
  have hξ'bf : ∀ ω, (ξ' ω).IsBoundedlyFinite := fun ω ↦ inferInstance
  have hξ'ae : ξ' =ᵐ[P] ξ := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    simpa [ξ'] using Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  have hξ'ξ : IdentDistrib ξ' ξ P P :=
    IdentDistrib.of_ae_eq hξ'meas.aemeasurable hξ'ae
  have hξξ' : IdentDistrib ξ ξ' P P := hξ'ξ.symm
  have hstat' : ∀ s : E, IdentDistrib (fun ω ↦ (ξ' ω).translate s) ξ' P P := by
    intro s
    have hTmeas : Measurable (fun μ : Measure E ↦ μ.translate s) :=
      Measure.measurable_map (fun x : E ↦ x + s) (measurable_add_const s)
    exact ((hξ'ξ.comp hTmeas).trans (hξ.identDistrib_translate s)).trans hξξ'
  have hc' : P.bind ξ' = c • volume := by
    rw [Measure.bind_congr_right hξ'ae]
    exact hc
  have hval_ae : ∀ᵐ ω ∂P, ∀ k, ξ' ω (B k) = ξ ω (B k) := by
    filter_upwards [hξ'ae] with ω hω
    intro k
    rw [hω]
  have hevent_eq : {ω | r < ⨆ k, ξ' ω (B k) / volume (B k)} =ᵐ[P]
      {ω | r < ⨆ k, ξ ω (B k) / volume (B k)} := by
    filter_upwards [hval_ae] with ω hω
    rw [show (⨆ k, ξ' ω (B k) / volume (B k)) =
        (⨆ k, ξ ω (B k) / volume (B k)) by
      exact iSup_congr fun k ↦ by rw [hω k]]
  have hPevent : P {ω | r < ⨆ k, ξ ω (B k) / volume (B k)} =
      P {ω | r < ⨆ k, ξ' ω (B k) / volume (B k)} :=
    (measure_congr hevent_eq).symm
  rw [hPevent]
  let F : ℕ → Set Ω := fun n ↦ {ω | ∃ k ≤ n, r * volume (B k) < ξ' ω (B k)}
  have hvpos : ∀ k, 0 < volume (B k) := fun k ↦
    h0.trans_le (measure_mono (hmono (Nat.zero_le k)))
  have hvne : ∀ k, volume (B k) ≠ 0 := fun k ↦ (hvpos k).ne'
  have hvtop : ∀ k, volume (B k) ≠ ∞ := fun k ↦ (hbdd k).measure_lt_top.ne
  have hevent_iUnion : {ω | r < ⨆ k, ξ' ω (B k) / volume (B k)} = ⋃ n : ℕ, F n := by
    ext ω
    simp only [F, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
      refine ⟨k, k, le_rfl, ?_⟩
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl (hvne k)) (Or.inl (hvtop k))).mp hk
    · rintro ⟨n, k, hkn, hlt⟩
      have hdiv : r < ξ' ω (B k) / volume (B k) :=
        (ENNReal.lt_div_iff_mul_lt (Or.inl (hvne k)) (Or.inl (hvtop k))).mpr hlt
      exact hdiv.trans_le (le_iSup (fun k ↦ ξ' ω (B k) / volume (B k)) k)
  have hFmono : Monotone F := by
    intro m n hmn ω hω
    obtain ⟨k, hkm, hlt⟩ := hω
    exact ⟨k, hkm.trans hmn, hlt⟩
  have hP_iSup : P {ω | r < ⨆ k, ξ' ω (B k) / volume (B k)} = ⨆ n, P (F n) := by
    rw [hevent_iUnion]
    exact hFmono.measure_iUnion
  calc
    r * P {ω | r < ⨆ k, ξ' ω (B k) / volume (B k)}
        = r * ⨆ n, P (F n) := by rw [hP_iSup]
    _ = ⨆ n, r * P (F n) := by rw [ENNReal.mul_iSup]
    _ ≤ ((2 * d).choose d : ℝ≥0∞) * c := by
          refine iSup_le fun n ↦ ?_
          simpa [F] using fixed_n_bound (d := d) hξ'meas hξ'bf hstat' hc' hmono hconv hmeas hbdd h0
            (r := r) n
    _ = c * (2 * d).choose d := by rw [mul_comm]

end Kallenberg.Internal.ErgodicTheory
