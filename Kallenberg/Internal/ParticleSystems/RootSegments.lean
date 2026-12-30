/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.BrownianCuts
-- `import all` for the private `measurable_inc`, `measurable_stop`
import all Kallenberg.Internal.ParticleSystems.BrownianCuts
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Composition of Brownian trunk kernels

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.ParticleSystems.MotionInputs Kallenberg.Internal.ParticleSystems.BrownianCuts

namespace Kallenberg.Internal.ParticleSystems.RootSegments

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure E
local notation "Z" => ℝ → M
local notation "C₀" => C(ℝ≥0, E)

local instance rootSegmentsIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The deterministic trajectory on `[b, s)`, with positions given by the path `w` started at `x`.
-/
noncomputable def pre (b s : ℝ) (x : E) (w : C₀) : Z :=
  fun u => if b ≤ u ∧ u < s then Measure.dirac (x + w (u - b).toNNReal) else 0

/-- The law of a Brownian branch that starts at `x`, lives on `[b, s)`, and is followed by a
cluster distributed according to `G` at its terminal position. -/
noncomputable def J (b s : ℝ) (G : E → Measure Z) (x : E) : Measure Z :=
  (β d).bind fun w => (G (x + w (s - b).toNNReal)).map (pre b s x w + ·)

/-- The law of a non-branching Brownian trajectory on `[b, t]` started at `x`. -/
noncomputable def N (b t : ℝ) (x : E) : Measure Z :=
  (β d).map fun w u =>
    if b ≤ u ∧ u ≤ t then Measure.dirac (x + w (u - b).toNNReal) else 0

/-- The survival probability weight `(1 + t - b)⁻¹` as an extended nonnegative real. -/
noncomputable def p (t b : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + t - b)⁻¹)

/-- The exponential weight `exp (-2 (s - b))` as an extended nonnegative real. -/
noncomputable def e (b s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * (s - b)))

private lemma toNNReal_add_sub {b s r : ℝ} (hb : b ≤ s) (hs : s ≤ r) :
    (s - b).toNNReal + (r - s).toNNReal = (r - b).toNNReal := by
  rw [← NNReal.coe_inj]
  simp only [NNReal.coe_add]
  rw [Real.coe_toNNReal _ (sub_nonneg.2 hb), Real.coe_toNNReal _ (sub_nonneg.2 hs),
    Real.coe_toNNReal _ (sub_nonneg.2 (hb.trans hs))]
  ring

private lemma toNNReal_sub_le_sub {b r s : ℝ} (hr : r ≤ s) :
    (r - b).toNNReal ≤ (s - b).toNNReal :=
  Real.toNNReal_le_toNNReal (sub_le_sub_right hr b)

private noncomputable def trajN (b t : ℝ) (x : E) (w : C₀) : Z :=
  fun u => if b ≤ u ∧ u ≤ t then Measure.dirac (x + w (u - b).toNNReal) else 0

private lemma pre_stop {b s : ℝ} (x : E) (w : C₀) :
    pre b s x (stop (s - b).toNNReal w) = pre b s x w := by
  funext r
  simp only [pre]
  by_cases hr : b ≤ r ∧ r < s
  · have hle : (r - b).toNNReal ≤ (s - b).toNNReal := toNNReal_sub_le_sub hr.2.le
    have hmin : min ((r - b).toNNReal) ((s - b).toNNReal) = (r - b).toNNReal := min_eq_left hle
    rw [ite_eq_left hr, ite_eq_left hr]
    simp [stop, hmin]
  · rw [ite_eq_right hr, ite_eq_right hr]

private lemma pre_split {b s u : ℝ} (h : b ≤ s) (k : s ≤ u) (x : E) (W : C₀) :
    pre b s x (stop (s - b).toNNReal W) +
      pre s u (x + W (s - b).toNNReal) (inc (s - b).toNNReal W) =
      pre b u x W := by
  funext r
  simp only [Pi.add_apply, pre]
  by_cases hrb : b ≤ r
  · by_cases hrs : r < s
    · have hru : r < u := lt_of_lt_of_le hrs k
      have hcond1 : b ≤ r ∧ r < s := ⟨hrb, hrs⟩
      have hcond2 : ¬ (s ≤ r ∧ r < u) := by
        rintro ⟨hsr, _⟩
        linarith
      have hcond3 : b ≤ r ∧ r < u := ⟨hrb, hru⟩
      have hle : (r - b).toNNReal ≤ (s - b).toNNReal := toNNReal_sub_le_sub hrs.le
      have hmin : min ((r - b).toNNReal) ((s - b).toNNReal) = (r - b).toNNReal := min_eq_left hle
      rw [ite_eq_left hcond1, ite_eq_right hcond2, ite_eq_left hcond3]
      simp [stop, hmin]
    · have hsr : s ≤ r := le_of_not_gt hrs
      by_cases hru : r < u
      · have hcond1 : ¬ (b ≤ r ∧ r < s) := by
          rintro ⟨_, hlt⟩
          linarith
        have hcond2 : s ≤ r ∧ r < u := ⟨hsr, hru⟩
        have hcond3 : b ≤ r ∧ r < u := ⟨hrb, hru⟩
        have hsum : (s - b).toNNReal + (r - s).toNNReal = (r - b).toNNReal :=
          toNNReal_add_sub h hsr
        have hinc : (inc (s - b).toNNReal W) ((r - s).toNNReal) =
            W ((s - b).toNNReal + (r - s).toNNReal) - W (s - b).toNNReal := rfl
        rw [ite_eq_right hcond1, ite_eq_left hcond2, ite_eq_left hcond3, zero_add, hinc, hsum]
        congr 1
        abel
      · have hcond1 : ¬ (b ≤ r ∧ r < s) := by
          rintro ⟨_, hlt⟩
          linarith
        have hcond2 : ¬ (s ≤ r ∧ r < u) := by
          rintro ⟨_, hlt⟩
          linarith
        have hcond3 : ¬ (b ≤ r ∧ r < u) := by
          rintro ⟨_, hlt⟩
          linarith
        rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3]
        simp
  · have hcond1 : ¬ (b ≤ r ∧ r < s) := fun h => hrb h.1
    have hcond2 : ¬ (s ≤ r ∧ r < u) := by
      rintro ⟨hsr, _⟩
      exact hrb (le_trans h hsr)
    have hcond3 : ¬ (b ≤ r ∧ r < u) := fun h => hrb h.1
    rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3]
    simp

private lemma N_split {b s u : ℝ} (h : b ≤ s) (k : s ≤ u) (x : E) (W : C₀) :
    pre b s x (stop (s - b).toNNReal W) +
      trajN s u (x + W (s - b).toNNReal) (inc (s - b).toNNReal W) =
      trajN b u x W := by
  funext r
  simp only [Pi.add_apply, pre, trajN]
  by_cases hrb : b ≤ r
  · by_cases hrs : r < s
    · have hru : r ≤ u := (lt_of_lt_of_le hrs k).le
      have hcond1 : b ≤ r ∧ r < s := ⟨hrb, hrs⟩
      have hcond2 : ¬ (s ≤ r ∧ r ≤ u) := by
        rintro ⟨hsr, _⟩
        linarith
      have hcond3 : b ≤ r ∧ r ≤ u := ⟨hrb, hru⟩
      have hle : (r - b).toNNReal ≤ (s - b).toNNReal := toNNReal_sub_le_sub hrs.le
      have hmin : min ((r - b).toNNReal) ((s - b).toNNReal) = (r - b).toNNReal := min_eq_left hle
      rw [ite_eq_left hcond1, ite_eq_right hcond2, ite_eq_left hcond3]
      simp [stop, hmin]
    · have hsr : s ≤ r := le_of_not_gt hrs
      by_cases hru : r ≤ u
      · have hcond1 : ¬ (b ≤ r ∧ r < s) := by
          rintro ⟨_, hlt⟩
          linarith
        have hcond2 : s ≤ r ∧ r ≤ u := ⟨hsr, hru⟩
        have hcond3 : b ≤ r ∧ r ≤ u := ⟨hrb, hru⟩
        have hsum : (s - b).toNNReal + (r - s).toNNReal = (r - b).toNNReal :=
          toNNReal_add_sub h hsr
        have hinc : (inc (s - b).toNNReal W) ((r - s).toNNReal) =
            W ((s - b).toNNReal + (r - s).toNNReal) - W (s - b).toNNReal := rfl
        rw [ite_eq_right hcond1, ite_eq_left hcond2, ite_eq_left hcond3, zero_add, hinc, hsum]
        congr 1
        abel
      · have hcond1 : ¬ (b ≤ r ∧ r < s) := by
          rintro ⟨_, hlt⟩
          linarith
        have hcond2 : ¬ (s ≤ r ∧ r ≤ u) := by
          rintro ⟨_, hle⟩
          linarith
        have hcond3 : ¬ (b ≤ r ∧ r ≤ u) := by
          rintro ⟨_, hle⟩
          linarith
        rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3]
        simp
  · have hcond1 : ¬ (b ≤ r ∧ r < s) := fun h => hrb h.1
    have hcond2 : ¬ (s ≤ r ∧ r ≤ u) := by
      rintro ⟨hsr, _⟩
      exact hrb (le_trans h hsr)
    have hcond3 : ¬ (b ≤ r ∧ r ≤ u) := fun h => hrb h.1
    rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3]
    simp

private lemma measurable_dirac_ite {α : Type*} [MeasurableSpace α] {B : Set E}
    (hB : MeasurableSet B) {c : α → Prop} [DecidablePred c] (hc : MeasurableSet {p | c p})
    {y : α → E} (hy : Measurable y) :
    Measurable (fun p : α => ((if c p then Measure.dirac (y p) else 0 : Measure E) B)) := by
  have h : Measurable (fun p : α => (if c p then Measure.dirac (y p) else (0 : Measure E))) :=
    Measurable.ite hc (Measure.measurable_dirac.comp hy) measurable_const
  exact (Measure.measurable_coe hB).comp h

private lemma measurable_add_eval_shift (u : ℝ) :
    Measurable (fun p : ℝ × ℝ × E × C₀ =>
      p.2.2.1 + p.2.2.2 (u - p.1).toNNReal) := by
  have h1 : Measurable (fun p : ℝ × ℝ × E × C₀ => p.2.2.1) := by fun_prop
  have ha : Measurable (fun p : ℝ × ℝ × E × C₀ => (u - p.1).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (by fun_prop)
  have hw : Measurable (fun p : ℝ × ℝ × E × C₀ => p.2.2.2) := by fun_prop
  have h2 : Measurable (fun p : ℝ × ℝ × E × C₀ => p.2.2.2 (u - p.1).toNNReal) :=
    ContinuousEval.continuous_eval.measurable.comp (hw.prodMk ha)
  exact h1.add h2

private lemma measurable_pre :
    Measurable (fun p : ℝ × ℝ × E × C₀ => pre p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine measurable_pi_iff.2 fun u => ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  classical
  have hb : Measurable (fun p : ℝ × ℝ × E × C₀ => p.1) := measurable_fst
  have hs : Measurable (fun p : ℝ × ℝ × E × C₀ => p.2.1) := measurable_fst.comp measurable_snd
  have hcond : MeasurableSet {p : ℝ × ℝ × E × C₀ | p.1 ≤ u ∧ u < p.2.1} :=
    (measurableSet_le hb measurable_const).inter (measurableSet_lt measurable_const hs)
  exact measurable_dirac_ite hB hcond (measurable_add_eval_shift u)

private lemma measurable_trajN :
    Measurable (fun p : ℝ × ℝ × E × C₀ => trajN p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  refine measurable_pi_iff.2 fun u => ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  classical
  have hb : Measurable (fun p : ℝ × ℝ × E × C₀ => p.1) := measurable_fst
  have hs : Measurable (fun p : ℝ × ℝ × E × C₀ => p.2.1) := measurable_fst.comp measurable_snd
  have hcond : MeasurableSet {p : ℝ × ℝ × E × C₀ | p.1 ≤ u ∧ u ≤ p.2.1} :=
    (measurableSet_le hb measurable_const).inter (measurableSet_le measurable_const hs)
  exact measurable_dirac_ite hB hcond (measurable_add_eval_shift u)

private lemma measurable_pre_fixed (b s : ℝ) (x : E) :
    Measurable (pre b s x) := by
  have hm : Measurable (fun w : C₀ => (b, (s, (x, w)))) := by fun_prop
  exact measurable_pre.comp hm

private lemma measurable_pre_joint :
    Measurable (fun q : (ℝ × ℝ × E) × C₀ => pre q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hm : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
      (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) := by fun_prop
  exact measurable_pre.comp hm

private lemma measurable_pre_xw (b s : ℝ) :
    Measurable (fun q : E × C₀ => pre b s q.1 q.2) := by
  have hm : Measurable (fun q : E × C₀ => (b, (s, (q.1, q.2)))) := by fun_prop
  exact measurable_pre.comp hm

private lemma measurable_trajN_fixed (b t : ℝ) (x : E) :
    Measurable (trajN b t x) := by
  have hm : Measurable (fun w : C₀ => (b, (t, (x, w)))) := by fun_prop
  exact measurable_trajN.comp hm

private lemma measurable_trajN_joint :
    Measurable (fun q : (ℝ × ℝ × E) × C₀ => trajN q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hm : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
      (q.1.1, (q.1.2.1, (q.1.2.2, q.2)))) := by fun_prop
  exact measurable_trajN.comp hm

private lemma N_eq_map_trajN (b t : ℝ) (x : E) :
    N b t x = (β d).map (trajN b t x) := by
  rfl

/-- The curve `(b, t, x) ↦ N b t x` is measurable. -/
theorem mn : Measurable (fun z : ℝ × ℝ × E => N z.1 z.2.1 z.2.2) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hN : (fun z : ℝ × ℝ × E => N z.1 z.2.1 z.2.2 S) =
      fun z => ∫⁻ w, S.indicator (fun _ => (1 : ℝ≥0∞)) (trajN z.1 z.2.1 z.2.2 w) ∂(β d) := by
    funext z
    have hf : Measurable (trajN z.1 z.2.1 z.2.2) := measurable_trajN_fixed z.1 z.2.1 z.2.2
    rw [N_eq_map_trajN, Measure.map_apply hf hS]
    rw [← lintegral_indicator_one (hf hS)]
    apply lintegral_congr
    intro w
    by_cases hmem : trajN z.1 z.2.1 z.2.2 w ∈ S <;> simp [hmem]
  rw [hN]
  have hmeasF : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (trajN q.1.1 q.1.2.1 q.1.2.2 q.2)) :=
    (measurable_const.indicator hS).comp measurable_trajN_joint
  exact hmeasF.lintegral_prod_right'

private lemma measurable_add_Z : Measurable (fun p : Z × Z => p.1 + p.2) := by
  refine measurable_pi_iff.2 fun u => ?_
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h1 : Measurable (fun p : Z × Z => p.1 u B) :=
    (Measure.measurable_coe hB).comp ((measurable_pi_apply u).comp measurable_fst)
  have h2 : Measurable (fun p : Z × Z => p.2 u B) :=
    (Measure.measurable_coe hB).comp ((measurable_pi_apply u).comp measurable_snd)
  have heq : (fun p : Z × Z => (p.1 + p.2) u B) =
      fun p : Z × Z => p.1 u B + p.2 u B := by
    funext p
    change (p.1 u + p.2 u) B = p.1 u B + p.2 u B
    rw [Measure.coe_add, Pi.add_apply]
  rw [heq]
  exact h1.add h2

private lemma measurable_map_kernel {α : Type*} [MeasurableSpace α]
    (κ : Kernel α Z) [IsFiniteKernel κ]
    (f : α → Z → Z) (hf : Measurable fun q : α × Z => f q.1 q.2) :
    Measurable (fun a => (κ a).map (f a)) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hF : Measurable (fun q : α × Z =>
      S.indicator (fun _ => (1 : ℝ≥0∞)) (f q.1 q.2)) :=
    (measurable_const.indicator hS).comp hf
  have hInt : Measurable (fun a : α =>
      ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (f a z) ∂κ a) :=
    hF.lintegral_kernel_prod_right' (κ := κ)
  have hEq : (fun a : α => (κ a).map (f a) S) =
      fun a => ∫⁻ z, S.indicator (fun _ => (1 : ℝ≥0∞)) (f a z) ∂κ a := by
    funext a
    have hfa : Measurable (f a) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hfa hS, ← lintegral_indicator_one (hfa hS)]
    apply lintegral_congr
    intro z
    by_cases hmem : f a z ∈ S <;> simp [hmem]
  rw [hEq]
  exact hInt

/-- The curve `z ↦ J z.1 z.2.1 (G (z.2.1, ·)) z.2.2` is measurable. -/
theorem mj (G : Kernel (ℝ × E) Z) [IsFiniteKernel G] :
    Measurable (fun z : ℝ × ℝ × E => J z.1 z.2.1 (fun y => G (z.2.1,y)) z.2.2) := by
  have hκGval : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
      (q.1.2.1, q.1.2.2 + q.2 ((q.1.2.1 - q.1.1).toNNReal))) := by
    have hs : Measurable (fun q : (ℝ × ℝ × E) × C₀ => q.1.2.1) := by fun_prop
    have hx : Measurable (fun q : (ℝ × ℝ × E) × C₀ => q.1.2.2) := by fun_prop
    have hsub : Measurable (fun q : (ℝ × ℝ × E) × C₀ => q.1.2.1 - q.1.1) := by fun_prop
    have hdiff : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
        (q.1.2.1 - q.1.1).toNNReal) :=
      continuous_real_toNNReal.measurable.comp hsub
    have hw : Measurable (fun q : (ℝ × ℝ × E) × C₀ => q.2) := measurable_snd
    have heval : Measurable (fun q : (ℝ × ℝ × E) × C₀ =>
        q.2 ((q.1.2.1 - q.1.1).toNNReal)) :=
      ContinuousEval.continuous_eval.measurable.comp (hw.prodMk hdiff)
    exact hs.prodMk (hx.add heval)
  let κG : Kernel ((ℝ × ℝ × E) × C₀) Z :=
    ⟨fun q => G (q.1.2.1, q.1.2.2 + q.2 ((q.1.2.1 - q.1.1).toNNReal)),
      G.measurable.comp hκGval⟩
  have hκG : IsFiniteKernel κG :=
    ⟨G.bound, G.bound_lt_top, fun q => G.measure_le_bound _ _⟩
  let f : ((ℝ × ℝ × E) × C₀) → Z → Z :=
    fun q z => pre q.1.1 q.1.2.1 q.1.2.2 q.2 + z
  have hf : Measurable (fun qz : ((ℝ × ℝ × E) × C₀) × Z => f qz.1 qz.2) := by
    have hpre' : Measurable (fun qz : ((ℝ × ℝ × E) × C₀) × Z =>
        pre qz.1.1.1 qz.1.1.2.1 qz.1.1.2.2 qz.1.2) :=
      measurable_pre_joint.comp measurable_fst
    have hz : Measurable (fun qz : ((ℝ × ℝ × E) × C₀) × Z => qz.2) := measurable_snd
    change Measurable (fun qz : ((ℝ × ℝ × E) × C₀) × Z =>
      pre qz.1.1.1 qz.1.1.2.1 qz.1.1.2.2 qz.1.2 + qz.2)
    exact measurable_add_Z.comp (hpre'.prodMk hz)
  let H : (ℝ × ℝ × E) × C₀ → Measure Z := fun q => (κG q).map (f q)
  have hH : Measurable H := measurable_map_kernel κG f hf
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hEq : (fun z : ℝ × ℝ × E => (J z.1 z.2.1 (fun y => G (z.2.1, y)) z.2.2) S) =
      fun z => ∫⁻ w, H (z, w) S ∂(β d) := by
    funext z
    have hw : Measurable (fun w : C₀ => H (z, w)) :=
      hH.comp (measurable_const.prodMk measurable_id)
    have hJ : J z.1 z.2.1 (fun y => G (z.2.1, y)) z.2.2 =
        (β d).bind (fun w => H (z, w)) := by
      simp only [J, H, κG, f]
      rfl
    rw [hJ, Measure.bind_apply hS hw.aemeasurable]
  rw [hEq]
  exact ((Measure.measurable_coe hS).comp hH).lintegral_prod_right'

local instance rootSegmentsMeasurableAdd₂Z : MeasurableAdd₂ Z :=
  ⟨measurable_add_Z⟩

local instance rootSegmentsMeasurableAddZ : MeasurableAdd Z where
  measurable_const_add c :=
    measurable_add_Z.comp ((measurable_const (a := c)).prodMk measurable_id)
  measurable_add_const c :=
    measurable_add_Z.comp (measurable_id.prodMk (measurable_const (a := c)))

private lemma measurable_N_fixed (s u : ℝ) : Measurable (N (d := d) s u) := by
  have hm : Measurable (fun y : E => (s, (u, y))) := by fun_prop
  exact (mn (d := d)).comp hm

private lemma measurable_J_fixed (G : Kernel E Z) [IsFiniteKernel G] (b s : ℝ) :
    Measurable (J b s G) := by
  let G' : Kernel (ℝ × E) Z := ⟨fun p => G p.2, G.measurable.comp measurable_snd⟩
  have hG' : IsFiniteKernel G' :=
    ⟨G.bound, G.bound_lt_top, fun p => G.measure_le_bound p.2 Set.univ⟩
  have h := mj (d := d) G'
  have hm : Measurable (fun y : E => (b, (s, y))) := by fun_prop
  have hcomp := h.comp hm
  have hEq : (fun y : E => J b s (⇑G) y) =
      (fun z : ℝ × ℝ × E => J z.1 z.2.1 (fun y => G' (z.2.1, y)) z.2.2) ∘
        fun y : E => (b, (s, y)) := by
    funext y
    simp [G']
  rw [show J b s (⇑G) = fun y : E => J b s (⇑G) y from rfl, hEq]
  exact hcomp

private lemma J_univ_le (G : Kernel E Z) [IsFiniteKernel G] (b s : ℝ) (x : E) :
    J b s G x Set.univ ≤ G.bound := by
  have hpos : Measurable (fun w : C₀ => x + w (s - b).toNNReal) :=
    measurable_const.add (ContinuousMap.measurable_eval (s - b).toNNReal)
  let κ : Kernel C₀ Z := ⟨fun w => G (x + w (s - b).toNNReal), G.measurable.comp hpos⟩
  have hκ : IsFiniteKernel κ :=
    ⟨G.bound, G.bound_lt_top, fun w => G.measure_le_bound _ Set.univ⟩
  let f : C₀ → Z → Z := fun w z => pre b s x w + z
  have hf : Measurable (fun q : C₀ × Z => f q.1 q.2) := by
    have hp : Measurable (fun q : C₀ × Z => pre b s x q.1) :=
      (measurable_pre_fixed b s x).comp measurable_fst
    have hz : Measurable (fun q : C₀ × Z => q.2) := measurable_snd
    change Measurable (fun q : C₀ × Z => pre b s x q.1 + q.2)
    exact hp.add hz
  have hH : Measurable (fun w : C₀ => (κ w).map (f w)) := measurable_map_kernel κ f hf
  change (β d).bind (fun w : C₀ => (κ w).map (f w)) Set.univ ≤ G.bound
  rw [Measure.bind_apply MeasurableSet.univ hH.aemeasurable]
  calc ∫⁻ w, (κ w).map (f w) Set.univ ∂(β d)
      ≤ ∫⁻ _w, G.bound ∂(β d) := by
        refine lintegral_mono fun w => ?_
        have hgf : Measurable (f w) := by
          change Measurable (fun z : Z => pre b s x w + z)
          exact measurable_add_Z.comp
            ((measurable_const (a := pre b s x w)).prodMk measurable_id)
        rw [Measure.map_apply hgf MeasurableSet.univ]
        simp only [Set.preimage_univ]
        exact G.measure_le_bound _ Set.univ
    _ = G.bound := by simp

private lemma N_univ_le (s u : ℝ) (x : E) : N s u x Set.univ ≤ 1 := by
  rw [N_eq_map_trajN, Measure.map_apply (measurable_trajN_fixed s u x) MeasurableSet.univ]
  simp

private lemma measurable_J_integrand {b s : ℝ} (x : E) (H : E → Measure Z)
    (hH : Measurable H)
    (hHfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, H y Set.univ ≤ C) :
    Measurable (fun w : C₀ => (H (x + w (s - b).toNNReal)).map (pre b s x w + ·)) := by
  obtain ⟨C, hC, hbound⟩ := hHfin
  have hpos : Measurable (fun w : C₀ => x + w (s - b).toNNReal) :=
    measurable_const.add (ContinuousMap.measurable_eval (s - b).toNNReal)
  let κ : Kernel C₀ Z := ⟨fun w => H (x + w (s - b).toNNReal), hH.comp hpos⟩
  have hκ : IsFiniteKernel κ := ⟨C, hC, fun w => hbound _⟩
  let f : C₀ → Z → Z := fun w z => pre b s x w + z
  have hf : Measurable (fun q : C₀ × Z => f q.1 q.2) := by
    have hp : Measurable (fun q : C₀ × Z => pre b s x q.1) :=
      (measurable_pre_fixed b s x).comp measurable_fst
    have hz : Measurable (fun q : C₀ × Z => q.2) := measurable_snd
    change Measurable (fun q : C₀ × Z => pre b s x q.1 + q.2)
    exact hp.add hz
  exact measurable_map_kernel κ f hf

private lemma J_eq_bind_stop {b s : ℝ} (x : E) (H : E → Measure Z)
    (hH : Measurable H)
    (hHfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, H y Set.univ ≤ C) :
    J b s H x = ((β d).map (stop (s - b).toNNReal)).bind
      (fun w₁ => (H (x + w₁ (s - b).toNNReal)).map (pre b s x w₁ + ·)) := by
  let a : ℝ≥0 := (s - b).toNNReal
  let Φ : C₀ → Measure Z := fun w => (H (x + w a)).map (pre b s x w + ·)
  have hΦ : Measurable Φ := measurable_J_integrand (b := b) (s := s) x H hH hHfin
  have hEq : (fun w : C₀ => (H (x + w a)).map (pre b s x w + ·)) =
      fun w => Φ (stop a w) := by
    funext w
    simp only [Φ]
    have hstop_a : stop a w a = w a := by simp [stop]
    have hpre : pre b s x (stop a w) = pre b s x w := pre_stop x w
    rw [hstop_a, hpre]
  rw [J]
  change (β d).bind (fun w : C₀ => (H (x + w a)).map (pre b s x w + ·)) = _
  conv_lhs => rw [hEq]
  exact (Measure.bind_map (measurable_stop (d := d) a).aemeasurable hΦ.aemeasurable).symm

private lemma prod_map_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {h : α → β → γ} (hh : Measurable fun q : α × β => h q.1 q.2) :
    (μ.prod ν).map (fun q : α × β => h q.1 q.2) = μ.bind fun a => ν.map (h a) := by
  rw [Measure.prod_eq_of_sfinite]
  rw [Measure.map_bind Measurable.map_prodMk_left.aemeasurable hh.aemeasurable]
  congr 1
  funext a
  rw [Measure.map_map hh (measurable_prodMk_left (x := a))]
  rfl

private lemma prod_bind_apply {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α → β → Measure γ} (hF : Measurable fun q : α × β => F q.1 q.2) :
    (μ.prod ν).bind (fun q : α × β => F q.1 q.2) =
      μ.bind fun a => ν.bind fun b => F a b := by
  rw [Measure.prod_eq_of_sfinite]
  rw [Measure.bind_bind Measurable.map_prodMk_left.aemeasurable hF.aemeasurable]
  congr 1
  funext a
  rw [Measure.bind_map (measurable_prodMk_left (x := a)).aemeasurable hF.aemeasurable]

private lemma map_J_eq_bind (G : Kernel E Z) [IsFiniteKernel G] {b s u : ℝ} (x : E) (w₁ : C₀) :
    (J s u G (x + w₁ (s - b).toNNReal)).map (pre b s x w₁ + ·) =
      (β d).bind (fun w' =>
        (G (x + w₁ (s - b).toNNReal + w' (u - s).toNNReal)).map
          (fun z => pre b s x w₁ + (pre s u (x + w₁ (s - b).toNNReal) w' + z))) := by
  let y : E := x + w₁ (s - b).toNNReal
  let g : Z → Z := fun z => pre b s x w₁ + z
  have hg : Measurable g :=
    measurable_add_Z.comp ((measurable_const (a := pre b s x w₁)).prodMk measurable_id)
  have hF : Measurable (fun w' : C₀ =>
      (G (y + w' (u - s).toNNReal)).map (pre s u y w' + ·)) :=
    measurable_J_integrand (b := s) (s := u) y (⇑G) G.measurable
      ⟨G.bound, G.bound_lt_top, fun z => G.measure_le_bound z Set.univ⟩
  change (J s u G y).map g =
    (β d).bind (fun w' : C₀ =>
      (G (y + w' (u - s).toNNReal)).map
        (fun z => pre b s x w₁ + (pre s u y w' + z)))
  rw [J]
  change ((β d).bind (fun w' : C₀ =>
      (G (y + w' (u - s).toNNReal)).map (pre s u y w' + ·))).map g = _
  rw [Measure.map_bind hF.aemeasurable hg.aemeasurable]
  congr 1
  funext w'
  have hpremap : Measurable (fun z : Z => pre s u y w' + z) :=
    measurable_add_Z.comp ((measurable_const (a := pre s u y w')).prodMk measurable_id)
  rw [Measure.map_map hg hpremap]
  rfl

private lemma measurable_chain_psi (G : Kernel E Z) [IsFiniteKernel G] {b s u : ℝ} (x : E)
    (a c : ℝ≥0) :
    Measurable (fun q : C₀ × C₀ =>
      (G (x + q.1 a + q.2 c)).map
        (fun z => pre b s x q.1 + (pre s u (x + q.1 a) q.2 + z))) := by
  have harg : Measurable (fun q : C₀ × C₀ => x + q.1 a + q.2 c) := by
    have hq1 : Measurable (fun q : C₀ × C₀ => q.1 a) :=
      (ContinuousMap.measurable_eval a).comp measurable_fst
    have hq2 : Measurable (fun q : C₀ × C₀ => q.2 c) :=
      (ContinuousMap.measurable_eval c).comp measurable_snd
    exact (measurable_const.add hq1).add hq2
  let κ : Kernel (C₀ × C₀) Z :=
    ⟨fun q => G (x + q.1 a + q.2 c), G.measurable.comp harg⟩
  have hκ : IsFiniteKernel κ :=
    ⟨G.bound, G.bound_lt_top, fun q => G.measure_le_bound _ Set.univ⟩
  let f : (C₀ × C₀) → Z → Z :=
    fun q z => pre b s x q.1 + (pre s u (x + q.1 a) q.2 + z)
  have hf : Measurable (fun qz : (C₀ × C₀) × Z => f qz.1 qz.2) := by
    have hfirst : Measurable (fun qz : (C₀ × C₀) × Z => pre b s x qz.1.1) :=
      (measurable_pre_fixed b s x).comp (measurable_fst.comp measurable_fst)
    have harg2 : Measurable (fun qz : (C₀ × C₀) × Z => x + qz.1.1 a) :=
      measurable_const.add
        ((ContinuousMap.measurable_eval a).comp (measurable_fst.comp measurable_fst))
    have hw2 : Measurable (fun qz : (C₀ × C₀) × Z => qz.1.2) :=
      measurable_snd.comp measurable_fst
    have hprod : Measurable (fun qz : (C₀ × C₀) × Z =>
        (x + qz.1.1 a, qz.1.2)) := harg2.prodMk hw2
    have hsecond : Measurable (fun qz : (C₀ × C₀) × Z =>
        pre s u (x + qz.1.1 a) qz.1.2) := by
      have h := (measurable_pre_xw (d := d) (b := s) (s := u)).comp hprod
      exact h
    have hz : Measurable (fun qz : (C₀ × C₀) × Z => qz.2) := measurable_snd
    change Measurable (fun qz : (C₀ × C₀) × Z =>
      pre b s x qz.1.1 + (pre s u (x + qz.1.1 a) qz.1.2 + qz.2))
    exact hfirst.add (hsecond.add hz)
  change Measurable (fun q : C₀ × C₀ => (κ q).map (f q))
  exact measurable_map_kernel κ f hf

private lemma chain_first (G : Kernel E Z) [IsFiniteKernel G] {b s u : ℝ}
    (h : b ≤ s) (k : s ≤ u) (x : E) :
    J b s (J s u G) x = J b u G x := by
  let a : ℝ≥0 := (s - b).toNNReal
  let c : ℝ≥0 := (u - s).toNNReal
  let D : ℝ≥0 := (u - b).toNNReal
  have hD : a + c = D := toNNReal_add_sub h k
  have hJ1 : J b s (fun y => J s u G y) x =
      ((β d).map (stop a)).bind
        (fun w₁ : C₀ =>
          (J s u G (x + w₁ a)).map (pre b s x w₁ + ·)) := by
    exact J_eq_bind_stop x (fun y => J s u G y)
      (measurable_J_fixed G s u)
      ⟨G.bound, G.bound_lt_top, fun y => J_univ_le G s u y⟩
  let ψ : C₀ → C₀ → Measure Z := fun w₁ w' =>
    (G (x + w₁ a + w' c)).map
      (fun z => pre b s x w₁ + (pre s u (x + w₁ a) w' + z))
  have hΦ_eq : ∀ w₁ : C₀,
      (J s u G (x + w₁ a)).map (pre b s x w₁ + ·) =
        (β d).bind (fun w' => ψ w₁ w') := by
    intro w₁
    have h' := map_J_eq_bind (b := b) (s := s) (u := u) G x w₁
    simpa only [a, c, ψ] using h'
  have hψ : Measurable (fun q : C₀ × C₀ => ψ q.1 q.2) := by
    simpa only [ψ] using measurable_chain_psi (b := b) (s := s) (u := u) G x a c
  calc J b s (J s u G) x
      = ((β d).map (stop a)).bind
          (fun w₁ : C₀ => (β d).bind (fun w' => ψ w₁ w')) := by
        rw [hJ1]
        congr 1
        funext w₁
        exact hΦ_eq w₁
    _ = (((β d).map (stop a)).prod (β d)).bind
          (fun q : C₀ × C₀ => ψ q.1 q.2) := (prod_bind_apply hψ).symm
    _ = (β d).bind (fun W : C₀ => ψ (stop a W) (inc a W)) := by
        rw [← split (d := d) a]
        exact Measure.bind_map
          (((measurable_stop (d := d) a).prodMk (measurable_inc (d := d) a)).aemeasurable)
          hψ.aemeasurable
    _ = J b u G x := by
        rw [J]
        congr 1
        funext W
        change ψ (stop a W) (inc a W) =
          (G (x + W D)).map (fun z => pre b u x W + z)
        have hstop : stop a W a = W a := by simp [stop]
        have harg : x + stop a W a + inc a W c = x + W D := by
          have hinc : inc a W c = W (a + c) - W a := rfl
          rw [hstop, hinc, hD]
          abel
        have hpre : pre b s x (stop a W) + pre s u (x + W a) (inc a W) = pre b u x W := by
          have h0 := pre_split (b := b) (s := s) (u := u) h k x W
          simpa only [a, c] using h0
        have hmap : (fun z : Z =>
            pre b s x (stop a W) + (pre s u (x + stop a W a) (inc a W) + z)) =
            (fun z : Z => pre b u x W + z) := by
          funext z
          rw [hstop]
          rw [← add_assoc, hpre]
        simp only [ψ]
        rw [harg, hmap]

private lemma measurable_chain_chi {b s u : ℝ} (x : E) (a : ℝ≥0) :
    Measurable (fun q : C₀ × C₀ =>
      pre b s x q.1 + trajN s u (x + q.1 a) q.2) := by
  have hfirst : Measurable (fun q : C₀ × C₀ => pre b s x q.1) :=
    (measurable_pre_fixed b s x).comp measurable_fst
  have harg : Measurable (fun q : C₀ × C₀ => x + q.1 a) :=
    measurable_const.add ((ContinuousMap.measurable_eval a).comp measurable_fst)
  have hsecond : Measurable (fun q : C₀ × C₀ => trajN s u (x + q.1 a) q.2) := by
    have hmap : Measurable (fun q : C₀ × C₀ =>
        (s, (u, (x + q.1 a, q.2)))) := by
      have hq1 : Measurable (fun q : C₀ × C₀ => x + q.1 a) := harg
      have hq2 : Measurable (fun q : C₀ × C₀ => q.2) := measurable_snd
      exact measurable_const.prodMk (measurable_const.prodMk (hq1.prodMk hq2))
    have h := (measurable_trajN (d := d)).comp hmap
    exact h
  exact hfirst.add hsecond

private lemma chain_second {b s u : ℝ} (h : b ≤ s) (k : s ≤ u) (x : E) :
    J b s (N s u) x = N b u x := by
  let a : ℝ≥0 := (s - b).toNNReal
  let c : ℝ≥0 := (u - s).toNNReal
  have hJ1 : J b s (N s u) x =
      ((β d).map (stop a)).bind
        (fun w₁ : C₀ => (N s u (x + w₁ a)).map (pre b s x w₁ + ·)) := by
    exact J_eq_bind_stop x (N s u) (measurable_N_fixed s u)
      ⟨1, ENNReal.one_lt_top, fun y => N_univ_le s u y⟩
  let χ : C₀ → C₀ → Z := fun w₁ w' => pre b s x w₁ + trajN s u (x + w₁ a) w'
  have hχ : Measurable (fun q : C₀ × C₀ => χ q.1 q.2) := by
    simpa only [χ] using measurable_chain_chi (b := b) (s := s) (u := u) x a
  have hΦ_eq : ∀ w₁ : C₀,
      (N s u (x + w₁ a)).map (pre b s x w₁ + ·) =
        (β d).map (χ w₁) := by
    intro w₁
    rw [N_eq_map_trajN]
    have hpre : Measurable (fun z : Z => pre b s x w₁ + z) :=
      measurable_add_Z.comp
        ((measurable_const (a := pre b s x w₁)).prodMk measurable_id)
    rw [Measure.map_map hpre (measurable_trajN_fixed s u (x + w₁ a))]
    rfl
  calc J b s (N s u) x
      = ((β d).map (stop a)).bind
          (fun w₁ : C₀ => (β d).map (χ w₁)) := by
        rw [hJ1]
        congr 1
        funext w₁
        exact hΦ_eq w₁
    _ = (((β d).map (stop a)).prod (β d)).map
          (fun q : C₀ × C₀ => χ q.1 q.2) := (prod_map_apply hχ).symm
    _ = ((β d).map (fun W : C₀ => (stop a W, inc a W))).map
          (fun q : C₀ × C₀ => χ q.1 q.2) := by
        rw [split (d := d) a]
    _ = (β d).map (fun W : C₀ => χ (stop a W) (inc a W)) := by
        have hpair : Measurable (fun W : C₀ => (stop a W, inc a W)) :=
          (measurable_stop (d := d) a).prodMk (measurable_inc (d := d) a)
        rw [Measure.map_map hχ hpair]
        rfl
    _ = N b u x := by
        rw [N_eq_map_trajN]
        congr 1
        funext W
        have hstop : stop a W a = W a := by simp [stop]
        have hpre : pre b s x (stop a W) + trajN s u (x + W a) (inc a W) =
            trajN b u x W := by
          have h0 := N_split (b := b) (s := s) (u := u) h k x W
          simpa only [a, c] using h0
        simp only [χ]
        rw [hstop]
        exact hpre

/-- The Brownian trunk kernels compose: `J b s` after `J s u` is `J b u`, and `J b s` after the
non-branching segment `N s u` is the non-branching segment `N b u`. -/
theorem chain {b s u : ℝ} (h : b ≤ s) (k : s ≤ u) (G : Kernel E Z) [IsFiniteKernel G] (x : E) :
    J b s (J s u G) x = J b u G x ∧ J b s (N s u) x = N b u x :=
  ⟨chain_first G h k x, chain_second h k x⟩

end Kallenberg.Internal.ParticleSystems.RootSegments
