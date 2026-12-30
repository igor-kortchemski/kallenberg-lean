/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RootSegments
public import Kallenberg.Internal.ParticleSystems.TimedBirths
-- `import all` for the private `N_eq_map_trajN`, `measurable_J_integrand`, `measurable_add_Z`, `measurable_pre_fixed`, `measurable_trajN_fixed`
import all Kallenberg.Internal.ParticleSystems.RootSegments
import Kallenberg.Internal.ParticleSystems.SurvivalEquation
-- `import all` for the private `J_apply`
import all Kallenberg.Internal.ParticleSystems.SurvivalEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Summing invisible splittings

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.ParticleSystems.MotionInputs Kallenberg.Internal.ParticleSystems.RootSegments
open Kallenberg.Internal.ParticleSystems.TimedBirths

namespace Kallenberg.Internal.ParticleSystems.RenewalWeights

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure E
local notation "Z" => ℝ → M
local notation "U" => List Bool
local notation "C₀" => C(ℝ≥0, E)
local notation "Wd" => U → C₀

local instance renewalWeightsIsProbabilityMeasureBeta (n : ℕ) : IsProbabilityMeasure (β n) :=
  (brown n).1

/-- The weighted Brownian Yule trajectory measure `p t s • trajectoryLaw t s x`. -/
noncomputable def weightedTrajectoryLaw (t : ℝ≥0) (s : ℝ) (x : E) : Measure Z :=
  p t s • trajectoryLaw t s x

private lemma V_apply (t : ℝ≥0) (s : ℝ) (x : E) (B : Set Z) :
    weightedTrajectoryLaw t s x B = p t s * trajectoryLaw t s x B := by
  rw [weightedTrajectoryLaw, Measure.smul_apply, smul_eq_mul]

private lemma J_univ_eq_one {b s : ℝ} {G : E → Measure Z}
    (hG : Measurable G) (hGprob : ∀ y, IsProbabilityMeasure (G y)) (x : E) :
    J b s G x Set.univ = 1 := by
  have hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, G y Set.univ ≤ C := by
    refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
    have := hGprob y
    simp
  have hmeas : Measurable fun w : C₀ => (G (x + w (s - b).toNNReal)).map
      (pre b s x w + ·) := measurable_J_integrand (b := b) (s := s) x G hG hGfin
  rw [J, Measure.bind_apply MeasurableSet.univ hmeas.aemeasurable]
  have h1 : ∀ w : C₀, ((G (x + w (s - b).toNNReal)).map (pre b s x w + ·)) Set.univ = 1 := by
    intro w
    have htr : Measurable fun z : Z => pre b s x w + z :=
      measurable_add_Z.comp ((measurable_const (a := pre b s x w)).prodMk measurable_id)
    rw [Measure.map_apply htr MeasurableSet.univ, Set.preimage_univ]
    have := hGprob (x + w (s - b).toNNReal)
    simp
  simp_rw [h1]
  simp

private lemma J_isProbabilityMeasure {b s : ℝ} {G : E → Measure Z}
    (hG : Measurable G) (hGprob : ∀ y, IsProbabilityMeasure (G y)) (x : E) :
    IsProbabilityMeasure (J b s G x) :=
  ⟨J_univ_eq_one hG hGprob x⟩

private lemma bind_smul_family {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) (c : ℝ≥0∞) {f : α → Measure β} (hf : Measurable f) :
    m.bind (fun a => c • f a) = c • m.bind f := by
  refine Measure.ext fun B hB => ?_
  have hfc : Measurable fun a => c • f a := by
    refine Measure.measurable_measure.2 fun S hS => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hS).comp hf)
  have hBf : Measurable fun a => (f a) B := (Measure.measurable_coe hB).comp hf
  rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hB hfc.aemeasurable,
    Measure.bind_apply hB hf.aemeasurable]
  have hinner : ∫⁻ a, (c • f a) B ∂m = ∫⁻ a, c * (f a) B ∂m := by
    refine lintegral_congr fun a => ?_
    rw [Measure.smul_apply, smul_eq_mul]
  rw [hinner, lintegral_const_mul _ hBf]

private lemma J_smul {b s : ℝ} (x : E) (G : E → Measure Z) (c : ℝ≥0∞)
    (hG : Measurable G) (hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, G y Set.univ ≤ C) :
    J b s (fun y => c • G y) x = c • J b s G x := by
  have hmeas : Measurable fun w : C₀ => (G (x + w (s - b).toNNReal)).map
      (pre b s x w + ·) := measurable_J_integrand (b := b) (s := s) x G hG hGfin
  have hmap : ∀ w : C₀, (c • G (x + w (s - b).toNNReal)).map (pre b s x w + ·) =
      c • (G (x + w (s - b).toNNReal)).map (pre b s x w + ·) := by
    intro w
    have htr : Measurable fun z : Z => pre b s x w + z :=
      measurable_add_Z.comp ((measurable_const (a := pre b s x w)).prodMk measurable_id)
    exact Measure.map_smul c htr.aemeasurable
  unfold J
  simp_rw [hmap]
  exact bind_smul_family (β d) c hmeas

private lemma measurable_conv_self {α : Type*} [MeasurableSpace α] {G : α → Measure Z}
    (hG : Measurable G) (hGprob : ∀ a, IsProbabilityMeasure (G a)) :
    Measurable fun a => G a ∗ G a := by
  have hprod : Measurable fun a => (G a).prod (G a) := by
    have : ∀ a, IsProbabilityMeasure ((G a).prod (G a)) := fun a => inferInstance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (μ := fun a => (G a).prod (G a)) generateFrom_prod.symm isPiSystem_prod ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    simp only [Set.mem_ofPred_eq] at hA hB
    simp only [Measure.prod_prod]
    exact ((Measure.measurable_coe hA).comp hG).mul ((Measure.measurable_coe hB).comp hG)
  have hconv : Measurable fun a => Measure.map (fun p : Z × Z => p.1 + p.2) ((G a).prod (G a)) :=
    (Measure.measurable_map (fun p : Z × Z => p.1 + p.2) MeasurableAdd₂.measurable_add).comp hprod
  simpa only [Measure.conv] using hconv

private lemma J_conv_smul {b s : ℝ} (x : E) {G : E → Measure Z} (c : ℝ≥0∞)
    (hG : Measurable G) (hGprob : ∀ y, IsProbabilityMeasure (G y)) :
    J b s (fun y => (c • G y) ∗ (c • G y)) x =
      (c * c) • J b s (fun y => G y ∗ G y) x := by
  have hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, G y Set.univ ≤ C := by
    refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
    have := hGprob y
    simp
  have hconv : ∀ y, (c • G y) ∗ (c • G y) = (c * c) • (G y ∗ G y) := by
    intro y
    have := hGprob y
    have : SFinite (c • G y) := inferInstance
    calc (c • G y) ∗ (c • G y)
        = c • (G y ∗ (c • G y)) := Measure.conv_smul_left (G y) (c • G y) c
      _ = c • (c • (G y ∗ G y)) := by rw [Measure.conv_smul_right (G y) (G y) c]
      _ = (c * c) • (G y ∗ G y) := by rw [smul_smul]
  simp_rw [hconv]
  have hG' : Measurable fun y : E => G y ∗ G y := measurable_conv_self hG hGprob
  have hG'fin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, (G y ∗ G y) Set.univ ≤ C := by
    refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
    have := hGprob y
    have : IsProbabilityMeasure (G y ∗ G y) := inferInstance
    simp
  exact J_smul x (fun y => G y ∗ G y) (c * c) hG' hG'fin

private lemma measurable_Y_fixed (t : ℝ≥0) (s : ℝ) : Measurable fun y : E => trajectoryLaw t s y :=
  (TimedBirths.measurable_trajectoryLaw t).comp (measurable_const.prodMk measurable_id)

private lemma measurable_N_fixed' (s u : ℝ) : Measurable fun y : E => N s u y := by
  have hm : Measurable fun y : E => (s, (u, y)) := by fun_prop
  exact (RootSegments.mn (d := d)).comp hm

private lemma N_univ_eq_one (s u : ℝ) (x : E) : N s u x Set.univ = 1 := by
  rw [N_eq_map_trajN, Measure.map_apply (measurable_trajN_fixed s u x) MeasurableSet.univ,
    Set.preimage_univ]
  simp

private lemma J_apply_eq_lintegral_preimage {b s : ℝ} (x : E) {G : E → Measure Z}
    (hG : Measurable G) (hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, G y Set.univ ≤ C)
    {B : Set Z} (hm : MeasurableSet B) :
    J b s G x B = ∫⁻ w, G (x + w (s - b).toNNReal)
      ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂(β d) := by
  rw [Kallenberg.Internal.ParticleSystems.SurvivalEquation.J_apply b s x G hG hGfin hm]
  refine lintegral_congr fun w => ?_
  have htr : Measurable fun z : Z => pre b s x w + z :=
    measurable_add_Z.comp ((measurable_const (a := pre b s x w)).prodMk measurable_id)
  exact Measure.map_apply htr hm

private noncomputable def YconvKernel (t : ℝ≥0) : Kernel (ℝ × E) Z :=
  ⟨fun p => trajectoryLaw t p.1 p.2 ∗ trajectoryLaw t p.1 p.2,
    measurable_conv_self (TimedBirths.measurable_trajectoryLaw t) (fun p => TimedBirths.isProbabilityMeasure_trajectoryLaw t p.1 p.2)⟩

private lemma YconvKernel_apply (t : ℝ≥0) (p : ℝ × E) :
    YconvKernel (d := d) t p = trajectoryLaw t p.1 p.2 ∗ trajectoryLaw t p.1 p.2 := rfl

private lemma YconvKernel_isProbabilityMeasure (t : ℝ≥0) (p : ℝ × E) :
    IsProbabilityMeasure (YconvKernel (d := d) t p) := by
  rw [YconvKernel_apply]
  have := TimedBirths.isProbabilityMeasure_trajectoryLaw t p.1 p.2
  exact inferInstance

private lemma YconvKernel_isFiniteKernel (t : ℝ≥0) : IsFiniteKernel (YconvKernel (d := d) t) := by
  refine ⟨1, ENNReal.one_lt_top, fun p => ?_⟩
  have := YconvKernel_isProbabilityMeasure t p
  simp

private lemma measurable_F (t : ℝ≥0) (b : ℝ) (x : E) {B : Set Z} (hm : MeasurableSet B) :
    Measurable fun u : ℝ => J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B := by
  have : IsFiniteKernel (YconvKernel (d := d) t) := YconvKernel_isFiniteKernel t
  have hmj := RootSegments.mj (YconvKernel (d := d) t)
  have hcomp : Measurable fun u : ℝ => (b, (u, x)) := by fun_prop
  have h1 := hmj.comp hcomp
  have h2 : Measurable fun u : ℝ => J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x := h1
  exact (Measure.measurable_coe hm).comp h2

private lemma measurable_congr_fun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ x, f x = g x) : Measurable g := by
  rwa [← funext h]

private lemma J_Y_first (t : ℝ≥0) (b s : ℝ) (hb : 0 ≤ b) (hbs : b ≤ s) (hst : s ≤ (t : ℝ))
    (x : E) {B : Set Z} (hm : MeasurableSet B) :
    J b s (fun y => trajectoryLaw t s y) x B =
      p t s * (N b t x B + ∫⁻ u in Set.Ioc s (t : ℝ),
        J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B) := by
  classical
  let a : ℝ≥0 := (s - b).toNNReal
  have hs0 : 0 ≤ s := hb.trans hbs
  have hY : Measurable fun y : E => trajectoryLaw t s y := measurable_Y_fixed t s
  have hYprob : ∀ y : E, IsProbabilityMeasure (trajectoryLaw t s y) := fun y => TimedBirths.isProbabilityMeasure_trajectoryLaw t s y
  have hYfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y : E, trajectoryLaw t s y Set.univ ≤ C :=
    ⟨1, ENNReal.one_lt_top, fun y => by
      have := hYprob y
      simp⟩
  have hpre : ∀ w : C₀, Measurable fun z : Z => pre b s x w + z := fun w =>
    measurable_add_Z.comp ((measurable_const (a := pre b s x w)).prodMk measurable_id)
  have hC : ∀ w : C₀, MeasurableSet ((fun z : Z => pre b s x w + z) ⁻¹' B) := fun w =>
    hm.preimage (hpre w)
  rw [J_apply_eq_lintegral_preimage (b := b) (s := s) x hY hYfin hm]
  change ∫⁻ (w : C₀), trajectoryLaw t s (x + w a) ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂(β d) =
    p t s * (N b t x B + ∫⁻ u in Set.Ioc s (t : ℝ),
      J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B)
  have hfirst : ∀ w : C₀,
      trajectoryLaw t s (x + w a) ((fun z : Z => pre b s x w + z) ⁻¹' B) =
        p t s * (N s t (x + w a) ((fun z : Z => pre b s x w + z) ⁻¹' B) +
          ∫⁻ u in Set.Ioc s (t : ℝ),
            J s u (fun z => trajectoryLaw t u z ∗ trajectoryLaw t u z) (x + w a)
              ((fun z : Z => pre b s x w + z) ⁻¹' B)) := by
    intro w
    exact (TimedBirths.trajectoryLaw_univ_and_first_split t s hst (x + w a) (hC w)).2
  simp_rw [hfirst]
  -- measurability of the two pieces
  have hA_meas : Measurable fun w : C₀ =>
      N s t (x + w a) ((fun z : Z => pre b s x w + z) ⁻¹' B) := by
    have hN : Measurable fun y : E => N s t y := measurable_N_fixed' s (t : ℝ)
    have hNfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, N s t y Set.univ ≤ C :=
      ⟨1, ENNReal.one_lt_top, fun y : E => by
        simp [N_univ_eq_one]⟩
    have hmap := measurable_J_integrand (b := b) (s := s) x (fun y => N s t y) hN hNfin
    have hcoe := (Measure.measurable_coe hm).comp hmap
    refine measurable_congr_fun hcoe fun w => ?_
    exact Measure.map_apply (hpre w) hm
  -- the kernel of squared cluster laws
  have hYconv_meas : Measurable fun p : ℝ × E => trajectoryLaw t p.1 p.2 ∗ trajectoryLaw t p.1 p.2 :=
    measurable_conv_self (TimedBirths.measurable_trajectoryLaw t) (fun p => TimedBirths.isProbabilityMeasure_trajectoryLaw t p.1 p.2)
  let Ψ : ℝ × E → Measure Z := fun p => J s p.1 (fun y => trajectoryLaw t p.1 y ∗ trajectoryLaw t p.1 y) p.2
  have hΨ : Measurable Ψ := by
    have : IsFiniteKernel (YconvKernel (d := d) t) := YconvKernel_isFiniteKernel t
    have hmj := RootSegments.mj (YconvKernel (d := d) t)
    have hcomp : Measurable fun p : ℝ × E => (s, (p.1, p.2)) := by fun_prop
    have h1 := hmj.comp hcomp
    exact h1
  let κ : Kernel (C₀ × ℝ) Z :=
    ⟨fun q => Ψ (q.2, x + q.1 a),
      hΨ.comp (measurable_snd.prodMk (measurable_const.add
        ((ContinuousMap.measurable_eval a).comp measurable_fst)))⟩
  have hκ : IsFiniteKernel κ := by
    refine ⟨1, ENNReal.one_lt_top, fun q => ?_⟩
    have hG_meas : Measurable fun y : E => trajectoryLaw t q.2 y ∗ trajectoryLaw t q.2 y :=
      hYconv_meas.comp (measurable_const.prodMk measurable_id)
    have hG_prob : ∀ y : E, IsProbabilityMeasure (trajectoryLaw t q.2 y ∗ trajectoryLaw t q.2 y) := by
      intro y
      have := TimedBirths.isProbabilityMeasure_trajectoryLaw t q.2 y
      infer_instance
    have hprob : IsProbabilityMeasure (Ψ (q.2, x + q.1 a)) :=
      J_isProbabilityMeasure hG_meas hG_prob (x + q.1 a)
    have : IsProbabilityMeasure (κ q) := hprob
    simp
  let S : Set ((C₀ × ℝ) × Z) := {p | pre b s x p.1.1 + p.2 ∈ B}
  have hS : MeasurableSet S := by
    refine hm.preimage ?_
    have hpre' : Measurable fun p : (C₀ × ℝ) × Z => pre b s x p.1.1 :=
      (measurable_pre_fixed b s x).comp (measurable_fst.comp measurable_fst)
    have hz : Measurable fun p : (C₀ × ℝ) × Z => p.2 := measurable_snd
    exact measurable_add_Z.comp (hpre'.prodMk hz)
  have hint : Measurable fun q : C₀ × ℝ =>
      J s q.2 (fun y => trajectoryLaw t q.2 y ∗ trajectoryLaw t q.2 y) (x + q.1 a)
        ((fun z : Z => pre b s x q.1 + z) ⁻¹' B) := by
    have hraw := Kernel.measurable_kernel_prodMk_left (κ := κ) hS
    refine measurable_congr_fun hraw fun q => ?_
    rfl
  let f : C₀ × ℝ → ℝ≥0∞ := fun q =>
    (Set.Ioc s (t : ℝ)).indicator (fun u =>
      J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + q.1 a)
        ((fun z : Z => pre b s x q.1 + z) ⁻¹' B)) q.2
  have hfun : Measurable f := by
    have hset : MeasurableSet {q : C₀ × ℝ | q.2 ∈ Set.Ioc s (t : ℝ)} :=
      measurableSet_Ioc.preimage measurable_snd
    have hite : Measurable fun q : C₀ × ℝ =>
        if q ∈ {q : C₀ × ℝ | q.2 ∈ Set.Ioc s (t : ℝ)} then
          J s q.2 (fun y => trajectoryLaw t q.2 y ∗ trajectoryLaw t q.2 y) (x + q.1 a)
            ((fun z : Z => pre b s x q.1 + z) ⁻¹' B)
        else 0 :=
      Measurable.ite hset hint measurable_const
    refine measurable_congr_fun hite fun q => ?_
    simp only [f, Set.indicator, Set.mem_ofPred_eq]
  have hB_meas : Measurable fun w : C₀ => ∫⁻ u in Set.Ioc s (t : ℝ),
      J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
        ((fun z : Z => pre b s x w + z) ⁻¹' B) := by
    have hlint := Measurable.lintegral_prod_right' (ν := volume) (f := f) hfun
    refine measurable_congr_fun hlint fun w => ?_
    change ∫⁻ u, (Set.Ioc s (t : ℝ)).indicator (fun u =>
      J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
        ((fun z : Z => pre b s x w + z) ⁻¹' B)) u ∂volume = _
    exact lintegral_indicator measurableSet_Ioc (fun u =>
      J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
        ((fun z : Z => pre b s x w + z) ⁻¹' B))
  have hsum_meas : Measurable fun w : C₀ =>
      N s t (x + w a) ((fun z : Z => pre b s x w + z) ⁻¹' B) +
      ∫⁻ u in Set.Ioc s (t : ℝ),
        J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
          ((fun z : Z => pre b s x w + z) ⁻¹' B) :=
    hA_meas.add hB_meas
  rw [lintegral_const_mul _ hsum_meas]
  congr 1
  rw [lintegral_add_left hA_meas]
  congr 1
  · -- the non-branching term
    have hN : Measurable fun y : E => N s t y := measurable_N_fixed' s (t : ℝ)
    have hNfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y, N s t y Set.univ ≤ C :=
      ⟨1, ENNReal.one_lt_top, fun y : E => by
        simp [N_univ_eq_one]⟩
    have hJeq := J_apply_eq_lintegral_preimage (b := b) (s := s) x hN hNfin hm
    let G₀ : Kernel E Z := ⟨fun _ => Measure.dirac 0, measurable_const⟩
    have hG₀ : IsFiniteKernel G₀ := by
      refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
      simp [G₀]
    have hchain : J b s (fun y => N s t y) x = N b t x :=
      (RootSegments.chain hbs hst G₀ x).2
    rw [← hJeq]
    exact congrArg (fun ν : Measure Z => ν B) hchain
  · -- the branching term
    have hF_eq : ∀ u ∈ Set.Ioc s (t : ℝ),
        ∫⁻ w, J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
          ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂(β d)
        = J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B := by
      intro u hu
      have hsu : s ≤ u := le_of_lt hu.1
      have hG_meas : Measurable fun y : E => trajectoryLaw t u y ∗ trajectoryLaw t u y :=
        hYconv_meas.comp (measurable_const.prodMk measurable_id)
      have hG_prob : ∀ y : E, IsProbabilityMeasure (trajectoryLaw t u y ∗ trajectoryLaw t u y) := by
        intro y
        have := TimedBirths.isProbabilityMeasure_trajectoryLaw t u y
        infer_instance
      have hH_meas : Measurable fun y : E => J s u (fun z => trajectoryLaw t u z ∗ trajectoryLaw t u z) y := by
        have hcomp : Measurable fun y : E => (u, y) := by fun_prop
        have h1 := hΨ.comp hcomp
        exact h1
      have hH_prob : ∀ y : E, IsProbabilityMeasure
          (J s u (fun z => trajectoryLaw t u z ∗ trajectoryLaw t u z) y) :=
        fun y => J_isProbabilityMeasure hG_meas hG_prob y
      have hHfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y : E,
          J s u (fun z => trajectoryLaw t u z ∗ trajectoryLaw t u z) y Set.univ ≤ C :=
        ⟨1, ENNReal.one_lt_top, fun y => by
          have := hH_prob y
          simp⟩
      calc ∫⁻ w, J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
            ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂(β d)
          = ∫⁻ w, ((J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)).map
              (pre b s x w + ·)) B ∂(β d) := by
            refine lintegral_congr fun w => ?_
            exact (Measure.map_apply (hpre w) hm).symm
        _ = J b s (fun y => J s u (fun z => trajectoryLaw t u z ∗ trajectoryLaw t u z) y) x B :=
            (Kallenberg.Internal.ParticleSystems.SurvivalEquation.J_apply b s x _ hH_meas hHfin hm).symm
        _ = J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B := by
            let Gu : Kernel E Z := ⟨fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y, hG_meas⟩
            have hGu : IsFiniteKernel Gu := by
              refine ⟨1, ENNReal.one_lt_top, fun y => ?_⟩
              have := hG_prob y
              simp [Gu]
            have hchain := (RootSegments.chain hbs hsu Gu x).1
            exact congrArg (fun ν : Measure Z => ν B) hchain
    -- Tonelli
    have hinner : ∀ w : C₀,
        ∫⁻ u in Set.Ioc s (t : ℝ),
          J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
            ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂volume
        = ∫⁻ u, f (w, u) ∂volume := by
      intro w
      rw [← lintegral_indicator measurableSet_Ioc]
    calc ∫⁻ w, (∫⁻ u in Set.Ioc s (t : ℝ),
          J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
            ((fun z : Z => pre b s x w + z) ⁻¹' B)) ∂(β d)
        = ∫⁻ w, (∫⁻ u, f (w, u) ∂volume) ∂(β d) := by
          refine lintegral_congr fun w => ?_
          exact hinner w
      _ = ∫⁻ u, ∫⁻ w, f (w, u) ∂(β d) ∂volume := by
          refine lintegral_lintegral_swap (μ := β d) (ν := volume)
            (f := fun w u => f (w, u)) ?_
          change AEMeasurable f ((β d).prod volume)
          exact hfun.aemeasurable
      _ = ∫⁻ u in Set.Ioc s (t : ℝ), J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B := by
          rw [← lintegral_indicator measurableSet_Ioc]
          refine lintegral_congr fun u => ?_
          by_cases hu : u ∈ Set.Ioc s (t : ℝ)
          · have hcongr : ∫⁻ w, f (w, u) ∂(β d)
                = ∫⁻ w, J s u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) (x + w a)
                    ((fun z : Z => pre b s x w + z) ⁻¹' B) ∂(β d) := by
              refine lintegral_congr fun w => ?_
              simp only [f, Set.indicator_of_mem hu]
            rw [hcongr, hF_eq u hu, Set.indicator_of_mem hu]
          · have hzero : ∫⁻ w, f (w, u) ∂(β d) = 0 := by
              have : ∀ w, f (w, u) = 0 := fun w => by
                simp [f, Set.indicator_of_notMem hu]
              simp [this]
            rw [hzero, Set.indicator_of_notMem hu]

private lemma hasDerivAt_wReal {t b s : ℝ} (h : 1 + t - s ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.exp (-2 * (x - b)) * (1 + t - x)⁻¹ ^ 2)
      (-(2 * (1 - (1 + t - s)⁻¹) *
        (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2))) s := by
  have hlin : HasDerivAt (fun x : ℝ => 1 + t - x) (-1) s := by
    have h := (hasDerivAt_const s (1 + t)).sub (hasDerivAt_id s)
    convert h using 1
    · ext x; simp
    · ring
  have hq : HasDerivAt (fun x : ℝ => (1 + t - x)⁻¹) (-(-1) / (1 + t - s) ^ 2) s :=
    hlin.inv h
  have hq2 : HasDerivAt (fun x : ℝ => (1 + t - x)⁻¹ ^ 2)
      (2 * (1 + t - s)⁻¹ ^ 1 * (-(-1) / (1 + t - s) ^ 2)) s :=
    hq.pow 2
  have hlin2 : HasDerivAt (fun x : ℝ => -2 * (x - b)) (-2) s := by
    have h1 : HasDerivAt (fun x : ℝ => x - b) 1 s := by
      have h := (hasDerivAt_id s).sub (hasDerivAt_const s b)
      convert h using 1
      · ext x; simp
      · ring
    simpa using h1.const_mul (-2)
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-2 * (x - b)))
      (Real.exp (-2 * (s - b)) * (-2)) s := by
    have h := (Real.hasDerivAt_exp (-2 * (s - b))).comp s hlin2
    simpa only [Function.comp_def, mul_neg, neg_mul] using h
  have hprod := hexp.mul hq2
  convert hprod using 1
  field_simp [h]
  ring

private lemma continuousOn_wReal {t b u : ℝ} (hut : u ≤ t) :
    ContinuousOn (fun s : ℝ => Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)
      (Set.Icc b u) := by
  have hlin : ContinuousOn (fun s : ℝ => 1 + t - s) (Set.Icc b u) := by fun_prop
  have hq : ContinuousOn (fun s : ℝ => (1 + t - s)⁻¹) (Set.Icc b u) :=
    hlin.inv₀ (fun s hs => by
      have hst : s ≤ t := hs.2.trans hut
      have : 1 ≤ 1 + t - s := by linarith
      linarith)
  have hexp : ContinuousOn (fun s : ℝ => Real.exp (-2 * (s - b))) (Set.Icc b u) := by
    fun_prop
  exact hexp.mul (hq.pow 2)

private lemma continuousOn_wRealIntegrand {t b u : ℝ} (hut : u ≤ t) :
    ContinuousOn (fun s : ℝ => 2 * (1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) (Set.Icc b u) := by
  have hlin : ContinuousOn (fun s : ℝ => 1 + t - s) (Set.Icc b u) := by fun_prop
  have hq : ContinuousOn (fun s : ℝ => (1 + t - s)⁻¹) (Set.Icc b u) :=
    hlin.inv₀ (fun s hs => by
      have hst : s ≤ t := hs.2.trans hut
      have : 1 ≤ 1 + t - s := by linarith
      linarith)
  have h1 : ContinuousOn (fun s : ℝ => 1 - (1 + t - s)⁻¹) (Set.Icc b u) := by
    have h := (continuousOn_const (s := Set.Icc b u) (c := (1 : ℝ))).sub hq
    convert h using 1
  have h2 : ContinuousOn (fun s : ℝ => 2 * ((1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2))) (Set.Icc b u) := by
    have h := (continuousOn_const (s := Set.Icc b u) (c := (2 : ℝ))).mul
      (h1.mul (continuousOn_wReal hut))
    convert h using 1
  convert h2 using 1
  ext s; ring

private lemma integral_wReal_eq {t b u : ℝ} (hbu : b ≤ u) (hut : u ≤ t) :
    ∫ s in b..u, 2 * (1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2) =
      Real.exp (-2 * (b - b)) * (1 + t - b)⁻¹ ^ 2 -
      Real.exp (-2 * (u - b)) * (1 + t - u)⁻¹ ^ 2 := by
  have hcont := continuousOn_wReal (b := b) (t := t) (u := u) hut
  have hcont' := continuousOn_wRealIntegrand (b := b) (t := t) (u := u) hut
  have hderiv : ∀ s ∈ Set.Ioo b u,
      HasDerivAt (fun x : ℝ => Real.exp (-2 * (x - b)) * (1 + t - x)⁻¹ ^ 2)
        (-(2 * (1 - (1 + t - s)⁻¹) *
          (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2))) s := by
    intro s hs
    refine hasDerivAt_wReal ?_
    have hst : s < t := lt_of_lt_of_le hs.2 hut
    linarith
  have hint : IntervalIntegrable
      (fun s : ℝ => -(2 * (1 - (1 + t - s)⁻¹) *
        (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2))) volume b u := by
    have hcont'' : ContinuousOn (fun s : ℝ => 2 * (1 - (1 + t - s)⁻¹) *
        (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) (Set.uIcc b u) := by
      rwa [Set.uIcc_of_le hbu]
    have h := hcont''.neg.intervalIntegrable (μ := volume)
    convert h using 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbu hcont hderiv hint
  rw [intervalIntegral.integral_neg] at hFTC
  linarith

private lemma J_V_conv (t : ℝ≥0) (b s : ℝ) (x : E) :
    J b s (fun y => weightedTrajectoryLaw t s y ∗ weightedTrajectoryLaw t s y) x =
      (p t s * p t s) • J b s (fun y => trajectoryLaw t s y ∗ trajectoryLaw t s y) x := by
  have hG : Measurable fun y : E => trajectoryLaw t s y := measurable_Y_fixed t s
  have hGprob : ∀ y : E, IsProbabilityMeasure (trajectoryLaw t s y) := fun y => TimedBirths.isProbabilityMeasure_trajectoryLaw t s y
  have h := J_conv_smul (b := b) (s := s) x (G := fun y : E => trajectoryLaw t s y) (p t s) hG hGprob
  simpa only [weightedTrajectoryLaw] using h

private lemma J_V (t : ℝ≥0) (b s : ℝ) (x : E) :
    J b s (weightedTrajectoryLaw t s) x = p t s • J b s (fun y : E => trajectoryLaw t s y) x := by
  have hG : Measurable fun y : E => trajectoryLaw t s y := measurable_Y_fixed t s
  have hGfin : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ y : E, trajectoryLaw t s y Set.univ ≤ C :=
    ⟨1, ENNReal.one_lt_top, fun y => by
      have := TimedBirths.isProbabilityMeasure_trajectoryLaw t s y
      simp⟩
  have h := J_smul (b := b) (s := s) x (G := fun y : E => trajectoryLaw t s y) (p t s) hG hGfin
  change J b s (fun y : E => p t s • trajectoryLaw t s y) x = p t s • J b s (fun y : E => trajectoryLaw t s y) x
  exact h

private lemma J_V_conv_apply (t : ℝ≥0) (b s : ℝ) (x : E) (B : Set Z) :
    J b s (fun y => weightedTrajectoryLaw t s y ∗ weightedTrajectoryLaw t s y) x B =
      (p t s * p t s) * J b s (fun y => trajectoryLaw t s y ∗ trajectoryLaw t s y) x B := by
  rw [J_V_conv, Measure.smul_apply, smul_eq_mul]

private lemma J_V_apply (t : ℝ≥0) (b s : ℝ) (x : E) (B : Set Z) :
    J b s (weightedTrajectoryLaw t s) x B = p t s * J b s (fun y => trajectoryLaw t s y) x B := by
  rw [J_V, Measure.smul_apply, smul_eq_mul]

private lemma w_enn_eq_ofReal {t b s : ℝ} (hs : s ≤ t) :
    e b s * (p t s) ^ 2 =
      ENNReal.ofReal (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2) := by
  have hq : 0 ≤ (1 + t - s)⁻¹ := by
    have h1 : 0 < 1 + t - s := by linarith
    positivity
  have hexp : 0 ≤ Real.exp (-2 * (s - b)) := Real.exp_nonneg _
  rw [e, p, ← ENNReal.ofReal_pow hq, ENNReal.ofReal_mul hexp]

private lemma weight_enn_eq_ofReal {t b s : ℝ} (hs : s ≤ t) :
    2 * (1 - p t s) * (e b s * (p t s) ^ 2) =
      ENNReal.ofReal (2 * (1 - (1 + t - s)⁻¹) *
        (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) := by
  have hq : 0 ≤ (1 + t - s)⁻¹ := by
    have h1 : 0 < 1 + t - s := by linarith
    positivity
  have hq1 : (1 + t - s)⁻¹ ≤ 1 := by
    have h1 : 1 ≤ 1 + t - s := by linarith
    exact inv_le_one_of_one_le₀ h1
  have hqsub : 0 ≤ 1 - (1 + t - s)⁻¹ := sub_nonneg.2 hq1
  have h1 : 1 - p t s = ENNReal.ofReal (1 - (1 + t - s)⁻¹) := by
    rw [p, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq]
  have hw := w_enn_eq_ofReal (b := b) (t := t) hs
  rw [h1, hw]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * (1 - (1 + t - s)⁻¹))]

private lemma e_eq_ofReal_wReal (t b : ℝ) :
    e b t = ENNReal.ofReal (Real.exp (-2 * (t - b)) * (1 + t - t)⁻¹ ^ 2) := by
  rw [e]
  congr 1
  norm_num

private lemma p_sq_eq_ofReal_wReal {t b : ℝ} (hb : b ≤ t) :
    (p t b) ^ 2 = ENNReal.ofReal (Real.exp (-2 * (b - b)) * (1 + t - b)⁻¹ ^ 2) := by
  have hq : 0 ≤ (1 + t - b)⁻¹ := by
    have h1 : 0 < 1 + t - b := by linarith
    positivity
  rw [p, ← ENNReal.ofReal_pow hq]
  congr 1
  norm_num

private lemma p_self (t : ℝ) : p t t = 1 := by
  simp [p]

private lemma lintegral_weight_eq_ofReal {t b u : ℝ} (hbu : b ≤ u) (hut : u ≤ t) :
    ∫⁻ s in Set.Ioc b u, 2 * (1 - p t s) * (e b s * (p t s) ^ 2) =
      ENNReal.ofReal (Real.exp (-2 * (b - b)) * (1 + t - b)⁻¹ ^ 2 -
        Real.exp (-2 * (u - b)) * (1 + t - u)⁻¹ ^ 2) := by
  have hcongr : ∫⁻ s in Set.Ioc b u, 2 * (1 - p t s) * (e b s * (p t s) ^ 2) =
      ∫⁻ s in Set.Ioc b u, ENNReal.ofReal (2 * (1 - (1 + t - s)⁻¹) *
        (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioc ?_
    intro s hs
    exact weight_enn_eq_ofReal (le_trans hs.2 hut)
  rw [hcongr]
  have hcont := continuousOn_wRealIntegrand (b := b) (t := t) (u := u) hut
  have hint_Icc : IntegrableOn (fun s : ℝ => 2 * (1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) (Set.Icc b u) volume :=
    hcont.integrableOn_Icc
  have hint_Ioc : IntegrableOn (fun s : ℝ => 2 * (1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) (Set.Ioc b u) volume :=
    hint_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc b u)] (fun s : ℝ =>
      2 * (1 - (1 + t - s)⁻¹) * (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2)) := by
    change ∀ᵐ s ∂volume.restrict (Set.Ioc b u), 0 ≤ (2 * (1 - (1 + t - s)⁻¹) *
      (Real.exp (-2 * (s - b)) * (1 + t - s)⁻¹ ^ 2))
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hst : s ≤ t := le_trans hs.2 hut
    have hq : 0 ≤ (1 + t - s)⁻¹ := by
      have : 0 < 1 + t - s := by linarith
      positivity
    have hq1 : (1 + t - s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsub : 0 ≤ 1 - (1 + t - s)⁻¹ := sub_nonneg.2 hq1
    have hexp : 0 ≤ Real.exp (-2 * (s - b)) := Real.exp_nonneg _
    positivity
  have hreal := integral_wReal_eq (t := t) (b := b) (u := u) hbu hut
  rw [← hreal, intervalIntegral.integral_of_le hbu]
  exact (ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn).symm

private lemma weight_add_integral_eq {t b u : ℝ} (hbu : b ≤ u) (hut : u ≤ t) :
    e b u * (p t u) ^ 2 +
      ∫⁻ s in Set.Ioc b u, 2 * (1 - p t s) * (e b s * (p t s) ^ 2)
      = (p t b) ^ 2 := by
  have hw : e b u * (p t u) ^ 2 =
      ENNReal.ofReal (Real.exp (-2 * (u - b)) * (1 + t - u)⁻¹ ^ 2) :=
    w_enn_eq_ofReal hut
  have hsub_nonneg : 0 ≤ Real.exp (-2 * (b - b)) * (1 + t - b)⁻¹ ^ 2 -
      Real.exp (-2 * (u - b)) * (1 + t - u)⁻¹ ^ 2 := by
    rw [← integral_wReal_eq (t := t) (b := b) (u := u) hbu hut]
    refine intervalIntegral.integral_nonneg hbu ?_
    intro s hs
    have hst : s ≤ t := le_trans hs.2 hut
    have hq : 0 ≤ (1 + t - s)⁻¹ := by
      have : 0 < 1 + t - s := by linarith
      positivity
    have hq1 : (1 + t - s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hsub : 0 ≤ 1 - (1 + t - s)⁻¹ := sub_nonneg.2 hq1
    have hexp : 0 ≤ Real.exp (-2 * (s - b)) := Real.exp_nonneg _
    positivity
  have hw_u_nonneg : 0 ≤ Real.exp (-2 * (u - b)) * (1 + t - u)⁻¹ ^ 2 := by
    have hexp : 0 ≤ Real.exp (-2 * (u - b)) := Real.exp_nonneg _
    positivity
  rw [hw, lintegral_weight_eq_ofReal hbu hut,
    ← ENNReal.ofReal_add hw_u_nonneg hsub_nonneg]
  rw [p_sq_eq_ofReal_wReal (le_trans hbu hut)]
  congr 1
  ring

private lemma measurable_setLIntegral_Ioc {f : ℝ → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    Measurable fun s : ℝ => ∫⁻ u in Set.Ioc s t, f u := by
  have hjoint : Measurable fun p : ℝ × ℝ =>
      if p.1 < p.2 ∧ p.2 ≤ t then f p.2 else 0 := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ p.2 ≤ t} :=
      (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset (hf.comp measurable_snd) measurable_const
  have h := hjoint.lintegral_prod_right' (ν := volume)
  refine measurable_congr_fun h fun s => ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  congr 1
  ext u
  simp only [Set.indicator, Set.mem_Ioc]

private lemma measurable_setLIntegral_Ioc_right {f : ℝ → ℝ≥0∞} (hf : Measurable f) (b : ℝ) :
    Measurable fun u : ℝ => ∫⁻ s in Set.Ioc b u, f s := by
  have hjoint : Measurable fun p : ℝ × ℝ =>
      if b < p.2 ∧ p.2 ≤ p.1 then f p.2 else 0 := by
    have hset : MeasurableSet {p : ℝ × ℝ | b < p.2 ∧ p.2 ≤ p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    exact Measurable.ite hset (hf.comp measurable_snd) measurable_const
  have h := hjoint.lintegral_prod_right' (ν := volume)
  refine measurable_congr_fun h fun u => ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  congr 1
  ext s
  simp only [Set.indicator, Set.mem_Ioc]

private lemma weight_mul_lintegral_add {t b : ℝ}
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ s in Set.Ioc b t, (e b s * (p t s) ^ 2) * F s) +
      (∫⁻ s in Set.Ioc b t, (2 * (1 - p t s) * (e b s * (p t s) ^ 2)) *
        (∫⁻ u in Set.Ioc s t, F u))
      = (p t b) ^ 2 * (∫⁻ u in Set.Ioc b t, F u) := by
  classical
  let w : ℝ → ℝ≥0∞ := fun s => e b s * (p t s) ^ 2
  let A : ℝ → ℝ≥0∞ := fun s => 2 * (1 - p t s) * w s
  have hp_meas : Measurable fun s : ℝ => p t s := by
    unfold p
    measurability
  have he_meas : Measurable fun s : ℝ => e b s := by
    unfold e
    measurability
  have hw_meas : Measurable w := by
    have h : Measurable fun s : ℝ => e b s * (p t s * p t s) :=
      he_meas.mul (hp_meas.mul hp_meas)
    convert h using 1
    ext s
    ring
  have h2 : Measurable (fun _ : ℝ => (2 : ℝ≥0∞)) := measurable_const
  have h1 : Measurable (fun _ : ℝ => (1 : ℝ≥0∞)) := measurable_const
  have hA_meas : Measurable A := (h2.mul (h1.sub hp_meas)).mul hw_meas
  have hF_range : Measurable fun s : ℝ => ∫⁻ u in Set.Ioc s t, F u :=
    measurable_setLIntegral_Ioc hF t
  have hF_range_left : Measurable fun u : ℝ => ∫⁻ s in Set.Ioc b u, A s :=
    measurable_setLIntegral_Ioc_right hA_meas b
  let g : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if q.1 ∈ Set.Ioc b t ∧ q.2 ∈ Set.Ioc q.1 t then A q.1 * F q.2 else 0
  have hg : Measurable g := by
    have hset : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ioc b t ∧ q.2 ∈ Set.Ioc q.1 t} := by
      have h1 : MeasurableSet {q : ℝ × ℝ | q.1 ∈ Set.Ioc b t} :=
        measurableSet_Ioc.preimage measurable_fst
      have h2 : MeasurableSet {q : ℝ × ℝ | q.1 < q.2 ∧ q.2 ≤ t} :=
        (measurableSet_lt measurable_fst measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      exact h1.inter h2
    exact Measurable.ite hset ((hA_meas.comp measurable_fst).mul (hF.comp measurable_snd))
      measurable_const
  have hstep : ∀ s : ℝ, (if s ∈ Set.Ioc b t then
        A s * (∫⁻ u in Set.Ioc s t, F u) else 0) = ∫⁻ u, g (s, u) ∂volume := by
    intro s
    by_cases hs : s ∈ Set.Ioc b t
    · rw [ite_eq_left hs]
      have hbody : (fun u : ℝ => g (s, u)) =
          (Set.Ioc s t).indicator (fun u => A s * F u) := by
        ext u
        dsimp only [g, Set.indicator]
        by_cases hu : u ∈ Set.Ioc s t
        · rw [ite_eq_left (show s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t from ⟨hs, hu⟩),
              ite_eq_left hu]
        · rw [ite_eq_right (show ¬ (s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t) from fun h => hu h.2),
              ite_eq_right hu]
      rw [hbody, lintegral_indicator measurableSet_Ioc]
      rw [lintegral_const_mul (μ := volume.restrict (Set.Ioc s t)) _ hF]
    · rw [ite_eq_right hs]
      have hzero : ∀ u : ℝ, g (s, u) = 0 := by
        intro u
        have hnot : ¬ (s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t) := fun h => hs h.1
        dsimp only [g]
        rw [ite_eq_right hnot]
      simp [hzero]
  have hinner_s : ∀ u : ℝ, (∫⁻ s, g (s, u) ∂volume) =
      if u ∈ Set.Ioc b t then ∫⁻ s in Set.Ioc b u, A s * F u else 0 := by
    intro u
    by_cases hu : u ∈ Set.Ioc b t
    · rw [ite_eq_left hu]
      have hset : {s : ℝ | s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t} = Set.Ioo b u := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨hbs, hst⟩, hsu, hut⟩
          exact ⟨hbs, hsu⟩
        · rintro ⟨hbs, hsu⟩
          exact ⟨⟨hbs, le_of_lt (lt_of_lt_of_le hsu hu.2)⟩, hsu, hu.2⟩
      have hbody : (fun s : ℝ => g (s, u)) =
          {s : ℝ | s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t}.indicator (fun s => A s * F u) := by
        ext s
        dsimp only [g, Set.indicator]
        simp only [Set.mem_ofPred_eq]
        by_cases h : s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h]
      rw [hbody, hset, lintegral_indicator measurableSet_Ioo,
        restrict_Ioo_eq_restrict_Ioc (μ := volume)]
    · rw [ite_eq_right hu]
      have hzero : ∀ s : ℝ, g (s, u) = 0 := by
        intro s
        have hnot : ¬ (s ∈ Set.Ioc b t ∧ u ∈ Set.Ioc s t) := by
          rintro ⟨hs, hsu, hut⟩
          exact hu ⟨lt_trans hs.1 hsu, hut⟩
        dsimp only [g]
        rw [ite_eq_right hnot]
      simp [hzero]
  have hI2_eq : (∫⁻ s in Set.Ioc b t,
        (2 * (1 - p t s) * (e b s * (p t s) ^ 2)) *
          (∫⁻ u in Set.Ioc s t, F u))
      = ∫⁻ u in Set.Ioc b t, ∫⁻ s in Set.Ioc b u, A s * F u := by
    have hrep : (∫⁻ s in Set.Ioc b t,
          (2 * (1 - p t s) * (e b s * (p t s) ^ 2)) *
            (∫⁻ u in Set.Ioc s t, F u))
        = ∫⁻ s in Set.Ioc b t, A s * (∫⁻ u in Set.Ioc s t, F u) := rfl
    rw [hrep]
    calc ∫⁻ s in Set.Ioc b t, A s * (∫⁻ u in Set.Ioc s t, F u)
        = ∫⁻ s, (if s ∈ Set.Ioc b t then A s * (∫⁻ u in Set.Ioc s t, F u) else 0) := by
          simpa only [Set.indicator] using (lintegral_indicator measurableSet_Ioc
            (fun s => A s * (∫⁻ u in Set.Ioc s t, F u))).symm
      _ = ∫⁻ s, ∫⁻ u, g (s, u) ∂volume ∂volume := by
          refine lintegral_congr fun s => ?_
          exact hstep s
      _ = ∫⁻ u, ∫⁻ s, g (s, u) ∂volume ∂volume := by
          exact lintegral_lintegral_swap (μ := volume) (ν := volume) hg.aemeasurable
      _ = ∫⁻ u, (if u ∈ Set.Ioc b t then ∫⁻ s in Set.Ioc b u, A s * F u else 0) := by
          refine lintegral_congr fun u => ?_
          exact hinner_s u
      _ = ∫⁻ u in Set.Ioc b t, ∫⁻ s in Set.Ioc b u, A s * F u := by
          simpa only [Set.indicator] using lintegral_indicator measurableSet_Ioc
            (fun u => ∫⁻ s in Set.Ioc b u, A s * F u)
  have hpoint : ∀ u ∈ Set.Ioc b t,
      w u * F u + ∫⁻ s in Set.Ioc b u, A s * F u = (p t b) ^ 2 * F u := by
    intro u hu
    have hbu : b ≤ u := le_of_lt hu.1
    have hut : u ≤ t := hu.2
    have hval : ∫⁻ s in Set.Ioc b u, A s * F u =
        (∫⁻ s in Set.Ioc b u, A s) * F u := by
      rw [lintegral_mul_const (μ := volume.restrict (Set.Ioc b u)) (r := F u) hA_meas]
    have hsum : w u + (∫⁻ s in Set.Ioc b u, A s) = (p t b) ^ 2 := by
      simpa only [w, A] using weight_add_integral_eq (t := t) (b := b) (u := u) hbu hut
    rw [hval, ← add_mul, hsum]
  have hI1' : (∫⁻ s in Set.Ioc b t, (e b s * (p t s) ^ 2) * F s)
      = ∫⁻ u in Set.Ioc b t, w u * F u := rfl
  calc (∫⁻ s in Set.Ioc b t, (e b s * (p t s) ^ 2) * F s) +
        (∫⁻ s in Set.Ioc b t, (2 * (1 - p t s) * (e b s * (p t s) ^ 2)) *
          (∫⁻ u in Set.Ioc s t, F u))
      = (∫⁻ u in Set.Ioc b t, w u * F u) +
          (∫⁻ u in Set.Ioc b t, ∫⁻ s in Set.Ioc b u, A s * F u) := by
        rw [hI1', hI2_eq]
    _ = ∫⁻ u in Set.Ioc b t, (w u * F u + ∫⁻ s in Set.Ioc b u, A s * F u) := by
        rw [← lintegral_add_left (μ := volume.restrict (Set.Ioc b t))
          (f := fun u => w u * F u)
          (g := fun u => ∫⁻ s in Set.Ioc b u, A s * F u) (hw_meas.mul hF)]
    _ = ∫⁻ u in Set.Ioc b t, (p t b) ^ 2 * F u := by
        refine setLIntegral_congr_fun measurableSet_Ioc hpoint
    _ = (p t b) ^ 2 * (∫⁻ u in Set.Ioc b t, F u) := by
        rw [lintegral_const_mul (μ := volume.restrict (Set.Ioc b t)) _ hF]

/-- Total mass of the weighted Brownian Yule trajectory law, and its decomposition at the first
split. -/
theorem weightedTrajectoryLaw_univ_and_first_split (t : ℝ≥0) (b : ℝ) (hb : 0 ≤ b) (ht : b ≤ t) (x : E)
    {B : Set Z} (hm : MeasurableSet B) :
    weightedTrajectoryLaw t b x Set.univ = p t b ∧
      weightedTrajectoryLaw t b x B = e b t * N b t x B +
        ∫⁻ s in Set.Ioc b (t : ℝ), e b s *
          (J b s (fun y => weightedTrajectoryLaw t s y ∗ weightedTrajectoryLaw t s y) x B +
            2 * (1 - p t s) * J b s (weightedTrajectoryLaw t s) x B) := by
  classical
  constructor
  · have := TimedBirths.isProbabilityMeasure_trajectoryLaw t b x
    simp [weightedTrajectoryLaw, Measure.smul_apply]
  · set n : ℝ≥0∞ := N b t x B with hn
    set F : ℝ → ℝ≥0∞ := fun u => J b u (fun y => trajectoryLaw t u y ∗ trajectoryLaw t u y) x B with hF_def
    have hF : Measurable F := by
      rw [hF_def]
      exact measurable_F t b x hm
    have hYfirst : trajectoryLaw t b x B = p t b * (n + ∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
      rw [hn, hF_def]
      exact (TimedBirths.trajectoryLaw_univ_and_first_split t b ht x hm).2
    have hVb : weightedTrajectoryLaw t b x B = (p t b) ^ 2 * (n + ∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
      rw [V_apply, hYfirst]
      ring
    let w : ℝ → ℝ≥0∞ := fun s => e b s * (p t s) ^ 2
    let A : ℝ → ℝ≥0∞ := fun s => 2 * (1 - p t s) * w s
    have hp_meas : Measurable fun s : ℝ => p t s := by
      unfold p
      measurability
    have he_meas : Measurable fun s : ℝ => e b s := by
      unfold e
      measurability
    have hw_meas : Measurable w := by
      have h : Measurable fun s : ℝ => e b s * (p t s * p t s) :=
        he_meas.mul (hp_meas.mul hp_meas)
      convert h using 1
      ext s
      ring
    have h1 : Measurable (fun _ : ℝ => (1 : ℝ≥0∞)) := measurable_const
    have h2 : Measurable (fun _ : ℝ => (2 : ℝ≥0∞)) := measurable_const
    have hA_meas : Measurable A := (h2.mul (h1.sub hp_meas)).mul hw_meas
    have hIoc_eq : ∫⁻ s in Set.Ioc b (t : ℝ), e b s *
          (J b s (fun y => weightedTrajectoryLaw t s y ∗ weightedTrajectoryLaw t s y) x B +
            2 * (1 - p t s) * J b s (weightedTrajectoryLaw t s) x B)
        = ∫⁻ s in Set.Ioc b (t : ℝ),
            (w s * F s + A s * (n + ∫⁻ u in Set.Ioc s (t : ℝ), F u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc ?_
      intro s hs
      have hbs : b ≤ s := le_of_lt hs.1
      have hst : s ≤ (t : ℝ) := hs.2
      have hA := J_V_conv_apply t b s x B
      have hB := J_V_apply t b s x B
      have hC : J b s (fun y => trajectoryLaw t s y) x B =
          p t s * (n + ∫⁻ u in Set.Ioc s (t : ℝ), F u) := by
        rw [hn, hF_def]
        exact J_Y_first t b s hb hbs hst x hm
      dsimp only
      rw [hA, hB, hC]
      simp only [w, A]
      ring
    have hsplit : ∫⁻ s in Set.Ioc b (t : ℝ),
          (w s * F s + A s * (n + ∫⁻ u in Set.Ioc s (t : ℝ), F u))
        = (∫⁻ s in Set.Ioc b (t : ℝ), w s * F s) +
          ((∫⁻ s in Set.Ioc b (t : ℝ), A s * n) +
            (∫⁻ s in Set.Ioc b (t : ℝ), A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))) := by
      have hpoint : ∀ s ∈ Set.Ioc b (t : ℝ),
          w s * F s + A s * (n + ∫⁻ u in Set.Ioc s (t : ℝ), F u)
          = w s * F s + (A s * n + A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u)) := by
        intro s hs
        rw [mul_add]
      have hwF_meas : Measurable fun s : ℝ => w s * F s := hw_meas.mul hF
      rw [setLIntegral_congr_fun measurableSet_Ioc hpoint]
      rw [lintegral_add_left (μ := volume.restrict (Set.Ioc b (t : ℝ)))
        (f := fun s => w s * F s)
        (g := fun s => A s * n + A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))
        hwF_meas]
      rw [lintegral_add_left (μ := volume.restrict (Set.Ioc b (t : ℝ)))
        (f := fun s => A s * n)
        (g := fun s => A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))
        (hA_meas.mul measurable_const)]
    have hconst : e b t * n + (∫⁻ s in Set.Ioc b (t : ℝ), A s * n) = (p t b) ^ 2 * n := by
      have hcomm : ∫⁻ s in Set.Ioc b (t : ℝ), A s * n =
          n * (∫⁻ s in Set.Ioc b (t : ℝ), A s) := by
        calc ∫⁻ s in Set.Ioc b (t : ℝ), A s * n
            = ∫⁻ s in Set.Ioc b (t : ℝ), n * A s := by
              refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => mul_comm _ _
          _ = n * (∫⁻ s in Set.Ioc b (t : ℝ), A s) := by
              rw [lintegral_const_mul (μ := volume.restrict (Set.Ioc b (t : ℝ))) _ hA_meas]
      have hweight : e b t + (∫⁻ s in Set.Ioc b (t : ℝ), A s) = (p t b) ^ 2 := by
        have h := weight_add_integral_eq (t := (t : ℝ)) (b := b) (u := (t : ℝ)) ht le_rfl
        simpa only [w, A, p_self, one_pow, mul_one] using h
      rw [hcomm, mul_comm n (∫⁻ s in Set.Ioc b (t : ℝ), A s), ← add_mul, hweight]
    have hbranch : (∫⁻ s in Set.Ioc b (t : ℝ), w s * F s) +
          (∫⁻ s in Set.Ioc b (t : ℝ), A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))
          = (p t b) ^ 2 * (∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
      simpa only [w, A] using weight_mul_lintegral_add (t := (t : ℝ)) (b := b) hF
    have hmain : e b t * n + ∫⁻ s in Set.Ioc b (t : ℝ),
          (w s * F s + A s * (n + ∫⁻ u in Set.Ioc s (t : ℝ), F u))
        = (p t b) ^ 2 * (n + ∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
      rw [hsplit]
      calc e b t * n + ((∫⁻ s in Set.Ioc b (t : ℝ), w s * F s) +
              ((∫⁻ s in Set.Ioc b (t : ℝ), A s * n) +
                (∫⁻ s in Set.Ioc b (t : ℝ), A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))))
          = (e b t * n + (∫⁻ s in Set.Ioc b (t : ℝ), A s * n)) +
              ((∫⁻ s in Set.Ioc b (t : ℝ), w s * F s) +
                (∫⁻ s in Set.Ioc b (t : ℝ), A s * (∫⁻ u in Set.Ioc s (t : ℝ), F u))) := by
            ring
        _ = (p t b) ^ 2 * n + (p t b) ^ 2 * (∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
            rw [hconst, hbranch]
        _ = (p t b) ^ 2 * (n + ∫⁻ s in Set.Ioc b (t : ℝ), F s) := by
            ring
    rw [hIoc_eq, hmain, ← hVb]

end Kallenberg.Internal.ParticleSystems.RenewalWeights
