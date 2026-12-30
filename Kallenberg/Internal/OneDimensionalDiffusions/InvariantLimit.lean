/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ShiftDistance
-- `import all` for the private `shiftKernel`
import all Kallenberg.Internal.OneDimensionalDiffusions.ShiftDistance
public import Kallenberg.Internal.OneDimensionalDiffusions.ExtendedFamily
-- `import all` for the private `IsExtension.ae_eval_zero`, `IsExtension.ae_mem_closure`, `notMem_of_entrance`, `not_entrance_of_interior`
import all Kallenberg.Internal.OneDimensionalDiffusions.ExtendedFamily
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.ErgodicTheory.ResolventEquation
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences
import Mathlib.Topology.Metrizable.Urysohn

/-! # Auxiliary results: Nonzero stationary limit on the closure

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- The embedded interval `I` is Borel measurable when it is order-connected with nonempty interior.
-/
private lemma measurableSet_coe_image_I {I : Set ℝ} (hI : I.OrdConnected) (hne : (interior I).Nonempty) :
    MeasurableSet ((↑) '' I : Set EReal) := by
  obtain ⟨a, b, _, hcl, hint, -, -⟩ := IntervalEnds.ends hI hne
  have hsub1 : ((↑) '' interior I : Set EReal) ⊆ ((↑) '' I : Set EReal) := Set.image_mono interior_subset
  have hsub2 : ((↑) '' I : Set EReal) ⊆ Set.Icc a b := by
    rw [← hcl]
    exact subset_closure
  have heq : ((↑) '' I : Set EReal) = Set.Ioo a b ∪ (((↑) '' I : Set EReal) ∩ {a, b}) := by
    apply Set.Subset.antisymm
    · intro x hx
      have hxIcc := hsub2 hx
      rcases eq_or_lt_of_le hxIcc.1 with hxa | hxa
      · refine Or.inr ⟨hx, ?_⟩
        rw [← hxa]; simp
      · rcases eq_or_lt_of_le hxIcc.2 with hxb | hxb
        · refine Or.inr ⟨hx, ?_⟩
          rw [← hxb]; simp
        · exact Or.inl ⟨hxa, hxb⟩
    · intro x hx
      rcases hx with hx | hx
      · exact hsub1 (by rwa [hint])
      · exact hx.1
  rw [heq]
  refine (measurableSet_Ioo (a := a) (b := b)).union ?_
  exact (Set.toFinite ({a, b} : Set EReal)).subset Set.inter_subset_right |>.measurableSet

/-- An element of the embedded interval has a real part in the interval. -/
private lemma toReal_mem_of_mem_image_coe {I : Set ℝ} {e : EReal}
    (he : e ∈ ((↑) '' I : Set EReal)) : e.toReal ∈ I := by
  obtain ⟨y, hy, rfl⟩ := he
  simpa using hy

/-- An element of the embedded interval is the embedding of its real part. -/
private lemma coe_toReal_of_mem_image_coe {I : Set ℝ} {e : EReal}
    (he : e ∈ ((↑) '' I : Set EReal)) : ((e.toReal : ℝ) : EReal) = e := by
  obtain ⟨y, _, rfl⟩ := he
  simp

/-- The state of a path at a fixed time, viewed as an element of `I`, with a default value outside
the embedded interval. -/
private noncomputable def stateInI {I : Set ℝ} {x : ℝ} (hx : x ∈ I) (t : ℝ≥0) (ω : ContinuousPath EReal) : I := by
  classical
  exact if h : ω.1 t ∈ ((↑) '' I : Set EReal) then
    ⟨(ω.1 t).toReal, toReal_mem_of_mem_image_coe h⟩
  else ⟨x, hx⟩

/-- The state in `I` of a path at a fixed time is measurable. -/
private lemma measurable_stateInI {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x : ℝ}
    (hP : IsRegularDiffusion I P) (hx : x ∈ I) (t : ℝ≥0) :
    Measurable (stateInI (I := I) (x := x) hx t) := by
  classical
  have hA : MeasurableSet ((↑) '' I : Set EReal) :=
    measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  have hreal : Measurable fun ω : ContinuousPath EReal ↦ (stateInI (I := I) (x := x) hx t ω : ℝ) := by
    have h1 : Measurable fun ω : ContinuousPath EReal ↦ (ω.1 t).toReal :=
      measurable_ereal_toReal.comp (TimeValues.measurable_continuousPath_eval_EReal t)
    have h2 : Measurable fun ω : ContinuousPath EReal ↦
        if ω.1 t ∈ ((↑) '' I : Set EReal) then (ω.1 t).toReal else x :=
      Measurable.ite (hA.preimage (TimeValues.measurable_continuousPath_eval_EReal t)) h1 measurable_const
    convert h2 using 1
    funext ω
    by_cases h : ω.1 t ∈ ((↑) '' I : Set EReal)
    · simp [stateInI, h]
    · simp [stateInI, h]
  exact hreal.subtype_mk

/-- Under the diffusion started in `I`, the state at a fixed time lies in the embedded interval
almost surely. -/
private lemma stateInI_coe_ae {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x : ℝ}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hx : x ∈ I) (t : ℝ≥0) :
    ∀ᵐ ω ∂P (x : EReal), ((stateInI (I := I) (x := x) hx t ω : ℝ) : EReal) = ω.1 t := by
  filter_upwards [NaturalReturn.confined hP hr hx] with ω hω
  have hmem : ω.1 t ∈ ((↑) '' I : Set EReal) := hω t
  have hval : (stateInI (I := I) (x := x) hx t ω : ℝ) = (ω.1 t).toReal := by
    simp [stateInI, hmem]
  rw [hval, coe_toReal_of_mem_image_coe hmem]

/-- Under the diffusion started in `I`, the shifted path is obtained by restarting at the current
state. -/
private lemma map_shift_eq_bind_stateInI {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {x : ℝ}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hx : x ∈ I) (t : ℝ≥0) :
    (P (x : EReal)).map (ContinuousPath.shift t) =
      ((P (x : EReal)).map (stateInI (I := I) (x := x) hx t)).bind (shiftKernel I P) := by
  have : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  have hfam : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift P := Restart.family hP.toIsDiffusion
  have hmap : (P (x : EReal)).map (ContinuousPath.shift t) =
      ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind P := by
    have h := Kallenberg.Internal.ErgodicTheory.map_shift_bind (P := P) (𝓕 := Filtration.pathRightCont Continuous)
      (X := fun s (ω : ContinuousPath EReal) ↦ ω.1 s) (θ := ContinuousPath.shift)
      ((hfam.adapted t).mono (Filtration.le (Filtration.pathRightCont Continuous) t) le_rfl)
      (hfam.measurable_shift t) (fun x B hB ↦ hfam.condProb_shift x t hB) (Measure.dirac (x : EReal))
    rw [Measure.dirac_bind P.measurable] at h
    rw [Measure.dirac_bind (P.map (fun ω : ContinuousPath EReal ↦ ω.1 t)).measurable] at h
    rw [Kernel.map_apply P (TimeValues.measurable_continuousPath_eval_EReal t)] at h
    exact h
  rw [hmap]
  have h1 : ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind P =
      (P (x : EReal)).bind (fun ω : ContinuousPath EReal ↦ P (ω.1 t)) := by
    rw [Measure.bind_map (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable P.measurable.aemeasurable]
  rw [h1]
  have h2 : ((P (x : EReal)).map (stateInI (I := I) (x := x) hx t)).bind (shiftKernel I P) =
      (P (x : EReal)).bind (fun ω : ContinuousPath EReal ↦
        P ((stateInI (I := I) (x := x) hx t ω : ℝ) : EReal)) := by
    rw [Measure.bind_map (measurable_stateInI hP hx t).aemeasurable (shiftKernel I P).aemeasurable]
    rfl
  rw [h2]
  refine Measure.bind_congr_right ?_
  filter_upwards [stateInI_coe_ae hP hr hx t] with ω hω
  rw [hω]

/-- The integral against a bind of a bounded measurable real function is the double integral. -/
private lemma integral_bind_of_bounded {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {κ : Kernel α β} [IsMarkovKernel κ]
    {g : β → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ y, g y ∂(μ.bind κ) = ∫ x, ∫ y, g y ∂κ x ∂μ := by
  have hν : IsProbabilityMeasure (μ.bind κ) :=
    isProbabilityMeasure_bind κ.aemeasurable (Eventually.of_forall fun _ => inferInstance)
  have hC0 : 0 ≤ C := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ
    obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure (κ x)
    exact (abs_nonneg (g y)).trans (hC y)
  let g' : β → ℝ := fun y ↦ g y + C
  have hg' : Measurable g' := hg.add measurable_const
  have hg'0 : ∀ y, 0 ≤ g' y := fun y ↦ by
    have h := (abs_le.mp (hC y)).1
    dsimp [g']
    linarith [h, hC0]
  have hg'C : ∀ y, |g' y| ≤ 2 * C := fun y ↦ by
    calc |g' y| = |g y + C| := rfl
      _ ≤ |g y| + |C| := abs_add_le _ _
      _ = |g y| + C := by rw [abs_of_nonneg hC0]
      _ ≤ C + C := by linarith [hC y]
      _ = 2 * C := by ring
  have hint (ν : Measure β) [IsProbabilityMeasure ν] : Integrable g ν :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hC y)
  have hint' (ν : Measure β) [IsProbabilityMeasure ν] : Integrable g' ν :=
    Integrable.of_bound hg'.aestronglyMeasurable (2 * C) (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact hg'C y)
  have hintκ : ∀ x, Integrable g' (κ x) := fun x => hint' (κ x)
  have hintμ' : Integrable (fun x ↦ ∫ y, g' y ∂κ x) μ := by
    refine Integrable.of_bound hg'.stronglyMeasurable.integral_kernel.aestronglyMeasurable (2 * C) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := g') (C := 2 * C)
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hg'C y)
    simpa [probReal_univ] using h
  have hkey : ENNReal.ofReal (∫ y, g' y ∂(μ.bind κ)) =
      ENNReal.ofReal (∫ x, ∫ y, g' y ∂κ x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint' (μ.bind κ)) (Eventually.of_forall hg'0)]
    rw [Measure.lintegral_bind κ.aemeasurable (hg'.ennreal_ofReal.aemeasurable)]
    have hinner : (fun x => ∫⁻ y, ENNReal.ofReal (g' y) ∂κ x) =
        fun x => ENNReal.ofReal (∫ y, g' y ∂κ x) := by
      funext x
      exact (ofReal_integral_eq_lintegral_ofReal (hintκ x) (Eventually.of_forall hg'0)).symm
    rw [hinner]
    exact (ofReal_integral_eq_lintegral_ofReal hintμ'
      (Eventually.of_forall fun x => integral_nonneg fun y => hg'0 y)).symm
  have hreal : ∫ y, g' y ∂(μ.bind κ) = ∫ x, ∫ y, g' y ∂κ x ∂μ := by
    have h1 : (ENNReal.ofReal (∫ y, g' y ∂(μ.bind κ))).toReal = ∫ y, g' y ∂(μ.bind κ) :=
      ENNReal.toReal_ofReal (integral_nonneg fun y => hg'0 y)
    have h2 : (ENNReal.ofReal (∫ x, ∫ y, g' y ∂κ x ∂μ)).toReal =
        ∫ x, ∫ y, g' y ∂κ x ∂μ :=
      ENNReal.toReal_ofReal (integral_nonneg fun x => integral_nonneg fun y => hg'0 y)
    rw [← h1, ← h2, hkey]
  have hsub : g = fun y => g' y - C := by funext y; simp [g']
  have hL : ∫ y, g y ∂(μ.bind κ) = ∫ y, g' y ∂(μ.bind κ) - C := by
    rw [hsub, integral_sub (hint' (μ.bind κ)) (integrable_const C), integral_const]
    simp [probReal_univ]
  have hR : ∫ x, ∫ y, g y ∂κ x ∂μ = (∫ x, ∫ y, g' y ∂κ x ∂μ) - C := by
    have hpt : ∀ x, ∫ y, g y ∂κ x = (∫ y, g' y ∂κ x) - C := by
      intro x
      rw [hsub, integral_sub (hintκ x) (integrable_const C), integral_const]
      simp [probReal_univ]
    simp_rw [hpt]
    rw [integral_sub hintμ' (integrable_const C), integral_const]
    simp [probReal_univ]
  rw [hL, hR, hreal]

/-- The Markov property at a fixed time for the extended kernel `Q`: the mean of `f` at time `h`
after a shift by `t` equals the mean of `f` at time `t + h`. -/
private lemma integral_obs_shift_eq {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (f : C(EReal, ℝ)) (h t : ℝ≥0) (x : EReal) :
    ∫ ω, StateContinuity.obs Q f h (ω.1 t) ∂Q x = ∫ ω, f (ω.1 (t + h)) ∂Q x := by
  have : IsMarkovKernel Q := hQ.isMarkovKernel
  let g : ContinuousPath EReal → ℝ := fun w ↦ f (w.1 h)
  have hg : Measurable g := f.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal h)
  let C : ℝ := ‖BoundedContinuousFunction.mkOfCompact f‖
  have hC : ∀ y : EReal, |f y| ≤ C := fun y ↦ by
    have h := BoundedContinuousFunction.norm_coe_le_norm (BoundedContinuousFunction.mkOfCompact f) y
    simpa [C, Real.norm_eq_abs, BoundedContinuousFunction.mkOfCompact_apply] using h
  have hgC : ∀ w : ContinuousPath EReal, |g w| ≤ C := fun w ↦ hC (w.1 h)
  have hobs_meas : StronglyMeasurable (StateContinuity.obs Q f h) :=
    hg.stronglyMeasurable.integral_kernel (κ := Q)
  have hX : Measurable fun ω : ContinuousPath EReal ↦ ω.1 t :=
    (hQ.adapted t).mono (Filtration.le (Filtration.pathRightCont Continuous) t) le_rfl
  have hmap := Kallenberg.Internal.ErgodicTheory.map_shift_bind (P := Q) (𝓕 := Filtration.pathRightCont Continuous)
    (X := fun s (ω : ContinuousPath EReal) ↦ ω.1 s) (θ := ContinuousPath.shift)
    hX (hQ.measurable_shift t) (fun z B hB ↦ hQ.condProb_shift z t hB) (Measure.dirac x)
  rw [Measure.dirac_bind Q.measurable] at hmap
  rw [Measure.dirac_bind (Q.map (fun ω : ContinuousPath EReal ↦ ω.1 t)).measurable] at hmap
  rw [Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal t)] at hmap
  have hint_shift : Integrable g ((Q x).map (ContinuousPath.shift t)) :=
    Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]; exact hgC w)
  have hint_bind : Integrable g (((Q x).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind Q) := by
    have hprob : IsProbabilityMeasure (((Q x).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind Q) :=
      isProbabilityMeasure_bind Q.aemeasurable (Eventually.of_forall fun _ => inferInstance)
    exact Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs]; exact hgC w)
  have hL : ∫ w, g w ∂((Q x).map (ContinuousPath.shift t)) = ∫ ω, f (ω.1 (h + t)) ∂Q x := by
    rw [integral_map (hQ.measurable_shift t).aemeasurable hg.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [g, ContinuousPath.shift, MeasureTheory.shiftPath]
  have hR : ∫ w, g w ∂(((Q x).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind Q) =
      ∫ ω, StateContinuity.obs Q f h (ω.1 t) ∂Q x := by
    rw [integral_bind_of_bounded hg hgC]
    change ∫ z, StateContinuity.obs Q f h z ∂((Q x).map (fun ω : ContinuousPath EReal ↦ ω.1 t)) =
      ∫ ω, StateContinuity.obs Q f h (ω.1 t) ∂Q x
    rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal t).aemeasurable hobs_meas.aestronglyMeasurable]
  have heq : ∫ w, g w ∂((Q x).map (ContinuousPath.shift t)) =
      ∫ w, g w ∂(((Q x).map (fun ω : ContinuousPath EReal ↦ ω.1 t)).bind Q) := by
    rw [hmap]
  have hLR : ∫ ω, StateContinuity.obs Q f h (ω.1 t) ∂Q x = ∫ ω, f (ω.1 (h + t)) ∂Q x := by
    rw [← hR, ← heq, hL]
  rw [add_comm h t] at hLR
  exact hLR

/-- A continuous function on the compact extended line is bounded by the norm of its
bounded-continuous version. -/
private lemma abs_obs_le {Q : Kernel EReal (ContinuousPath EReal)} [IsMarkovKernel Q]
    (f : C(EReal, ℝ)) (h : ℝ≥0) (z : EReal) :
    |StateContinuity.obs Q f h z| ≤ ‖BoundedContinuousFunction.mkOfCompact f‖ := by
  have hC : ∀ w : ContinuousPath EReal, ‖f (w.1 h)‖ ≤ ‖BoundedContinuousFunction.mkOfCompact f‖ := fun w ↦
    BoundedContinuousFunction.norm_coe_le_norm (BoundedContinuousFunction.mkOfCompact f) (w.1 h)
  have h := norm_integral_le_of_norm_le_const (μ := Q z) (f := fun w : ContinuousPath EReal ↦ f (w.1 h))
    (C := ‖BoundedContinuousFunction.mkOfCompact f‖) (Eventually.of_forall hC)
  simpa [StateContinuity.obs, probReal_univ, Real.norm_eq_abs] using h

/-- A continuous function on `[a, b]` is extended to a bounded continuous function on `EReal` by
clamping. -/
private lemma exists_clamped_obs_bcf {Q : Kernel EReal (ContinuousPath EReal)}
    (f : C(EReal, ℝ)) (h : ℝ≥0) {a b : EReal} (hab : a < b)
    (hcont : ContinuousOn (StateContinuity.obs Q f h) (Set.Icc a b)) :
    ∃ G : EReal →ᵇ ℝ, (∀ z ∈ Set.Icc a b, G z = StateContinuity.obs Q f h z) ∧
      (∀ z, G z = StateContinuity.obs Q f h (max a (min b z))) := by
  let J : EReal → EReal := fun z ↦ max a (min b z)
  have hJcont : Continuous J := by fun_prop
  have hJmem : ∀ z, J z ∈ Set.Icc a b := fun z =>
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hJid : ∀ z ∈ Set.Icc a b, J z = z := fun z hz => by
    simp [J, min_eq_right hz.2, max_eq_right hz.1]
  have hGcont : Continuous fun z ↦ StateContinuity.obs Q f h (J z) :=
    hcont.comp_continuous hJcont hJmem
  let G : EReal →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨fun z ↦ StateContinuity.obs Q f h (J z), hGcont⟩
  refine ⟨G, fun z hz => ?_, fun z => rfl⟩
  change StateContinuity.obs Q f h (J z) = StateContinuity.obs Q f h z
  rw [hJid z hz]

/-- From positive recurrence, there are a state `x ∈ I`, a compact `K ⊆ I`, and a sequence of times
tending to infinity along which the law of `X_t` puts at least `δ > 0` mass on the embedded `K`. -/
private lemma exists_sequence_of_not_nullRecurrent {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hr : IsPositiveRecurrentDiffusion I P) :
    ∃ (x : ℝ) (K : Set ℝ) (δ : ℝ≥0∞) (t : ℕ → ℝ≥0),
      x ∈ I ∧ K ⊆ I ∧ IsCompact K ∧ 0 < δ ∧ Tendsto t atTop atTop ∧
        ∀ n, δ ≤ P (x : EReal) {ω | ω.1 (t n) ∈ ((↑) '' K : Set EReal)} := by
  have hnot : ¬ ∀ x ∈ I, ∀ K ⊆ I, IsCompact K →
      Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | ω.1 t ∈ ((↑) '' K : Set EReal)}) atTop (𝓝 0) := by
    intro hall
    exact hr.not_isNullRecurrentDiffusion ⟨hr.isRecurrentDiffusion, hall⟩
  push Not at hnot
  obtain ⟨x, hx, K, hKI, hK, hg⟩ := hnot
  have hex : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ T : ℝ≥0, ∃ t ≥ T,
      ε ≤ P (x : EReal) {ω | ω.1 t ∈ ((↑) '' K : Set EReal)} := by
    by_contra h
    push Not at h
    refine hg (ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_)
    obtain ⟨T, hT⟩ := h ε hε
    refine ⟨T, fun t ht => le_of_lt (hT t ht)⟩
  obtain ⟨ε, hε0, hε⟩ := hex
  let step : ℝ≥0 → ℝ≥0 := fun prev => Classical.choose (hε (prev + 1))
  let t : ℕ → ℝ≥0 := fun n => Nat.rec (Classical.choose (hε 0)) (fun _ prev => step prev) n
  have ht_step (n : ℕ) : t (n + 1) = step (t n) := rfl
  have ht_gt (n : ℕ) : ε ≤ P (x : EReal) {ω | ω.1 (t n) ∈ ((↑) '' K : Set EReal)} := by
    cases n with
    | zero => exact (Classical.choose_spec (hε 0)).2
    | succ n => rw [ht_step n]; exact (Classical.choose_spec (hε (t n + 1))).2
  have ht_step_ge (n : ℕ) : t n + 1 ≤ t (n + 1) := by
    rw [ht_step n]
    exact (Classical.choose_spec (hε (t n + 1))).1
  have ht_ge_nat : ∀ n : ℕ, (n : ℝ≥0) ≤ t n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc ((n + 1 : ℕ) : ℝ≥0) = (n : ℝ≥0) + 1 := by norm_num
        _ ≤ t n + 1 := add_le_add ih le_rfl
        _ ≤ t (n + 1) := ht_step_ge n
  have ht_tendsto : Tendsto t atTop atTop :=
    tendsto_atTop_mono ht_ge_nat tendsto_natCast_atTop_atTop
  exact ⟨x, K, ε, t, hx, hKI, hK, hε0, ht_tendsto, ht_gt⟩

/-- There are points `t ∈ (0, h)` arbitrarily close to `h`. -/
private lemma exists_mem_Ioo_dist_lt {h : ℝ≥0} {ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ≥0) h, dist t h < ε := by
  let ε' : ℝ≥0 := ⟨ε, hε.le⟩
  let δ : ℝ≥0 := min (h / 2) (ε' / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hh) (half_pos (show (0 : ℝ≥0) < ε' from hε))
  have hδ_le_h : δ ≤ h / 2 := min_le_left _ _
  have hδ_lt_h : δ < h := lt_of_le_of_lt hδ_le_h (half_lt_self hh)
  have hδ_lt_ε : (δ : ℝ) < ε := by
    have h1 : δ ≤ ε' / 2 := min_le_right _ _
    have h2 : (ε' / 2 : ℝ≥0) < ε' := half_lt_self (show (0 : ℝ≥0) < ε' from hε)
    have h3 : (δ : ℝ) ≤ ((ε' / 2 : ℝ≥0) : ℝ) := by exact_mod_cast h1
    have h4 : ((ε' / 2 : ℝ≥0) : ℝ) < (ε' : ℝ) := by exact_mod_cast h2
    have h5 : (ε' : ℝ) = ε := rfl
    linarith
  refine ⟨h - δ, ⟨tsub_pos_of_lt hδ_lt_h, tsub_lt_self hh hδ0⟩, ?_⟩
  rw [NNReal.dist_eq, NNReal.coe_sub hδ_lt_h.le]
  have : (h : ℝ) - ((δ : ℝ)) - (h : ℝ) = -(δ : ℝ) := by ring
  rw [this, abs_neg, abs_of_nonneg (NNReal.coe_nonneg δ)]
  exact hδ_lt_ε

/-- A continuous path started at an endpoint `e ∈ {a, b}`, which stays in `[a, b] \ {e}` at positive
times, meets the open interval `(a, b)` at a positive rational time before `h`. -/
private lemma exists_rat_mem_Ioo_of_entrance_path {a b e : EReal} (hab : a < b)
    (he : e ∈ ({a, b} : Set EReal)) {w : ContinuousPath EReal} (h0 : w.1 0 = e)
    (hpos : ∀ t : ℝ≥0, 0 < t → w.1 t ∈ Set.Icc a b ∧ w.1 t ≠ e)
    {h : ℝ≥0} (hh : 0 < h) :
    ∃ (q : ℚ) (s : ℝ≥0), 0 < q ∧ (s : ℝ) = (q : ℝ) ∧ s < h ∧ w.1 s ∈ Set.Ioo a b := by
  have hU_open : IsOpen {t : ℝ≥0 | w.1 t ∈ Set.Ioo a b} := isOpen_Ioo.preimage w.2
  have hex_t : ∃ t ∈ Set.Ioo (0 : ℝ≥0) h, w.1 t ∈ Set.Ioo a b := by
    by_cases hwh : w.1 h ∈ Set.Ioo a b
    · obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.1 hU_open h hwh
      obtain ⟨t, ht, hdist⟩ := exists_mem_Ioo_dist_lt hh hε0
      exact ⟨t, ht, hball hdist⟩
    · have hwh_mem : w.1 h ∈ ({a, b} : Set EReal) := by
        obtain ⟨hwhIcc, hwhne⟩ := hpos h hh
        rcases eq_or_lt_of_le hwhIcc.1 with h1 | h1
        · exact Or.inl h1.symm
        · rcases eq_or_lt_of_le hwhIcc.2 with h2 | h2
          · exact Or.inr h2
          · exact absurd ⟨h1, h2⟩ hwh
      have hwhne : w.1 h ≠ e := (hpos h hh).2
      let t₀ : ℝ≥0 := h / 2
      have ht₀_pos : 0 < t₀ := half_pos hh
      have ht₀_lt_h : t₀ < h := half_lt_self hh
      obtain ⟨ht₀Icc, ht₀ne⟩ := hpos t₀ ht₀_pos
      by_cases hwt₀ : w.1 t₀ ∈ Set.Ioo a b
      · exact ⟨t₀, ⟨ht₀_pos, ht₀_lt_h⟩, hwt₀⟩
      · have hwt₀_mem : w.1 t₀ ∈ ({a, b} : Set EReal) := by
          rcases eq_or_lt_of_le ht₀Icc.1 with h1 | h1
          · exact Or.inl h1.symm
          · rcases eq_or_lt_of_le ht₀Icc.2 with h2 | h2
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ hwt₀
        have hwt₀_eq : w.1 t₀ = w.1 h := by
          have h1u : w.1 t₀ = a ∨ w.1 t₀ = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hwt₀_mem
          have h2u : w.1 h = a ∨ w.1 h = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hwh_mem
          have heu : e = a ∨ e = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he
          rcases heu with hea | heb
          · rw [hea] at ht₀ne hwhne
            rcases h1u with h1 | h1
            · exact absurd h1 ht₀ne
            · rcases h2u with h2 | h2
              · exact absurd h2 hwhne
              · rw [h1, h2]
          · rw [heb] at ht₀ne hwhne
            rcases h1u with h1 | h1
            · rcases h2u with h2 | h2
              · rw [h1, h2]
              · exact absurd h2 hwhne
            · exact absurd h1 ht₀ne
        obtain ⟨c, hac, hcb⟩ := exists_between hab
        have hc_uIcc : c ∈ Set.uIcc (w.1 0) (w.1 t₀) := by
          rw [h0, hwt₀_eq]
          have h2u : w.1 h = a ∨ w.1 h = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hwh_mem
          have heu : e = a ∨ e = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he
          rcases heu with hea | heb
          · rw [hea] at hwhne ⊢
            rcases h2u with h1 | h1
            · exact absurd h1 hwhne
            · rw [h1, Set.uIcc_of_le hab.le]
              exact ⟨hac.le, hcb.le⟩
          · rw [heb] at hwhne ⊢
            rcases h2u with h1 | h1
            · rw [h1, Set.uIcc_of_ge hab.le]
              exact ⟨hac.le, hcb.le⟩
            · exact absurd h1 hwhne
        have hcont : ContinuousOn (fun t : ℝ≥0 ↦ w.1 t) (Set.uIcc (0 : ℝ≥0) t₀) :=
          w.2.continuousOn
        obtain ⟨t, ht, hwt⟩ := intermediate_value_uIcc hcont hc_uIcc
        change w.1 t = c at hwt
        have ht_Icc : t ∈ Set.Icc (0 : ℝ≥0) t₀ := by
          simpa [Set.uIcc_of_le ht₀_pos.le] using ht
        have ht_ne_zero : t ≠ 0 := by
          intro htz
          rw [htz, h0] at hwt
          have heu : e = a ∨ e = b := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using he
          rcases heu with hea | heb
          · rw [hea] at hwt
            exact (ne_of_lt hac) hwt
          · rw [heb] at hwt
            exact (ne_of_gt hcb) hwt
        have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne_zero)
        have ht_lt_h : t < h := lt_of_le_of_lt ht_Icc.2 ht₀_lt_h
        refine ⟨t, ⟨ht_pos, ht_lt_h⟩, ?_⟩
        rw [hwt]
        exact ⟨hac, hcb⟩
  obtain ⟨t, ⟨ht0, hth⟩, hwt⟩ := hex_t
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.1 hU_open t hwt
  let R : ℝ := min ((t : ℝ) + ε) (h : ℝ)
  have htR : (t : ℝ) < R := by
    apply lt_min
    · linarith
    · exact_mod_cast hth
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn htR
  have hq0_R : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg t) hq1
  have hq0 : 0 < q := by exact_mod_cast hq0_R
  let s : ℝ≥0 := ⟨(q : ℝ), hq0_R.le⟩
  have hs_coe : (s : ℝ) = (q : ℝ) := rfl
  have hs_lt_h : s < h := by
    have h1 : (s : ℝ) < (h : ℝ) := lt_of_lt_of_le (by rw [hs_coe]; exact hq2) (min_le_right _ _)
    exact_mod_cast h1
  have hdist : dist s t < ε := by
    rw [NNReal.dist_eq, abs_of_nonneg]
    · have h1 : (s : ℝ) < (t : ℝ) + ε :=
        lt_of_lt_of_le (by rw [hs_coe]; exact hq2) (min_le_left _ _)
      linarith [hq1]
    · rw [hs_coe]
      linarith [hq1]
  exact ⟨q, s, hq0, hs_coe, hs_lt_h, hball hdist⟩

/-- Under an entrance law at `e`, the state at any positive time lies almost surely in the embedded
interval. -/
private lemma measure_image_I_eq_one_of_entrance {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ_family : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQ_eq : ∀ z : EReal, ¬ IsEntranceBoundary I P z → Q z = P z)
    (hQ_entrance : ∀ e : EReal, IsEntranceBoundary I P e → ∀ᵐ w ∂Q e, ∀ t : ℝ≥0, 0 < t →
      w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e)
    {e : EReal} (he : IsEntranceBoundary I P e) {h : ℝ≥0} (hh : 0 < h) :
    Q e {w : ContinuousPath EReal | w.1 h ∈ ((↑) '' I : Set EReal)} = 1 := by
  have : IsMarkovKernel Q := hQ_family.isMarkovKernel
  let A : Set EReal := (↑) '' I
  have hA_meas : MeasurableSet A := measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hAint_meas : MeasurableSet ((↑) '' interior I : Set EReal) := by
    rw [hint]; exact measurableSet_Ioo
  have he_ab : e ∈ ({a, b} : Set EReal) := by
    rw [← hends]; exact he.mem_intervalEndpoints
  let S : Set (ContinuousPath EReal) := {w | w.1 h ∉ A}
  have hS_meas : MeasurableSet S := (TimeValues.measurable_continuousPath_eval_EReal h hA_meas).compl
  let R : Set ℚ := {q : ℚ | 0 < q ∧ (q : ℝ) < (h : ℝ)}
  let ratNN (q : R) : ℝ≥0 := ⟨(q.1 : ℝ), le_of_lt (by exact_mod_cast q.2.1)⟩
  let U : Set (ContinuousPath EReal) :=
    (⋃ q : R, {w : ContinuousPath EReal | w.1 (ratNN q) ∈ ((↑) '' interior I : Set EReal)}) ∩ S
  have hU_null : Q e U = 0 := by
    have hterm (q : R) : Q e ({w : ContinuousPath EReal | w.1 (ratNN q) ∈ ((↑) '' interior I : Set EReal)} ∩ S) = 0 := by
      let s : ℝ≥0 := ratNN q
      have hs0 : 0 < s := by
        change (0 : ℝ) < (q.1 : ℝ)
        exact_mod_cast q.2.1
      have hsh : s < h := by
        have h1 : (s : ℝ) < (h : ℝ) := by
          change (q.1 : ℝ) < (h : ℝ)
          exact q.2.2
        exact_mod_cast h1
      let As : Set (ContinuousPath EReal) :=
        {w : ContinuousPath EReal | w.1 s ∈ ((↑) '' interior I : Set EReal)}
      let Bs : Set (ContinuousPath EReal) := {v : ContinuousPath EReal | v.1 (h - s) ∉ A}
      have hAs_meas : MeasurableSet As := (TimeValues.measurable_continuousPath_eval_EReal s) hAint_meas
      have hAs_filt : MeasurableSet[Filtration.pathRightCont Continuous s] As :=
        (hQ_family.adapted s) hAint_meas
      have hBs_meas : MeasurableSet Bs := ((TimeValues.measurable_continuousPath_eval_EReal (h - s)) hA_meas).compl
      have hinner (w : ContinuousPath EReal) (hw : w ∈ As) :
          ∫⁻ v, Bs.indicator 1 v ∂Q (w.1 s) = 0 := by
        rw [lintegral_indicator_one hBs_meas]
        have hnotent : ¬ IsEntranceBoundary I P (w.1 s) :=
          ExtendedFamily.not_entrance_of_interior hP hw
        rw [hQ_eq (w.1 s) hnotent]
        obtain ⟨y, hy_int, hy_eq⟩ := hw
        have hyI : y ∈ I := interior_subset hy_int
        have hconf := NaturalReturn.confined hP hr hyI
        have hzero : P (w.1 s) {v : ContinuousPath EReal | v.1 (h - s) ∉ A} = 0 := by
          rw [← hy_eq]
          apply measure_eq_zero_iff_ae_notMem.2
          filter_upwards [hconf] with v hv hnot
          exact hnot (hv (h - s))
        exact hzero
      have hφ : Measurable[Filtration.pathRightCont Continuous s] (As.indicator (1 : ContinuousPath EReal → ℝ≥0∞)) :=
        measurable_const.indicator hAs_filt
      have hG : Measurable (Bs.indicator (1 : ContinuousPath EReal → ℝ≥0∞)) :=
        measurable_const.indicator hBs_meas
      have hshift := Kallenberg.Internal.ErgodicTheory.lintegral_mul_comp_shift (P := Q)
        (X := fun t (w : ContinuousPath EReal) ↦ w.1 t) (𝓕 := Filtration.pathRightCont Continuous)
        (θ := ContinuousPath.shift) hQ_family s hφ hG e
      have hRHS : ∫⁻ w, As.indicator 1 w *
          (∫⁻ v, Bs.indicator 1 v ∂Q (w.1 s)) ∂Q e = 0 := by
        rw [lintegral_eq_zero_iff]
        · refine Eventually.of_forall fun w => ?_
          by_cases hw : w ∈ As
          · simp [hw, hinner w hw]
          · simp [Set.indicator_of_notMem hw]
        · have hmeas_int : Measurable fun w : ContinuousPath EReal ↦
              ∫⁻ v, Bs.indicator 1 v ∂Q (w.1 s) :=
            (hG.lintegral_kernel (κ := Q)).comp
              ((hQ_family.adapted s).mono (Filtration.le (Filtration.pathRightCont Continuous) s) le_rfl)
          have hAs_ind : Measurable (As.indicator (1 : ContinuousPath EReal → ℝ≥0∞)) :=
            measurable_const.indicator hAs_meas
          exact hAs_ind.mul hmeas_int
      have hLHS : ∫⁻ w, As.indicator 1 w *
          Bs.indicator 1 (w.shift s) ∂Q e = Q e (As ∩ S) := by
        have hfun : (fun w : ContinuousPath EReal =>
            As.indicator 1 w * Bs.indicator 1 (w.shift s)) =
            (As ∩ S).indicator (1 : ContinuousPath EReal → ℝ≥0∞) := by
          funext w
          by_cases hw : w ∈ As
          · have hbs : w.shift s ∈ Bs ↔ w ∈ S := by
              simp only [Bs, S, Set.mem_ofPred_eq]
              have hshift_val : (w.shift s).1 (h - s) = w.1 h := by
                simp only [ContinuousPath.shift, MeasureTheory.shiftPath]
                exact congrArg w.1 (tsub_add_cancel_of_le hsh.le)
              rw [hshift_val]
            by_cases hwS : w ∈ S
            · have h1 : w.shift s ∈ Bs := hbs.mpr hwS
              simp [Set.mem_inter_iff, hw, hwS, h1]
            · have h1 : w.shift s ∉ Bs := fun h => hwS (hbs.mp h)
              simp [Set.mem_inter_iff, hwS, h1]
          · simp [Set.mem_inter_iff, hw]
        rw [hfun, lintegral_indicator_one (hAs_meas.inter hS_meas)]
      rw [hLHS, hRHS] at hshift
      simpa [As, s] using hshift
    have hU_eq : U = ⋃ q : R, ({w : ContinuousPath EReal | w.1 (ratNN q) ∈ ((↑) '' interior I : Set EReal)} ∩ S) := by
      ext w
      simp only [U, Set.mem_inter_iff, Set.mem_iUnion]
      constructor
      · rintro ⟨⟨q, hq⟩, hwS⟩
        exact ⟨q, hq, hwS⟩
      · rintro ⟨q, hq, hwS⟩
        exact ⟨⟨q, hq⟩, hwS⟩
    rw [hU_eq]
    exact measure_iUnion_null hterm
  have hgood_ae : ∀ᵐ w ∂Q e, w.1 0 = e ∧ ∀ t : ℝ≥0, 0 < t →
      w.1 t ∈ closure A ∧ w.1 t ≠ e := by
    filter_upwards [hQ_family.ae_eval_zero e, hQ_entrance e he] with w hw0 hwpos
    exact ⟨hw0, hwpos⟩
  have hU_ae : ∀ᵐ w ∂Q e, w ∉ U := measure_eq_zero_iff_ae_notMem.1 hU_null
  have hS_ae : ∀ᵐ w ∂Q e, w ∉ S := by
    filter_upwards [hgood_ae, hU_ae] with w hwgood hwU hwS
    rcases hwgood with ⟨hw0, hwpos⟩
    have hpos' : ∀ t : ℝ≥0, 0 < t → w.1 t ∈ Set.Icc a b ∧ w.1 t ≠ e := fun t ht => by
      obtain ⟨h1, h2⟩ := hwpos t ht
      have h1' : w.1 t ∈ closure ((↑) '' I : Set EReal) := h1
      rw [hcl] at h1'
      exact ⟨h1', h2⟩
    obtain ⟨q, s, hq0, hs_coe, hs_lt_h, hws⟩ :=
      exists_rat_mem_Ioo_of_entrance_path hab he_ab hw0 hpos' hh
    have hqR : q ∈ R := by
      refine ⟨hq0, ?_⟩
      rw [← hs_coe]
      exact_mod_cast hs_lt_h
    have hrat_eq : ratNN ⟨q, hqR⟩ = s := Subtype.ext hs_coe.symm
    apply hwU
    refine ⟨Set.mem_iUnion.2 ⟨⟨q, hqR⟩, ?_⟩, hwS⟩
    show w.1 (ratNN ⟨q, hqR⟩) ∈ ((↑) '' interior I : Set EReal)
    rw [hrat_eq, hint]
    exact hws
  have hzeroS : Q e S = 0 := measure_eq_zero_iff_ae_notMem.2 hS_ae
  have hA_h_meas : MeasurableSet {w : ContinuousPath EReal | w.1 h ∈ ((↑) '' I : Set EReal)} :=
    (TimeValues.measurable_continuousPath_eval_EReal h) hA_meas
  have hcompl : Q e {w : ContinuousPath EReal | w.1 h ∈ ((↑) '' I : Set EReal)}ᶜ = 0 := by
    have hset : {w : ContinuousPath EReal | w.1 h ∈ ((↑) '' I : Set EReal)}ᶜ = S := by
      ext w
      simp [S, A]
    rw [hset]
    exact hzeroS
  have hsum := measure_add_measure_compl (μ := Q e)
    (s := {w : ContinuousPath EReal | w.1 h ∈ ((↑) '' I : Set EReal)}) hA_h_meas
  have hprob : Q e Set.univ = 1 := measure_univ
  rw [hcompl, add_zero, hprob] at hsum
  exact hsum

/-- An invariant measure supported on the extended closure puts no mass on an entrance boundary. -/
private lemma measure_entrance_boundary_eq_zero {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ_family : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQ_eq : ∀ z : EReal, ¬ IsEntranceBoundary I P z → Q z = P z)
    (hQ_entrance : ∀ e : EReal, IsEntranceBoundary I P e → ∀ᵐ w ∂Q e, ∀ t : ℝ≥0, 0 < t →
      w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e)
    {m : Measure EReal} [IsProbabilityMeasure m]
    (hm_cl : m (closure ((↑) '' I : Set EReal)) = 1)
    (hm_inv : ∀ h : ℝ≥0, m.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = m)
    {e : EReal} (he : IsEntranceBoundary I P e) :
    m {e} = 0 := by
  have : IsMarkovKernel Q := hQ_family.isMarkovKernel
  let A : Set EReal := (↑) '' I
  have hA_meas : MeasurableSet A := measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have he_notA : e ∉ A := ExtendedFamily.notMem_of_entrance hP he
  -- the kernel value at every point of the extended closure is zero
  have hg_zero : ∀ z ∈ closure A, Q z {w : ContinuousPath EReal | w.1 1 = e} = 0 := by
    intro z hz
    have hzIcc : z ∈ Set.Icc a b := by rwa [← hcl]
    by_cases hzA : z ∈ A
    · -- z is in the embedded interval
      have hnotent : ¬ IsEntranceBoundary I P z := fun h => ExtendedFamily.notMem_of_entrance hP h hzA
      rw [hQ_eq z hnotent]
      obtain ⟨y, hyI, hy_eq⟩ := hzA
      have hconf := NaturalReturn.confined hP hr hyI
      have hzero : P (z : EReal) {w : ContinuousPath EReal | w.1 1 = e} = 0 := by
        rw [← hy_eq]
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hconf] with w hw hwe
        exact he_notA (hwe ▸ hw 1)
      exact hzero
    · by_cases hze : z = e
      · subst hze
        have hz_not : ∀ᵐ w ∂Q z, w.1 1 ≠ z := by
          filter_upwards [hQ_entrance z he] with w hw
          exact (hw 1 (by norm_num)).2
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hz_not] with w hw hwe
        exact hw hwe
      · -- z is the other endpoint (possibly empty case)
        have hz_ab : z ∈ ({a, b} : Set EReal) := by
          have hz_notIoo : z ∉ Set.Ioo a b := by
            intro h
            apply hzA
            have hmem : z ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
            exact Set.image_mono interior_subset hmem
          rcases eq_or_lt_of_le hzIcc.1 with hza | hza
          · exact Or.inl hza.symm
          · rcases eq_or_lt_of_le hzIcc.2 with hzb | hzb
            · exact Or.inr hzb
            · exact absurd ⟨hza, hzb⟩ hz_notIoo
        by_cases hzent : IsEntranceBoundary I P z
        · have hmeas1 : Q z {w : ContinuousPath EReal | w.1 1 ∈ A} = 1 :=
            measure_image_I_eq_one_of_entrance hP hr hQ_family hQ_eq hQ_entrance hzent (by norm_num)
          apply measure_eq_zero_iff_ae_notMem.2
          have hcomp : Q z {w : ContinuousPath EReal | w.1 1 ∉ A} = 0 := by
            have hsum := measure_add_measure_compl (μ := Q z)
              (s := {w : ContinuousPath EReal | w.1 1 ∈ A}) ((TimeValues.measurable_continuousPath_eval_EReal 1) hA_meas)
            rw [hmeas1, measure_univ] at hsum
            have h1 : Q z {w : ContinuousPath EReal | w.1 1 ∈ A}ᶜ = 0 := by simpa using hsum
            simpa [Set.compl_ofPred, not_not] using h1
          have hmem : ∀ᵐ w ∂Q z, w.1 1 ∈ A := by
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcomp] with w hw
            simpa using hw
          filter_upwards [hmem] with w hw hwe
          exact he_notA (hwe ▸ hw)
        · rw [hQ_eq z hzent]
          have hz_notA : z ∉ ((↑) '' I : Set EReal) := hzA
          have hzero : P z {w : ContinuousPath EReal | w.1 1 = e} = 0 := by
            apply measure_eq_zero_iff_ae_notMem.2
            filter_upwards [hP.toIsDiffusion.ae_eq_of_notMem z hz_notA] with w hw hwe
            rw [hw 1] at hwe
            exact hze hwe
          exact hzero
  have hA_closed : IsClosed (closure A) := isClosed_closure
  have hcompl_m : m (closure A)ᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := m) (s := closure A) hA_closed.measurableSet
    rw [hm_cl, measure_univ] at h1
    simpa using h1
  have hbind_eq : m.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 1)) {e} =
      ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m := by
    rw [Measure.bind_apply (measurableSet_singleton e) (Q.map (fun w ↦ w.1 1)).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal 1)]
    rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal 1) (measurableSet_singleton e)]
    rfl
  rw [← hm_inv 1, hbind_eq]
  have hfirst : ∫⁻ z in closure A, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m = 0 :=
    setLIntegral_eq_zero hA_closed.measurableSet (fun z hz => hg_zero z hz)
  have hsecond : ∫⁻ z in (closure A)ᶜ, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m = 0 := by
    have hrestrict : m.restrict (closure A)ᶜ = 0 := Measure.restrict_eq_zero.mpr hcompl_m
    change ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂(m.restrict (closure A)ᶜ) = 0
    rw [hrestrict]
    exact lintegral_zero_measure _
  calc ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m
      = ∫⁻ z in closure A, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m +
          ∫⁻ z in (closure A)ᶜ, Q z {w : ContinuousPath EReal | w.1 1 = e} ∂m :=
        (lintegral_add_compl (μ := m) (fun z => Q z {w : ContinuousPath EReal | w.1 1 = e})
          hA_closed.measurableSet).symm
    _ = 0 := by rw [hfirst, hsecond, add_zero]

/-- A nonnegative measurable function integrates to zero over a finite set if every singleton has
measure zero or the function vanishes there. -/
private lemma lintegral_eq_zero_of_finite_of_forall_zero_or_eq_zero {μ : Measure EReal} {F : Set EReal}
    (hF : F.Finite) {g : EReal → ℝ≥0∞} (hg : Measurable g)
    (h : ∀ z ∈ F, μ {z} = 0 ∨ g z = 0) :
    ∫⁻ z in F, g z ∂μ = 0 := by
  rw [setLIntegral_eq_zero_iff hF.measurableSet hg]
  let S : Set EReal := {z | z ∈ F ∧ g z ≠ 0}
  have hS_fin : S.Finite := hF.subset (fun z hz => hz.1)
  have hS_null : μ S = 0 := by
    have h1 : S = ⋃ z ∈ hS_fin.toFinset, ({z} : Set EReal) := by
      ext z; simp [hS_fin.mem_toFinset, S]
    rw [h1]
    refine le_antisymm ?_ zero_le
    calc μ (⋃ z ∈ hS_fin.toFinset, ({z} : Set EReal))
        ≤ ∑ z ∈ hS_fin.toFinset, μ ({z} : Set EReal) := measure_biUnion_finset_le _ _
      _ = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hzS : z ∈ S := hS_fin.mem_toFinset.mp hz
          rcases h z hzS.1 with h0 | h0
          · exact h0
          · exact absurd h0 hzS.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS_null] with z hz hzF
  by_contra hgz
  exact hz ⟨hzF, hgz⟩

/-- Restricting an invariant measure supported on the extended closure to the embedded interval
gives an invariant measure. -/
private lemma restrict_image_I_invariant {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ_family : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQ_eq : ∀ z : EReal, ¬ IsEntranceBoundary I P z → Q z = P z)
    {m : Measure EReal} [IsProbabilityMeasure m]
    (hm_cl : m (closure ((↑) '' I : Set EReal)) = 1)
    (hm_inv : ∀ h : ℝ≥0, m.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = m)
    (hm_entrance : ∀ e : EReal, IsEntranceBoundary I P e → m {e} = 0) :
    ∀ h : ℝ≥0, (m.restrict ((↑) '' I : Set EReal)).bind
        (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) =
      m.restrict ((↑) '' I : Set EReal) := by
  have : IsMarkovKernel Q := hQ_family.isMarkovKernel
  have hPmarkov : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  intro h
  let A : Set EReal := (↑) '' I
  have hA_meas : MeasurableSet A := measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  -- the kernel sends `A` to `A` almost surely
  have hQ_A_one : ∀ z ∈ A, Q z {w : ContinuousPath EReal | w.1 h ∈ A} = 1 := by
    intro z hz
    have hnotent : ¬ IsEntranceBoundary I P z := fun he => ExtendedFamily.notMem_of_entrance hP he hz
    rw [hQ_eq z hnotent]
    obtain ⟨y, hyI, hy_eq⟩ := hz
    rw [← hy_eq]
    have hconf := NaturalReturn.confined hP hr hyI
    have hcomp : P (y : EReal) {w : ContinuousPath EReal | w.1 h ∈ A}ᶜ = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hconf] with w hw
      simpa [A] using hw h
    have hsum := measure_add_measure_compl (μ := P (y : EReal))
      (s := {w : ContinuousPath EReal | w.1 h ∈ A}) ((TimeValues.measurable_continuousPath_eval_EReal h) hA_meas)
    rw [hcomp, add_zero, measure_univ] at hsum
    exact hsum
  -- at the two endpoints outside `A`, either the measure has zero mass or the process stays outside `A`
  have hF_zero : ∀ z ∈ ({a, b} : Set EReal) \ A,
      m {z} = 0 ∨ Q z {w : ContinuousPath EReal | w.1 h ∈ A} = 0 := by
    intro z hzF
    by_cases hzent : IsEntranceBoundary I P z
    · exact Or.inl (hm_entrance z hzent)
    · refine Or.inr ?_
      choose hz_ab hz_notA using hzF
      rw [hQ_eq z hzent]
      have hzero : P z {w : ContinuousPath EReal | w.1 h ∈ A} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hP.toIsDiffusion.ae_eq_of_notMem z hz_notA] with w hw hmem
        rw [hw h] at hmem
        exact hz_notA hmem
      exact hzero
  have hsub_F : closure A \ A ⊆ ({a, b} : Set EReal) \ A := by
    intro z hz
    refine ⟨?_, hz.2⟩
    have hz_cl : z ∈ closure ((↑) '' I : Set EReal) := hz.1
    have hzIcc : z ∈ Set.Icc a b := by rwa [hcl] at hz_cl
    have hz_notIoo : z ∉ Set.Ioo a b := by
      intro h'
      apply hz.2
      have hmem : z ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
      exact Set.image_mono interior_subset hmem
    rcases eq_or_lt_of_le hzIcc.1 with hza | hza
    · exact Or.inl hza.symm
    · rcases eq_or_lt_of_le hzIcc.2 with hzb | hzb
      · exact Or.inr hzb
      · exact absurd ⟨hza, hzb⟩ hz_notIoo
  have hfinite_F : (({a, b} : Set EReal) \ A).Finite :=
    (Set.toFinite ({a, b} : Set EReal)).subset Set.sdiff_subset
  have hA_sub_cl : A ⊆ closure A := subset_closure
  have hA_closed : IsClosed (closure A) := isClosed_closure
  have hcompl_m : m (closure A)ᶜ = 0 := by
    have h1 := measure_add_measure_compl (μ := m) (s := closure A) hA_closed.measurableSet
    rw [hm_cl, measure_univ] at h1
    simpa using h1
  ext B hB
  rw [Measure.bind_apply hB (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)).aemeasurable]
  rw [Measure.restrict_apply hB]
  rw [Set.inter_comm B A]
  have hLHS : ∫⁻ z, (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) z B ∂(m.restrict A) =
      ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ B} ∂m := by
    refine lintegral_congr fun z => ?_
    rw [Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal h)]
    rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal h) hB]
    rfl
  rw [hLHS]
  have hmeas_g : Measurable fun z : EReal ↦ Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} :=
    Q.measurable_coe ((TimeValues.measurable_continuousPath_eval_EReal h) (hA_meas.inter hB))
  have hdiff_zero : ∫⁻ z in closure A \ A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m = 0 := by
    refine lintegral_eq_zero_of_finite_of_forall_zero_or_eq_zero (hfinite_F.subset hsub_F) hmeas_g fun z hz => ?_
    rcases hF_zero z (hsub_F hz) with hmz | hQz
    · exact Or.inl hmz
    · refine Or.inr ?_
      refine le_antisymm ?_ zero_le
      exact le_trans (measure_mono (fun w hw => hw.1)) (le_of_eq hQz)
  have hsplit : ∫⁻ z in closure A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m =
      ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m +
        ∫⁻ z in closure A \ A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := by
    have h1 := lintegral_add_compl (μ := m.restrict (closure A))
      (f := fun z : EReal => Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B}) hA_meas
    rw [Measure.restrict_restrict (μ := m) (s := A) (t := closure A) hA_meas] at h1
    rw [Measure.restrict_restrict (μ := m) (s := Aᶜ) (t := closure A) hA_meas.compl] at h1
    have hAsub : A ∩ closure A = A := Set.inter_eq_left.mpr hA_sub_cl
    have hset : Aᶜ ∩ closure A = closure A \ A := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, and_comm]
    rw [hAsub, hset] at h1
    simpa using h1.symm
  have hcomp_zero : ∫⁻ z in (closure A)ᶜ, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m = 0 := by
    have hrestrict : m.restrict (closure A)ᶜ = 0 := Measure.restrict_eq_zero.mpr hcompl_m
    change ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂(m.restrict (closure A)ᶜ) = 0
    rw [hrestrict]
    exact lintegral_zero_measure _
  have hall_split : ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m =
      ∫⁻ z in closure A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := by
    have h1 := lintegral_add_compl (μ := m)
      (f := fun z : EReal => Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B}) hA_closed.measurableSet
    rw [hcomp_zero, add_zero] at h1
    exact h1.symm
  have hA_int_eq : ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m =
      ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ B} ∂m := by
    refine setLIntegral_congr_fun hA_meas fun z hz => ?_
    have h1 : Q z {w : ContinuousPath EReal | w.1 h ∈ A} = 1 := hQ_A_one z hz
    have hcomp : Q z {w : ContinuousPath EReal | w.1 h ∈ A}ᶜ = 0 :=
      (prob_compl_eq_zero_iff ((TimeValues.measurable_continuousPath_eval_EReal h) hA_meas)).2 h1
    apply le_antisymm
    · exact measure_mono (fun w hw => hw.2)
    · have hsub : {w : ContinuousPath EReal | w.1 h ∈ B} ⊆
          {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∪ {w : ContinuousPath EReal | w.1 h ∈ A}ᶜ := by
        intro w hw
        by_cases hwA : w.1 h ∈ A
        · exact Or.inl ⟨hwA, hw⟩
        · exact Or.inr hwA
      calc Q z {w : ContinuousPath EReal | w.1 h ∈ B}
          ≤ Q z ({w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∪
              {w : ContinuousPath EReal | w.1 h ∈ A}ᶜ) := measure_mono hsub
        _ ≤ Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} +
              Q z {w : ContinuousPath EReal | w.1 h ∈ A}ᶜ := measure_union_le _ _
        _ = Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} := by rw [hcomp, add_zero]
  have hmAB : m (A ∩ B) = ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := by
    have hrev : m (A ∩ B) = (m.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h))) (A ∩ B) := by
      rw [hm_inv h]
    rw [hrev]
    rw [Measure.bind_apply (hA_meas.inter hB) (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)).aemeasurable]
    refine lintegral_congr fun z => ?_
    rw [Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal h)]
    rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal h) (hA_meas.inter hB)]
    rfl
  calc ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ B} ∂m
      = ∫⁻ z in A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := hA_int_eq.symm
    _ = ∫⁻ z in closure A, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := by
        rw [hsplit, hdiff_zero, add_zero]
    _ = ∫⁻ z, Q z {w : ContinuousPath EReal | w.1 h ∈ A ∩ B} ∂m := hall_split.symm
    _ = m (A ∩ B) := hmAB.symm

/-- The weak limit of the one-time laws along a sequence of times tending to infinity is invariant
for the extended kernel `Q`. -/
private lemma limit_Q_invariant {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} [IsMarkovKernel P]
    (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQ_family : IsMarkovFamily (fun s (ω : ContinuousPath EReal) ↦ ω.1 s)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQ_eq : ∀ z : EReal, ¬ IsEntranceBoundary I P z → Q z = P z)
    (hQ_cont : ∀ t (f : C(EReal, ℝ)), ContinuousOn (StateContinuity.obs Q f t) (closure ((↑) '' I : Set EReal)))
    {x : ℝ} (hx : x ∈ I)
    {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {m : ProbabilityMeasure EReal}
    (hconv : Tendsto (fun n ↦ ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n))).toProbabilityMeasure) atTop (𝓝 m)) :
    ∀ h : ℝ≥0, (m : Measure EReal).bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = (m : Measure EReal) := by
  have : IsMarkovKernel Q := hQ_family.isMarkovKernel
  let A : Set EReal := (↑) '' I
  have hA_meas : MeasurableSet A := measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  let mn : ℕ → Measure EReal := fun n => (P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n))
  let pn : ℕ → ProbabilityMeasure EReal := fun n => (mn n).toProbabilityMeasure
  have hpn_coe : ∀ n, (pn n : Measure EReal) = mn n := fun _ => rfl
  have hmn_cl : ∀ n, mn n (closure A) = 1 := by
    intro n
    have hconf := hP.toIsDiffusion.ae_mem_closure x hx
    have hcomp : (P (x : EReal)) {ω : ContinuousPath EReal | ω.1 (t n) ∈ closure A}ᶜ = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hconf] with ω hω
      simpa using hω (t n)
    have hsum := measure_add_measure_compl (μ := P (x : EReal))
      (s := {ω : ContinuousPath EReal | ω.1 (t n) ∈ closure A})
      ((TimeValues.measurable_continuousPath_eval_EReal (t n)) isClosed_closure.measurableSet)
    rw [hcomp, add_zero, measure_univ] at hsum
    rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal (t n)) isClosed_closure.measurableSet]
    exact hsum
  have hm_cl : (m : Measure EReal) (closure A) = 1 := by
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (F := closure A) hconv isClosed_closure
    have hle : (1 : ℝ≥0∞) ≤ atTop.limsup (fun n ↦ (pn n : Measure EReal) (closure A)) := by
      refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
      rw [hpn_coe n, hmn_cl n]
    exact le_antisymm prob_le_one (le_trans hle hport)
  obtain ⟨a, b, hab, hcl, hint, -, hends⟩ := IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have hnot_entrance_x : ¬ IsEntranceBoundary I P (x : EReal) :=
    fun he => ExtendedFamily.notMem_of_entrance hP he ⟨x, hx, rfl⟩
  have hQx : Q (x : EReal) = P (x : EReal) := hQ_eq (x : EReal) hnot_entrance_x
  intro h
  have hQmarkov_h : IsMarkovKernel (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) :=
    Kernel.IsMarkovKernel.map Q (TimeValues.measurable_continuousPath_eval_EReal h)
  have hmbind_prob : IsProbabilityMeasure
      ((m : Measure EReal).bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h))) :=
    isProbabilityMeasure_bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)).aemeasurable
      (Eventually.of_forall fun _ => inferInstance)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (m : Measure EReal).bind
    (Q.map (fun w : ContinuousPath EReal ↦ w.1 h))) (ν := (m : Measure EReal)) ?_
  intro f
  let fc : C(EReal, ℝ) := f.toContinuousMap
  have hobs_meas : StronglyMeasurable (StateContinuity.obs Q fc h) :=
    ((fc.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal h)).stronglyMeasurable.integral_kernel (κ := Q))
  -- replace the inner integral by `obs`
  have hLHS_bind : ∫ z, f z ∂((m : Measure EReal).bind
      (Q.map (fun w : ContinuousPath EReal ↦ w.1 h))) =
      ∫ z, StateContinuity.obs Q fc h z ∂(m : Measure EReal) := by
    rw [integral_bind_of_bounded f.continuous.measurable (fun y => by
      simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f y)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change ∫ y, f y ∂(Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) z =
      StateContinuity.obs Q fc h z
    rw [Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal h)]
    rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal h).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [hLHS_bind]
  -- clamp `obs` outside the extended closure
  have hobs_cont : ContinuousOn (StateContinuity.obs Q fc h) (Set.Icc a b) := by
    rw [← hcl]; exact hQ_cont h fc
  obtain ⟨G, hG_eq, hG_comp⟩ := exists_clamped_obs_bcf fc h hab hobs_cont
  have hG_m : ∫ z, StateContinuity.obs Q fc h z ∂(m : Measure EReal) = ∫ z, G z ∂(m : Measure EReal) := by
    have hae : ∀ᵐ z ∂(m : Measure EReal), z ∈ Set.Icc a b := by
      exact (mem_ae_iff_prob_eq_one isClosed_Icc.measurableSet).2 (by rw [← hcl]; exact hm_cl)
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    exact (hG_eq z hz).symm
  have hG_pn : ∀ n, ∫ z, StateContinuity.obs Q fc h z ∂(pn n : Measure EReal) =
      ∫ z, G z ∂(pn n : Measure EReal) := by
    intro n
    have hae : ∀ᵐ z ∂(pn n : Measure EReal), z ∈ Set.Icc a b := by
      exact (mem_ae_iff_prob_eq_one isClosed_Icc.measurableSet).2 (by rw [← hcl, hpn_coe n]; exact hmn_cl n)
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    exact (hG_eq z hz).symm
  have hG_tendsto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) G
  have hobs_tendsto : Tendsto (fun n ↦ ∫ z, StateContinuity.obs Q fc h z ∂(pn n : Measure EReal))
      atTop (𝓝 (∫ z, StateContinuity.obs Q fc h z ∂(m : Measure EReal))) := by
    rw [hG_m]
    refine hG_tendsto.congr fun n => ?_
    exact (hG_pn n).symm
  -- the sequence is also given by the law at time `t n + h`
  have hmn_shift : ∀ n, ∫ z, StateContinuity.obs Q fc h z ∂(pn n : Measure EReal) =
      ∫ z, f z ∂((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n + h))) := by
    intro n
    rw [hpn_coe n]
    change ∫ z, StateContinuity.obs Q fc h z ∂
      ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n))) = _
    rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal (t n)).aemeasurable hobs_meas.aestronglyMeasurable]
    rw [← hQx]
    have hshift_int := integral_obs_shift_eq hQ_family fc h (t n) (x : EReal)
    rw [hshift_int, hQx]
    rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal (t n + h)).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  -- strong ergodicity shows the difference between time `t n + h` and `t n` tends to zero
  let μh : Measure I := (P (x : EReal)).map (stateInI (I := I) (x := x) hx h)
  let δx : Measure I := Measure.dirac (⟨x, hx⟩ : I)
  have hstrong := isStronglyErgodic_of_isRecurrentDiffusion (I := I) (P := P) hP hr μh δx
  have hshiftPair : ∀ n,
      ((μh.bind (shiftKernel I P)).map (ContinuousPath.shift (t n))) =
        (P (x : EReal)).map (ContinuousPath.shift (t n + h)) ∧
      ((δx.bind (shiftKernel I P)).map (ContinuousPath.shift (t n))) =
        (P (x : EReal)).map (ContinuousPath.shift (t n)) := by
    intro n
    constructor
    · have hμbind : μh.bind (shiftKernel I P) = (P (x : EReal)).map (ContinuousPath.shift h) :=
        (map_shift_eq_bind_stateInI hP hr hx h).symm
      rw [hμbind]
      rw [Measure.map_map (hQ_family.measurable_shift (t n)) (hQ_family.measurable_shift h)]
      congr 1
      funext ω
      exact hQ_family.shift_shift (t n) h ω
    · have hδbind : δx.bind (shiftKernel I P) = P (x : EReal) := by
        change (Measure.dirac (⟨x, hx⟩ : I)).bind (shiftKernel I P) = P (x : EReal)
        rw [Measure.dirac_bind (shiftKernel I P).measurable]
        rfl
      rw [hδbind]
  have htv : Tendsto (fun n ↦ etvDist ((P (x : EReal)).map (ContinuousPath.shift (t n + h)))
      ((P (x : EReal)).map (ContinuousPath.shift (t n)))) atTop (𝓝 0) := by
    have h0 := hstrong.comp ht
    refine h0.congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [← (hshiftPair n).1, ← (hshiftPair n).2]
  -- compare the two one-time integrals
  let g : ContinuousPath EReal → ℝ := fun w => f (w.1 0)
  have hg_meas : Measurable g := f.continuous.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal 0)
  have hg_bound : ∀ w : ContinuousPath EReal, |g w| ≤ ‖f‖ := fun w => by
    have h1 := BoundedContinuousFunction.norm_coe_le_norm f (w.1 0)
    simpa [g, Real.norm_eq_abs] using h1
  have hdiff_tendsto : Tendsto (fun n ↦
      ∫ z, f z ∂((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n + h))) -
      ∫ z, f z ∂((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n))))
      atTop (𝓝 0) := by
    have hbound (n : ℕ) :
        ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ₑ ≤
          ENNReal.ofReal (2 * ‖f‖) * etvDist ((P (x : EReal)).map (ContinuousPath.shift (t n + h)))
            ((P (x : EReal)).map (ContinuousPath.shift (t n))) :=
      Kallenberg.Internal.ErgodicTheory.enorm_integral_sub_integral_le_mul_etvDist _ _ hg_meas hg_bound
    have hlim_enorm : Tendsto (fun n : ℕ ↦
        ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ₑ) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * ‖f‖)) htv (Or.inr ENNReal.ofReal_ne_top)
      have h1' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * ‖f‖) *
          etvDist ((P (x : EReal)).map (ContinuousPath.shift (t n + h)))
            ((P (x : EReal)).map (ContinuousPath.shift (t n)))) atTop (𝓝 0) := by
        simpa using h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1'
        (fun _ => zero_le) hbound
    have hconv_real : Tendsto (fun n : ℕ ↦
        (∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
      have hev : ∀ᶠ n in atTop, ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ₑ ≤ ENNReal.ofReal (ε / 2) :=
        (ENNReal.tendsto_nhds_zero.1 hlim_enorm) (ENNReal.ofReal (ε / 2)) hpos
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
      refine ⟨N, fun n hn => ?_⟩
      have hlt : ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ₑ < ENNReal.ofReal ε :=
        calc ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
              ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ₑ
            ≤ ENNReal.ofReal (ε / 2) := hN n hn
          _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
      have hlt' : ‖∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n + h))) -
          ∫ w, g w ∂((P (x : EReal)).map (ContinuousPath.shift (t n)))‖ < ε := by
        rw [Real.norm_eq_abs]
        exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (by simpa [Real.enorm_eq_ofReal_abs] using hlt)
      simpa [Real.dist_eq, Real.norm_eq_abs] using hlt'
    refine hconv_real.congr fun n => ?_
    congr 1
    · rw [integral_map (hQ_family.measurable_shift (t n + h)).aemeasurable hg_meas.aestronglyMeasurable]
      rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal (t n + h)).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [g, ContinuousPath.shift, MeasureTheory.shiftPath]
    · rw [integral_map (hQ_family.measurable_shift (t n)).aemeasurable hg_meas.aestronglyMeasurable]
      rw [integral_map (TimeValues.measurable_continuousPath_eval_EReal (t n)).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [g, ContinuousPath.shift, MeasureTheory.shiftPath]
  have hf_tendsto : Tendsto (fun n ↦ ∫ z, f z ∂(pn n : Measure EReal)) atTop
      (𝓝 (∫ z, f z ∂(m : Measure EReal))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) f
  have hf_shift_tendsto : Tendsto (fun n ↦
      ∫ z, f z ∂((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n + h))))
      atTop (𝓝 (∫ z, f z ∂(m : Measure EReal))) := by
    have hadd := hf_tendsto.add hdiff_tendsto
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    change ∫ z, f z ∂(mn n) +
      (∫ z, f z ∂((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n + h))) -
        ∫ z, f z ∂(mn n)) = _
    ring
  have hobs_eq : ∫ z, StateContinuity.obs Q fc h z ∂(m : Measure EReal) =
      ∫ z, f z ∂(m : Measure EReal) := by
    have h1 := hobs_tendsto.congr hmn_shift
    exact tendsto_nhds_unique h1 hf_shift_tendsto
  rw [hobs_eq]

/-- [kallenberg2021], Lemma 33.18: a regular, positive-recurrent diffusion, on any scale, has an
invariant distribution. -/
theorem exists_isInvariantDiffusionLaw {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}
    (hP : IsRegularDiffusion I P) (hr : IsPositiveRecurrentDiffusion I P) :
    ∃ π : Measure ℝ, IsInvariantDiffusionLaw I P π := by
  have : IsMarkovKernel P := hP.toIsDiffusion.isMarkovKernel
  obtain ⟨x, K, δ, t, hx, hKI, hK, hδ0, ht, htK⟩ := exists_sequence_of_not_nullRecurrent hr
  -- take a weakly convergent subsequence of the one-time laws
  let mn : ℕ → ProbabilityMeasure EReal := fun n =>
    ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t n))).toProbabilityMeasure
  obtain ⟨m, φ, hφ_mono, hconv⟩ := CompactSpace.tendsto_subseq mn
  let t' : ℕ → ℝ≥0 := t ∘ φ
  have ht' : Tendsto t' atTop atTop := ht.comp hφ_mono.tendsto_atTop
  have hconv' : Tendsto (fun n ↦
      ((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t' n))).toProbabilityMeasure)
      atTop (𝓝 m) := by
    simpa [mn, t', Function.comp_def] using hconv
  have htK' : ∀ n, δ ≤ P (x : EReal) {ω | ω.1 (t' n) ∈ ((↑) '' K : Set EReal)} :=
    fun n => htK (φ n)
  -- the extended kernel
  obtain ⟨Q, hQ_eq, hQ_family, hQ_entrance, hQ_cont⟩ := ExtendedFamily.extend hP
  let A : Set EReal := (↑) '' I
  have hA_meas : MeasurableSet A := measurableSet_coe_image_I hP.ordConnected hP.nonempty_interior
  -- `m` is `Q`-invariant
  have hm_inv : ∀ h : ℝ≥0, (m : Measure EReal).bind
      (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = (m : Measure EReal) :=
    limit_Q_invariant (I := I) (P := P) hP hr.isRecurrentDiffusion (Q := Q) hQ_family hQ_eq hQ_cont hx ht' hconv'
  -- `m` is supported on the extended closure
  have hm_cl : (m : Measure EReal) (closure A) = 1 := by
    have hmn_cl : ∀ n, (((P (x : EReal)).map
        (fun ω : ContinuousPath EReal ↦ ω.1 (t' n))).toProbabilityMeasure : Measure EReal) (closure A) = 1 := by
      intro n
      have hconf := hP.toIsDiffusion.ae_mem_closure x hx
      have hcomp : (P (x : EReal)) {ω : ContinuousPath EReal | ω.1 (t' n) ∈ closure A}ᶜ = 0 := by
        apply measure_eq_zero_iff_ae_notMem.2
        filter_upwards [hconf] with ω hω
        simpa using hω (t' n)
      have hsum := measure_add_measure_compl (μ := P (x : EReal))
        (s := {ω : ContinuousPath EReal | ω.1 (t' n) ∈ closure A})
        ((TimeValues.measurable_continuousPath_eval_EReal (t' n)) isClosed_closure.measurableSet)
      rw [hcomp, add_zero, measure_univ] at hsum
      change (Measure.map (fun ω : ContinuousPath EReal ↦ ω.1 (t' n)) (P (x : EReal))) (closure A) = 1
      rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal (t' n)) isClosed_closure.measurableSet]
      exact hsum
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (F := closure A) hconv' isClosed_closure
    have hle : (1 : ℝ≥0∞) ≤ atTop.limsup (fun n ↦
        ((((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t' n))).toProbabilityMeasure :
          Measure EReal) (closure A))) := by
      refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
      rw [hmn_cl n]
    exact le_antisymm prob_le_one (le_trans hle hport)
  -- `m` puts no mass on entrance boundaries
  have hm_entrance : ∀ e : EReal, IsEntranceBoundary I P e → (m : Measure EReal) {e} = 0 :=
    fun e he => measure_entrance_boundary_eq_zero (I := I) (P := P) (m := (m : Measure EReal))
      hP hr.isRecurrentDiffusion hQ_family hQ_eq hQ_entrance hm_cl hm_inv he
  -- `m` gives positive mass to the embedded compact `K`
  have hm_K : δ ≤ (m : Measure EReal) ((↑) '' K : Set EReal) := by
    have hK'_compact : IsCompact ((↑) '' K : Set EReal) := hK.image continuous_coe_real_ereal
    have hK'_closed : IsClosed ((↑) '' K : Set EReal) := hK'_compact.isClosed
    have hmK' : ∀ n, δ ≤ (((P (x : EReal)).map
        (fun ω : ContinuousPath EReal ↦ ω.1 (t' n))).toProbabilityMeasure : Measure EReal)
        ((↑) '' K : Set EReal) := by
      intro n
      have h1 := htK' n
      change δ ≤ (Measure.map (fun ω : ContinuousPath EReal ↦ ω.1 (t' n)) (P (x : EReal)))
        ((↑) '' K : Set EReal)
      rw [Measure.map_apply (TimeValues.measurable_continuousPath_eval_EReal (t' n)) hK'_closed.measurableSet]
      exact h1
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (F := (↑) '' K) hconv' hK'_closed
    have hle : δ ≤ atTop.limsup (fun n ↦
        ((((P (x : EReal)).map (fun ω : ContinuousPath EReal ↦ ω.1 (t' n))).toProbabilityMeasure :
          Measure EReal) ((↑) '' K : Set EReal))) :=
      le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => hmK' n))
    exact le_trans hle hport
  have hA_pos : 0 < (m : Measure EReal) A := by
    have hsub : ((↑) '' K : Set EReal) ⊆ A := Set.image_mono hKI
    exact hδ0.trans_le (hm_K.trans (measure_mono hsub))
  -- restrict to `A`, normalize, and project to `ℝ`
  let mI : Measure EReal := (m : Measure EReal).restrict A
  let q : ℝ≥0∞ := (m : Measure EReal) A
  have hq_pos : 0 < q := hA_pos
  have hq_ne_top : q ≠ ∞ := ne_top_of_le_ne_top (by simp) prob_le_one
  let ν : Measure EReal := q⁻¹ • mI
  have hν_A : ν A = 1 := by
    change (q⁻¹ • mI) A = 1
    rw [Measure.smul_apply, Measure.restrict_apply hA_meas, Set.inter_self]
    exact ENNReal.inv_mul_cancel hq_pos.ne' hq_ne_top
  have hν_compl : ν Aᶜ = 0 := by
    change (q⁻¹ • mI) Aᶜ = 0
    rw [Measure.smul_apply, Measure.restrict_apply hA_meas.compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hν_i : IsProbabilityMeasure ν := by
    refine ⟨? _⟩
    have h1 := measure_add_measure_compl (μ := ν) (s := A) hA_meas
    rw [hν_A, hν_compl, add_zero] at h1
    exact h1.symm
  have hν_inv_Q : ∀ h : ℝ≥0, ν.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = ν := by
    intro h
    have hmI_inv := restrict_image_I_invariant (I := I) (P := P) hP hr.isRecurrentDiffusion (Q := Q) hQ_family hQ_eq
      hm_cl hm_inv hm_entrance h
    change (q⁻¹ • mI).bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) = q⁻¹ • mI
    rw [Measure.bind_smul q⁻¹ mI (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)).aemeasurable, hmI_inv]
  let π : Measure ℝ := ν.map EReal.toReal
  have hI_meas : MeasurableSet I := by
    have hpre : ((↑) : ℝ → EReal) ⁻¹' ((↑) '' I : Set EReal) = I := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨z, hz, hzy⟩; exact EReal.coe_injective hzy ▸ hz
      · intro hy; exact ⟨y, hy, rfl⟩
    rw [← hpre]
    exact hA_meas.preimage continuous_coe_real_ereal.measurable
  have hπ_map : π.map (fun y : ℝ ↦ (y : EReal)) = ν := by
    change (ν.map EReal.toReal).map (fun y : ℝ ↦ (y : EReal)) = ν
    rw [Measure.map_map continuous_coe_real_ereal.measurable measurable_ereal_toReal]
    have hae : (fun e : EReal ↦ ((e.toReal : ℝ) : EReal)) =ᵐ[ν] id := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_compl] with e he
      have heA : e ∈ A := by by_contra h; exact he h
      exact coe_toReal_of_mem_image_coe heA
    change Measure.map (fun e : EReal ↦ ((e.toReal : ℝ) : EReal)) ν = ν
    rw [Measure.map_congr hae, Measure.map_id]
  have hπ_compl : π Iᶜ = 0 := by
    change (ν.map EReal.toReal) Iᶜ = 0
    rw [Measure.map_apply measurable_ereal_toReal hI_meas.compl]
    refine measure_mono_null ?_ hν_compl
    intro e he heA
    obtain ⟨y, hyI, rfl⟩ := heA
    exact he (by simpa using hyI)
  refine ⟨π, hπ_compl, ?_, ?_⟩
  · rw [hπ_map]
    exact hν_i
  · intro h
    rw [hπ_map]
    change ν.bind (P.map (fun w : ContinuousPath EReal ↦ w.1 h)) = ν
    have hνP : ν.bind (P.map (fun w : ContinuousPath EReal ↦ w.1 h)) =
        ν.bind (Q.map (fun w : ContinuousPath EReal ↦ w.1 h)) := by
      refine Measure.bind_congr_right ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν_compl] with z hz
      have hzA : z ∈ A := by by_contra h; exact hz h
      have hnotent : ¬ IsEntranceBoundary I P z := fun he => ExtendedFamily.notMem_of_entrance hP he hzA
      rw [Kernel.map_apply P (TimeValues.measurable_continuousPath_eval_EReal h), Kernel.map_apply Q (TimeValues.measurable_continuousPath_eval_EReal h),
        hQ_eq z hnotent]
    rw [hνP, hν_inv_Q h]

end Kallenberg.Internal.OneDimensionalDiffusions
