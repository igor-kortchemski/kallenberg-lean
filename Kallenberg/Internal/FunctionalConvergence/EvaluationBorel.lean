/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.DenseSteps
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Constructions

/-! # Auxiliary results: Evaluation and Borel fields coincide

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter Set MeasureTheory Topology
open scoped NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

namespace EvaluationBorel

private abbrev evalSpace (T S : Type*) [TopologicalSpace T] [Preorder T] [TopologicalSpace S] [MeasurableSpace S] :
    MeasurableSpace (CadlagMap T S) :=
  MeasurableSpace.comap (fun (x : CadlagMap T S) (t : T) => x t) MeasurableSpace.pi

section OpenClosed

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderTopology T]
variable {S : Type*} [MetricSpace S]

/-- For an open time set and an open state set, the paths that take a value in the state set at some
time in the time set form an open set of the Skorohod topology. -/
private lemma isOpen_exists_eval {O : Set T} (hO : IsOpen O) {V : Set S} (hV : IsOpen V) :
    IsOpen {x : CadlagMap T S | ∃ s ∈ O, x s ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  intro x ⟨s, hsO, hxsV⟩
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO s hsO
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV (x s) hxsV
  let U : Set (T × T) := {p | dist p.1 p.2 < ε}
  let W : Set (S × S) := {p | dist p.1 p.2 < δ}
  have hU : U ∈ 𝓤 T := Metric.dist_mem_uniformity hε
  have hW : W ∈ 𝓤 S := Metric.dist_mem_uniformity hδ
  have hball : x.skorohodBall {s} U W ∈ 𝓝 x :=
    BallBasis.skorohodBall_mem_nhds x isCompact_singleton hU hW
  refine mem_of_superset hball ?_
  rintro y ⟨φ, hφ⟩
  have hφs : dist (φ s) s < ε := (hφ s rfl).1
  have hys : dist (y (φ s)) (x s) < δ := (hφ s rfl).2
  refine ⟨φ s, hεO ?_, hδV ?_⟩
  · simpa [Metric.mem_ball] using hφs
  · simpa [Metric.mem_ball] using hys

/-- For an open time set and a closed state set, the paths whose values on the time set all lie in
the state set form a closed set of the Skorohod topology. -/
private lemma isClosed_forall_eval {O : Set T} (hO : IsOpen O) {F : Set S} (hF : IsClosed F) :
    IsClosed {x : CadlagMap T S | ∀ s ∈ O, x s ∈ F} := by
  rw [← isOpen_compl_iff]
  have h := isOpen_exists_eval (T := T) (S := S) hO hF.isOpen_compl
  have hset : {x : CadlagMap T S | ∀ s ∈ O, x s ∈ F}ᶜ =
      {x : CadlagMap T S | ∃ s ∈ O, x s ∈ Fᶜ} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, exists_prop]
  rw [hset]
  exact h

private lemma isClosed_inner (V : Set S) (n : ℕ) :
    IsClosed {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w} := by
  have h : {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w} =
      ⋂ w ∈ Vᶜ, {z : S | ((n : ℝ)⁻¹) ≤ dist z w} := by
    ext z
    simp
  rw [h]
  exact isClosed_biInter fun w _ =>
    isClosed_le continuous_const (continuous_id.dist continuous_const)

/-- If `t` is maximal, the evaluation at `t` is continuous for the Skorohod topology, since every
time change fixes `t`. -/
private lemma isOpen_eval_of_isTop {t : T} (htop : IsTop t) {V : Set S} (hV : IsOpen V) :
    IsOpen {x : CadlagMap T S | x t ∈ V} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV (x t) hx
  let W : Set (S × S) := {p | dist p.1 p.2 < δ}
  have hW : W ∈ 𝓤 S := Metric.dist_mem_uniformity hδ
  have hU : (Set.univ : Set (T × T)) ∈ 𝓤 T := univ_mem
  have hball : x.skorohodBall {t} Set.univ W ∈ 𝓝 x :=
    BallBasis.skorohodBall_mem_nhds x isCompact_singleton hU hW
  refine mem_of_superset hball ?_
  rintro y ⟨φ, hφ⟩
  have hφt : φ t = t := by
    refine le_antisymm (htop (φ t)) ?_
    have h := htop (φ.symm t)
    have hmono := φ.monotone h
    simpa using hmono
  have hdist : dist (y t) (x t) < δ := by
    have := (hφ t rfl).2
    simpa [W, hφt] using this
  exact hδV (by simpa [Metric.mem_ball] using hdist)

end OpenClosed

section EvalIff

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderTopology T] [DenselyOrdered T]
variable {S : Type*} [MetricSpace S]

/-- For a non-maximal time `t` and an open state set `V`, the paths with `x t ∈ V` are those for
which, for some `n ≥ 1`, all values on `(t, t + 1/n)` lie in the closed inner set of points at
distance at least `1/n` from `Vᶜ`. -/
private lemma eval_mem_open_iff {t : T} (htop : ¬ IsTop t) {V : Set S} (hV : IsOpen V)
    (x : CadlagMap T S) :
    x t ∈ V ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ s ∈ Set.Ioi t ∩ Metric.ball t ((n : ℝ)⁻¹),
      x s ∈ {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w} := by
  constructor
  · intro hxtV
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.mp hV (x t) hxtV
    have hcont : Tendsto x (𝓝[>] t) (𝓝 (x t)) := x.isCadlag.isRightContinuous t
    have hev : ∀ᶠ s in 𝓝[>] t, dist (x s) (x t) < r / 4 :=
      hcont.eventually (Metric.ball_mem_nhds (x t) (by linarith : 0 < r / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hδprop⟩ := hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ (by linarith : 0 < r / 4))
    have hn' : (((n + 1 : ℕ) : ℝ)⁻¹) < min δ (r / 4) := by
      simpa [one_div] using hn
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    intro s hs w hw
    have hts : t < s := hs.1
    have hdist_ts : dist s t < ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 := Metric.mem_ball.mp hs.2
      simpa [dist_comm] using h1
    have hdist_ts' : dist s t < δ := (hdist_ts.trans hn').trans_le (min_le_left _ _)
    have hxs : dist (x s) (x t) < r / 4 := by
      have := hδprop hdist_ts' hts
      simpa [dist_comm] using this
    have hwt : r ≤ dist (x t) w := by
      by_contra h
      push Not at h
      have hmem : w ∈ Metric.ball (x t) r := by simpa [Metric.mem_ball, dist_comm] using h
      exact hw (hrV hmem)
    have htri : dist (x t) w ≤ dist (x s) (x t) + dist (x s) w := by
      have := dist_triangle (x t) (x s) w
      simpa [dist_comm (x t) (x s)] using this
    have hnle : ((n + 1 : ℕ) : ℝ)⁻¹ < r / 4 := hn'.trans_le (min_le_right _ _)
    linarith
  · rintro ⟨n, hn1, hn⟩
    have hnpos : (0 : ℝ) < ((n : ℝ)⁻¹) := by
      have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      positivity
    have hex : ∃ b : T, t < b := by
      simpa [IsTop, not_forall, not_le] using htop
    have : NeBot (𝓝[>] t) := nhdsGT_neBot_of_exists_gt hex
    have hL : Tendsto x (𝓝[>] t) (𝓝 (x t)) := x.isCadlag.isRightContinuous t
    have hmem : Set.Ioi t ∩ Metric.ball t ((n : ℝ)⁻¹) ∈ 𝓝[>] t :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hnpos)))
    have hev : ∀ᶠ s in 𝓝[>] t, x s ∈ {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w} :=
      mem_of_superset hmem hn
    have hclosed := isClosed_inner V n
    have hxmem := hclosed.mem_of_tendsto hL hev
    by_contra hxV
    have hxVc : x t ∈ Vᶜ := hxV
    have hle := hxmem (x t) hxVc
    rw [dist_self] at hle
    exact (lt_of_lt_of_le hnpos hle).ne rfl

end EvalIff

section MeasurableEval

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderTopology T] [DenselyOrdered T]
variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- For `t : T` and open `V : Set S`, the preimage `{x | x t ∈ V}` is Borel for the Skorohod
topology. -/
private lemma measurable_eval_borel {t : T} :
    @Measurable (CadlagMap T S) S (borel (CadlagMap T S)) inferInstance (fun x => x t) := by
  let : MeasurableSpace (CadlagMap T S) := borel (CadlagMap T S)
  have : BorelSpace (CadlagMap T S) := ⟨rfl⟩
  refine measurable_of_isOpen (f := fun x : CadlagMap T S => x t) ?_
  intro V hV
  change MeasurableSet {x : CadlagMap T S | x t ∈ V}
  by_cases htop : IsTop t
  · exact (isOpen_eval_of_isTop htop hV).measurableSet
  · have hset : {x : CadlagMap T S | x t ∈ V} =
        ⋃ n : ℕ, {x : CadlagMap T S | 1 ≤ n ∧
          ∀ s ∈ Set.Ioi t ∩ Metric.ball t ((n : ℝ)⁻¹),
            x s ∈ {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w}} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn1, hn⟩ := (eval_mem_open_iff htop hV x).1 hx
        exact ⟨n, hn1, hn⟩
      · rintro ⟨n, hn1, hn⟩
        exact (eval_mem_open_iff htop hV x).2 ⟨n, hn1, hn⟩
    rw [hset]
    refine MeasurableSet.iUnion fun n => ?_
    by_cases hn : 1 ≤ n
    · have hclosed : IsClosed {x : CadlagMap T S |
          ∀ s ∈ Set.Ioi t ∩ Metric.ball t ((n : ℝ)⁻¹),
            x s ∈ {z : S | ∀ w ∈ Vᶜ, ((n : ℝ)⁻¹) ≤ dist z w}} :=
        isClosed_forall_eval (isOpen_Ioi.inter Metric.isOpen_ball) (isClosed_inner V n)
      simpa [hn] using hclosed.measurableSet
    · simp [hn]

/-- The σ-field of the evaluations on càdlàg paths is contained in the Borel σ-field of the Skorohod
topology. -/
private lemma evalSpace_le_borel :
    evalSpace T S ≤ borel (CadlagMap T S) := by
  have hid : @Measurable (CadlagMap T S) (CadlagMap T S) (borel (CadlagMap T S)) (evalSpace T S) id := by
    exact (@Kallenberg.measurable_cadlagMap_iff (T := T) (E := S) (Z := CadlagMap T S)
      _ _ _ _ (borel (CadlagMap T S)) id).2 fun t => measurable_eval_borel (T := T) (S := S) (t := t)
  exact hid

end MeasurableEval

section StepMeasurable

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderTopology T]
variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- Reconstructing a path from its values on a finite grid is measurable from the σ-field of the
evaluations to the Borel σ-field of the Skorohod topology. -/
private lemma step_measurable (G : Finset T) (hG : G.Nonempty) :
    @Measurable (CadlagMap T S) (CadlagMap T S) (evalSpace T S) (borel (CadlagMap T S))
      (fun x => StepSampler.step G hG (fun i : ↥G => x i)) := by
  have hproj : @Measurable (CadlagMap T S) (↥G → S) (evalSpace T S) inferInstance
      (fun x (i : ↥G) => x i) := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply i.1).comp (comap_measurable (fun (x : CadlagMap T S) (t : T) => x t))
  let : MeasurableSpace (CadlagMap T S) := borel (CadlagMap T S)
  have : BorelSpace (CadlagMap T S) := ⟨rfl⟩
  exact (StepSampler.continuous_step G hG).measurable.comp hproj

end StepMeasurable

section Borelle

variable {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T] [OrderTopology T]
  [DenselyOrdered T] [ProperSpace T]
variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The Borel σ-field of the Skorohod topology is contained in the σ-field of the evaluations, by
reconstructing paths from their values on finite grids. -/
private lemma borel_le_evalSpace (a : ClockFit.Axis T) :
    borel (CadlagMap T S) ≤ evalSpace T S := by
  obtain ⟨G, hG, hsamples⟩ := DenseSteps.exists_grid_step_tendsto (S := S) a
  let f : ℕ → CadlagMap T S → CadlagMap T S := fun n x =>
    StepSampler.step (G n) (hG n) (fun i : ↥(G n) => x i)
  have hf : ∀ n, @Measurable (CadlagMap T S) (CadlagMap T S) (evalSpace T S)
      (borel (CadlagMap T S)) (f n) := fun n => step_measurable (G n) (hG n)
  have hlim : Tendsto f atTop (𝓝 (id : CadlagMap T S → CadlagMap T S)) := by
    rw [tendsto_pi_nhds]
    intro x
    simpa [f] using hsamples x
  let : MeasurableSpace (CadlagMap T S) := borel (CadlagMap T S)
  have hBorel : BorelSpace (CadlagMap T S) := ⟨rfl⟩
  have hMet : TopologicalSpace.MetrizableSpace (CadlagMap T S) := (DenseSteps.metrizableSpace_and_separableSpace (S := S) a).1
  exact @measurable_of_tendsto_metrizable (CadlagMap T S) (CadlagMap T S) (evalSpace T S) _ _
    (borel (CadlagMap T S)) hBorel f id hf hlim

end Borelle

private theorem borelSpace_of_axis {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T] (a : ClockFit.Axis T)
    {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (CadlagMap T S) := by
  let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have h1 : evalSpace T S ≤ borel (CadlagMap T S) := evalSpace_le_borel (T := T) (S := S)
  have h2 : borel (CadlagMap T S) ≤ evalSpace T S := borel_le_evalSpace (T := T) (S := S) a
  exact ⟨le_antisymm h1 h2⟩

end EvaluationBorel

/-- [kallenberg2021], Lemma A5.3 (iii): the Borel σ-field of the Skorohod topology on the paths on
`ℝ≥0` is generated by the evaluations `x ↦ x t`. The space `S` is separable and metrizable; it need
not be complete. -/
theorem borelSpace_nnreal {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (CadlagMap ℝ≥0 S) :=
  EvaluationBorel.borelSpace_of_axis (T := ℝ≥0) (S := S) ClockFit.axis_nnreal

/-- [kallenberg2021], Lemma A5.3 (iii), for the time set `[0, 1]`: the Borel σ-field of the Skorohod
topology on the paths on `[0, 1]` is generated by the evaluations `x ↦ x t`. -/
theorem borelSpace_unitInterval {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] : BorelSpace (CadlagMap unitInterval S) :=
  EvaluationBorel.borelSpace_of_axis (T := unitInterval) (S := S) ClockFit.axis_unitInterval

end Kallenberg.Internal.FunctionalConvergence
