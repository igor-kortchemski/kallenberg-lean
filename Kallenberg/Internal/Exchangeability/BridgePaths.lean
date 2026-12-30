/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance

/-! # Paths of Brownian bridges, uniform times and versions

Almost sure properties of the random variables of the representation of exchangeable processes on
`[0, 1]`.
* A Brownian bridge is `0` at the times `0` and `1`; in `ℝᵈ` its values are measurable and its paths
  are continuous.
* Independent uniform times are distinct, and different from any given time; the coordinates of
  `[0, 1]^ℕ` are such times.
* Two versions of a process, one with continuous paths and one with càdlàg paths, are equal at all
  times.
* Measurability of the path of a random continuous function, and of the set of convergence of a
  series. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Brownian bridges -/

section Bridge

/-- The values of a real Brownian bridge are square integrable. -/
theorem memLp_two_of_isBrownianBridgeReal {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) (t : I) : MemLp (B t) 2 P :=
  (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- A real Brownian bridge is almost surely `0` at a time where its variance is `0`. -/
private lemma ae_eq_zero_of_variance_eq_zero {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) (t : I) (ht : Var[B t; P] = 0) :
    ∀ᵐ ω ∂P, B t ω = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  filter_upwards [ae_eq_integral_of_variance_eq_zero (memLp_two_of_isBrownianBridgeReal hB t) ht] with ω hω
  rw [hω, hB.integral_eval t]

/-- A real Brownian bridge is almost surely `0` at the time `0`. -/
theorem ae_apply_zero_of_isBrownianBridgeReal {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  refine ae_eq_zero_of_variance_eq_zero hB 0 ?_
  rw [← covariance_self (memLp_two_of_isBrownianBridgeReal hB 0).aemeasurable, hB.covariance_eval 0 0]
  simp

/-- A real Brownian bridge is almost surely `0` at the time `1`. -/
theorem ae_apply_one_of_isBrownianBridgeReal {B : I → Ω → ℝ} (hB : IsBrownianBridgeReal B P) : ∀ᵐ ω ∂P, B 1 ω = 0 := by
  refine ae_eq_zero_of_variance_eq_zero hB 1 ?_
  rw [← covariance_self (memLp_two_of_isBrownianBridgeReal hB 1).aemeasurable, hB.covariance_eval 1 1]
  simp

variable {d : ℕ} {B : I → Ω → EuclideanSpace ℝ (Fin d)}

/-- A Brownian bridge in `ℝᵈ` is almost surely `0` at the time `0`. -/
theorem ae_apply_zero_of_isBrownianBridgeVec (hB : IsBrownianBridgeVec B P) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦ ae_apply_zero_of_isBrownianBridgeReal (hB.isBrownianBridgeReal i)] with ω hω
  ext i
  exact hω i

/-- The values of a Brownian bridge in `ℝᵈ` are almost everywhere measurable. -/
theorem aemeasurable_of_isBrownianBridgeVec (hB : IsBrownianBridgeVec B P) (t : I) : AEMeasurable (B t) P := by
  have hcoord : AEMeasurable (fun ω : Ω ↦ fun i : Fin d ↦ B t ω i) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hB.isBrownianBridgeReal i).isGaussianProcess.aemeasurable t
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding.aemeasurable_comp_iff.mp hcoord

/-- The paths of a Brownian bridge in `ℝᵈ` are almost surely continuous. -/
theorem ae_continuous_of_isBrownianBridgeVec (hB : IsBrownianBridgeVec B P) : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω := by
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianBridgeReal i).cont] with ω hω
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi hω)

end Bridge

/-! ### Independent uniform times -/

section UniformTimes

variable {τ : ℕ → Ω → I}

/-- The coordinates of the space `[0, 1]^ℕ`, with the product of the uniform laws, are independent
uniform times. -/
theorem isUniformFamily_infinitePi :
    IsUniformFamily (fun j (r : ℕ → I) ↦ r j) (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) :=
  ⟨fun j ↦ measurable_pi_apply j, fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) j).hasLaw,
    iIndepFun_infinitePi (X := fun _ (x : I) ↦ x) fun _ ↦ measurable_id⟩

/-- A uniform time in `[0, 1]` is at most `t` with probability `t`, in the form of an integral. -/
theorem integral_indicator_Iic_unitInterval (t : I) : ∫ x : I, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) x = t := by
  rw [integral_indicator measurableSet_Iic, setIntegral_const, measureReal_def, unitInterval.volume_Iic,
    ENNReal.toReal_ofReal t.2.1, smul_eq_mul, mul_one]

/-- Uniform times are almost surely different from a given time. -/
theorem ae_forall_ne_of_isUniformFamily (hτ : IsUniformFamily τ P) (t : I) : ∀ᵐ ω ∂P, ∀ j, τ j ω ≠ t := by
  refine ae_all_iff.2 fun j ↦ ?_
  rw [ae_iff]
  simp only [not_not]
  rw [(hτ.hasLaw j).measure_eq (p := fun x ↦ x = t) (measurableSet_singleton t)]
  exact measure_singleton t

/-- Independent uniform times are almost surely distinct. -/
theorem ae_injective_of_isUniformFamily (hτ : IsUniformFamily τ P) : ∀ᵐ ω ∂P, Function.Injective fun j ↦ τ j ω := by
  have h : ∀ i j, i ≠ j → ∀ᵐ ω ∂P, τ i ω ≠ τ j ω := by
    intro i j hij
    have hτi : SigmaFinite (P.map (τ i)) := by rw [(hτ.hasLaw i).map_eq]; infer_instance
    have hτj : SigmaFinite (P.map (τ j)) := by rw [(hτ.hasLaw j).map_eq]; infer_instance
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map' (hτ.measurable i).aemeasurable (hτ.measurable j).aemeasurable hτi hτj).1
      (hτ.iIndepFun.indepFun hij)
    rw [(hτ.hasLaw i).map_eq, (hτ.hasLaw j).map_eq] at hmap
    have hdiag : (volume : Measure I).prod volume (Set.diagonal I) = 0 := by
      rw [Measure.measure_prod_null measurableSet_diagonal]
      filter_upwards with x
      simp [Set.diagonal]
    rw [← hmap, Measure.map_apply ((hτ.measurable i).prodMk (hτ.measurable j)) measurableSet_diagonal] at hdiag
    rw [ae_iff]
    simpa [Set.diagonal] using hdiag
  have h1 : ∀ᵐ ω ∂P, ∀ i j, i ≠ j → τ i ω ≠ τ j ω := by
    refine ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun ω h ↦ absurd hij h
    · exact (h i j hij).mono fun ω hω _ ↦ hω
  filter_upwards [h1] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

end UniformTimes

/-! ### Versions with continuous and with càdlàg paths -/

/-- Let `f` and `g` be processes on `[0, 1]` that are versions of each other. If almost surely the
paths of `f` are continuous and those of `g` are càdlàg, then almost surely `f` and `g` are equal at
all times. -/
theorem ae_forall_eq_of_isVersion_of_continuous_of_isCadlag {E : Type*} [TopologicalSpace E] [T2Space E] {f g : I → Ω → E}
    (hver : IsVersion P f g) (hf : ∀ᵐ ω ∂P, Continuous fun t : I ↦ f t ω) (hg : ∀ᵐ ω ∂P, IsCadlag fun t : I ↦ g t ω) :
    ∀ᵐ ω ∂P, ∀ t : I, f t ω = g t ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense I
  filter_upwards [(ae_ball_iff hDc).2 fun t _ ↦ hver t, hver 1, hf, hg] with ω hω h1 hfω hgω t
  rcases (unitInterval.le_one' : t ≤ 1).eq_or_lt with rfl | ht
  · exact h1
  · obtain ⟨u, -, hu, hut⟩ := hDd.exists_seq_strictAnti_tendsto_of_lt ht
    have h2 : Tendsto (fun n ↦ g (u n) ω) atTop (𝓝 (g t ω)) :=
      (show Tendsto (fun s : I ↦ g s ω) (𝓝[>] t) (𝓝 (g t ω)) from hgω.isRightContinuous t).comp
        (tendsto_nhdsWithin_iff.2 ⟨hut, Eventually.of_forall fun n ↦ (hu n).1.1⟩)
    exact tendsto_nhds_unique ((hfω.tendsto t).comp hut) (h2.congr fun n ↦ (hω (u n) (hu n).2).symm)

/-! ### Measurability -/

/-- The path of a random continuous function on `[0, 1]`, for the product σ-field, is measurable. -/
theorem measurable_coe_continuousMap {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun (w : C(I, E)) (t : I) ↦ w t :=
  measurable_pi_iff.2 fun t ↦ (continuous_eval_const t).measurable

/-- The set where a series of nonnegative measurable functions converges is measurable. -/
theorem measurableSet_setOf_summable {X : Type*} [MeasurableSpace X] {f : ℕ → X → ℝ} (hf : ∀ j, Measurable (f j))
    (h0 : ∀ j x, 0 ≤ f j x) : MeasurableSet {x | Summable fun j ↦ f j x} := by
  have h (x : X) : (Summable fun j ↦ f j x) ↔ ∑' j, ENNReal.ofReal (f j x) < ∞ := by
    refine ⟨fun h ↦ h.tsum_ofReal_lt_top, fun h ↦ ?_⟩
    simpa only [ENNReal.toReal_ofReal (h0 _ x)] using ENNReal.summable_toReal h.ne
  simp only [h]
  exact measurableSet_lt (Measurable.tsum fun j ↦ (hf j).ennreal_ofReal) measurable_const

/-- A measure preserving map has the law of the identity map. -/
theorem identDistrib_id_of_measurePreserving {X : Type*} {mX : MeasurableSpace X} {Q : Measure X} {π : Ω → X}
    (hπ : MeasurePreserving π P Q) : IdentDistrib id π Q P :=
  ⟨aemeasurable_id, hπ.aemeasurable, by rw [Measure.map_id, hπ.map_eq]⟩

end Kallenberg.Internal.Exchangeability
