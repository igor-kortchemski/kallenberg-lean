/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.StochasticEquations.SolutionSecondOrderOperator
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace

/-! # The local martingale problem does not depend on the filtration

Used for the statements of `Kallenberg.StochasticEquations.MartingaleProblems`.

The evaluation filtration of the path space is neither complete nor right-continuous, so the
localizing times of a local martingale problem are chosen optional on every path. They are the times
`clockTime a b n` at which the clock `regularClock a b` reaches the level `n`. This clock is the
integral of `∑ |a_ij| + ∑ |b_i|` as long as it is finite, and it is constant afterwards. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Integrals over `(0, t]` of progressive processes -/

section Progressive

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The integral `∫_0^t V_s ds` of a nonnegative progressive process is progressive. The filtration
is arbitrary. -/
theorem isProgressive_lintegral_Ioc {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : IsProgressive 𝓕 V) :
    IsProgressive 𝓕 fun t ω ↦ ∫⁻ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  let φ : (Set.Iic t × Ω) × ℝ≥0 → Set.Iic t × Ω := fun q ↦ (⟨min q.2 t, min_le_right q.2 t⟩, q.1.2)
  have hφ : Measurable φ :=
    ((measurable_snd.min measurable_const).subtype_mk).prodMk (measurable_snd.comp measurable_fst)
  let S : Set ((Set.Iic t × Ω) × ℝ≥0) := {q | 0 < q.2 ∧ q.2 ≤ (q.1.1 : ℝ≥0)}
  have hS0 : MeasurableSet {q : (Set.Iic t × Ω) × ℝ≥0 | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hS1 : MeasurableSet {q : (Set.Iic t × Ω) × ℝ≥0 | q.2 ≤ (q.1.1 : ℝ≥0)} := by
    have h : Measurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦ (q.1.1 : ℝ≥0) := (measurable_fst.comp measurable_fst).subtype_val
    exact measurableSet_le measurable_snd h
  have hS : MeasurableSet S := hS0.inter hS1
  have h := (((hV t).comp hφ).indicator hS).lintegral_prod_right' (ν := lebesgueNNReal)
  convert h using 1
  funext p
  beta_reduce
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Set.Ioc 0 (p.1 : ℝ≥0)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (p, s) ∈ S from hs)]
    simp only [Function.comp_apply, φ, min_eq_left (hs.2.trans p.1.2)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (p, s) ∉ S from hs)]

/-- The integral `∫_0^t V_s ds` of a real progressive process is progressive. The filtration is
arbitrary, and the integral is `0` where it does not exist. -/
theorem isStronglyProgressive_integral_Ioc {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    IsStronglyProgressive 𝓕 fun t ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  let φ : (Set.Iic t × Ω) × ℝ≥0 → Set.Iic t × Ω := fun q ↦ (⟨min q.2 t, min_le_right q.2 t⟩, q.1.2)
  have hφ : Measurable φ :=
    ((measurable_snd.min measurable_const).subtype_mk).prodMk (measurable_snd.comp measurable_fst)
  let S : Set ((Set.Iic t × Ω) × ℝ≥0) := {q | 0 < q.2 ∧ q.2 ≤ (q.1.1 : ℝ≥0)}
  have hS0 : MeasurableSet {q : (Set.Iic t × Ω) × ℝ≥0 | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hS1 : MeasurableSet {q : (Set.Iic t × Ω) × ℝ≥0 | q.2 ≤ (q.1.1 : ℝ≥0)} := by
    have h : Measurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦ (q.1.1 : ℝ≥0) := (measurable_fst.comp measurable_fst).subtype_val
    exact measurableSet_le measurable_snd h
  have hS : MeasurableSet S := hS0.inter hS1
  have h := (((hV t).comp_measurable hφ).indicator hS).integral_prod_right' (ν := lebesgueNNReal)
  convert h using 1
  funext p
  beta_reduce
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Set.Ioc 0 (p.1 : ℝ≥0)
  · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (show (p, s) ∈ S from hs)]
    simp only [Function.comp_apply, φ, min_eq_left (hs.2.trans p.1.2)]
  · simp only [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (p, s) ∉ S from hs)]

/-- The path of a progressive process is measurable. -/
theorem measurable_path_of_isProgressive {β : Type*} [MeasurableSpace β] {V : ℝ≥0 → Ω → β} (hV : IsProgressive 𝓕 V) (ω : Ω) :
    Measurable fun t ↦ V t ω := by
  have h1 (n : ℕ) : Measurable fun s : Set.Iic (n : ℝ≥0) ↦ V s ω := by
    let _ : MeasurableSpace Ω := 𝓕 n
    exact (hV n).comp measurable_prodMk_right
  intro B hB
  have h2 : (fun t ↦ V t ω) ⁻¹' B = ⋃ n : ℕ, ((↑) : Set.Iic (n : ℝ≥0) → ℝ≥0) '' ((fun s : Set.Iic (n : ℝ≥0) ↦ V s ω) ⁻¹' B) := by
    ext t
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact Set.mem_iUnion.2 ⟨n, ⟨t, hn⟩, h, rfl⟩
    · obtain ⟨n, s, hs, rfl⟩ := Set.mem_iUnion.1 h
      exact hs
  rw [h2]
  exact MeasurableSet.iUnion fun n ↦ (MeasurableEmbedding.subtype_coe measurableSet_Iic).measurableSet_image' (h1 n hB)

end Progressive

/-! ### Primitives of nonnegative functions -/

section Primitive

/-- The primitive of a nonnegative function is left-continuous, with values in `[0, ∞]`. -/
private lemma tendsto_lintegral_Ioc_left (h : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    Tendsto (fun s ↦ ∫⁻ r in Set.Ioc 0 s, h r ∂lebesgueNNReal) (𝓝[<] t) (𝓝 (∫⁻ r in Set.Ioc 0 t, h r ∂lebesgueNNReal)) := by
  have hmono : Monotone fun s : ℝ≥0 ↦ ∫⁻ r in Set.Ioc 0 s, h r ∂lebesgueNNReal := fun s s' hs ↦
    lintegral_mono_set (Set.Ioc_subset_Ioc_right hs)
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : Set.Iio (0 : ℝ≥0) = ∅ := by ext s; simp
    rw [h0, nhdsWithin_empty]
    exact tendsto_bot
  obtain ⟨u, humono, hut, hu⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 ht)
  have h1 : Tendsto (fun n ↦ ∫⁻ r in Set.Ioc 0 (u n), h r ∂lebesgueNNReal) atTop
      (𝓝 (∫⁻ r in Set.Ioc 0 t, h r ∂lebesgueNNReal)) := by
    have h2 : Monotone fun n ↦ Set.Ioc 0 (u n) := fun k n hkn ↦ Set.Ioc_subset_Ioc_right (humono.monotone hkn)
    have h3 := tendsto_measure_iUnion_atTop (μ := lebesgueNNReal.withDensity h) h2
    have h4 : (⋃ n, Set.Ioc 0 (u n)) = Set.Ioo 0 t := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
      refine ⟨fun ⟨n, h5, h6⟩ ↦ ⟨h5, h6.trans_lt (hut n).2⟩, fun ⟨h5, h6⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hu.eventually (Ioi_mem_nhds h6)).exists
      exact ⟨n, h5, le_of_lt hn⟩
    have h5 : lebesgueNNReal (Set.Ioc 0 t \ Set.Ioo 0 t) = 0 := by
      refine measure_mono_null (fun s hs ↦ ?_) (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton t)
      exact le_antisymm hs.1.2 (not_lt.1 fun h6 ↦ hs.2 ⟨hs.1.1, h6⟩)
    have h6 : ∫⁻ r in Set.Ioc 0 t, h r ∂lebesgueNNReal = ∫⁻ r in Set.Ioo 0 t, h r ∂lebesgueNNReal :=
      setLIntegral_congr (Filter.EventuallyLE.antisymm (ae_le_set.2 h5) (Set.Ioo_subset_Ioc_self.eventuallyLE))
    rw [h4, withDensity_apply _ measurableSet_Ioo, ← h6] at h3
    exact h3.congr fun n ↦ withDensity_apply _ measurableSet_Ioc
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (h1.eventually (Ioi_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsLT (hut n).2] with s hs
    exact lt_of_lt_of_le hn (hmono hs.1.le)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hmono (le_of_lt hs)).trans_lt hc

/-- The primitive of a nonnegative function is right-continuous at `t` if it is finite at some later
time. -/
private lemma tendsto_lintegral_Ioc_right {h : ℝ≥0 → ℝ≥0∞} {t u : ℝ≥0} (htu : t < u)
    (hu : ∫⁻ r in Set.Ioc 0 u, h r ∂lebesgueNNReal < ∞) :
    Tendsto (fun s ↦ ∫⁻ r in Set.Ioc 0 s, h r ∂lebesgueNNReal) (𝓝[>] t) (𝓝 (∫⁻ r in Set.Ioc 0 t, h r ∂lebesgueNNReal)) := by
  have h1 := tendsto_measure_biInter_gt (μ := lebesgueNNReal.withDensity h) (s := fun r : ℝ≥0 ↦ Set.Ioc 0 r) (a := t)
    (fun r _ ↦ measurableSet_Ioc.nullMeasurableSet) (fun i j _ hij ↦ Set.Ioc_subset_Ioc_right hij)
    ⟨u, htu, by rw [withDensity_apply _ measurableSet_Ioc]; exact hu.ne⟩
  have h2 : (⋂ r > t, Set.Ioc 0 r) = Set.Ioc 0 t := by
    ext s
    simp only [Set.mem_iInter, Set.mem_Ioc]
    refine ⟨fun h3 ↦ ⟨(h3 u htu).1, le_of_forall_gt_imp_ge_of_dense fun r hr ↦ (h3 r hr).2⟩, fun h3 r hr ↦ ⟨h3.1, h3.2.trans (le_of_lt hr)⟩⟩
  rw [h2, withDensity_apply _ measurableSet_Ioc] at h1
  exact h1.congr fun s ↦ withDensity_apply _ measurableSet_Ioc

/-- If the integrand is replaced by `0` once its primitive is infinite, the primitive becomes
continuous, with values in `[0, ∞]`. -/
private lemma continuous_lintegral_Ioc_indicator (g : ℝ≥0 → ℝ≥0∞) :
    Continuous fun t ↦ ∫⁻ s in Set.Ioc 0 t, {s | ∫⁻ r in Set.Ioc 0 s, g r ∂lebesgueNNReal < ∞}.indicator g s ∂lebesgueNNReal := by
  refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left'_right'.2 ⟨tendsto_lintegral_Ioc_left _ t, ?_⟩
  by_cases h : ∃ u > t, ∫⁻ r in Set.Ioc 0 u, g r ∂lebesgueNNReal < ∞
  · obtain ⟨u, htu, hu⟩ := h
    exact tendsto_lintegral_Ioc_right htu ((lintegral_mono fun s ↦ Set.indicator_le_self _ _ _).trans_lt hu)
  · push Not at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : t ≤ u := le_of_lt hu
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := t)) hu',
      lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
    have h1 : ∫⁻ s in Set.Ioc t u, {s | ∫⁻ r in Set.Ioc 0 s, g r ∂lebesgueNNReal < ∞}.indicator g s ∂lebesgueNNReal = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (show s ∉ {s | ∫⁻ r in Set.Ioc 0 s, g r ∂lebesgueNNReal < ∞} from not_lt.2 (h s hs.1)) g
    rw [h1, add_zero]

end Primitive

/-! ### The clock of a local martingale problem -/

section Clock

variable {d : ℕ}

/-- The clock of [kallenberg2021], condition (3) of Chapter 32: the integral
`A_t(x) = ∫_0^t (∑ |a_ij(s, x)| + ∑ |b_i(s, x)|) ds`, in `[0, ∞]`. It may jump from a finite value
to `∞`. -/
noncomputable def coefficientClock (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t, (∑ i, ∑ j, ‖a s x i j‖ₑ + ∑ i, ‖b s x i‖ₑ) ∂lebesgueNNReal

/-- The clock `D_t(x) = ∫_0^t 1 {A_s(x) < ∞} (∑ |a_ij(s, x)| + ∑ |b_i(s, x)|) ds`, where `A` is
`coefficientClock a b`. It is equal to `A_t(x)` as long as `A_t(x)` is finite, and constant
afterwards. For every path `x` it is continuous in `t`, with values in `[0, ∞]`. -/
noncomputable def regularClock (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t, {s | coefficientClock a b s x < ∞}.indicator (fun s ↦ ∑ i, ∑ j, ‖a s x i j‖ₑ + ∑ i, ‖b s x i‖ₑ) s ∂lebesgueNNReal

/-- The first time `τ_n(x) = inf {t ; D_t(x) ≥ n}` when the clock `D = regularClock a b` reaches the
level `n`. It is a stopping time for the raw filtration of the evaluations, see
`isStoppingTime_clockTime`. -/
noncomputable def clockTime (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (n : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) : WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × C(ℝ≥0, Fin d → ℝ) | (n : ℝ≥0∞) ≤ regularClock a b p.1 p.2} x

variable {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The coordinates of a progressive vector are progressive. -/
theorem isStronglyProgressive_coordinate (hb : IsProgressiveFunctional b) (i : Fin d) :
    IsStronglyProgressive (evalFiltration (Fin d → ℝ)) fun t x ↦ b t x i := fun t ↦
  (continuous_apply i).comp_stronglyMeasurable (hb t)

/-- The integrand of the clock is progressive. -/
theorem isProgressive_coefficientNorm (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    IsProgressive (evalFiltration (Fin d → ℝ)) fun t x ↦ ∑ i, ∑ j, ‖a t x i j‖ₑ + ∑ i, ‖b t x i‖ₑ :=
  (IsProgressive.finsetSum fun i _ ↦ IsProgressive.finsetSum fun j _ t ↦
    measurable_enorm.comp (isStronglyProgressive_entry ha i j t).measurable).add
      (IsProgressive.finsetSum fun i _ t ↦ measurable_enorm.comp (isStronglyProgressive_coordinate hb i t).measurable)

/-- The integral `A` is progressive for the raw filtration of the evaluations. -/
theorem isProgressive_coefficientClock (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    IsProgressive (evalFiltration (Fin d → ℝ)) (coefficientClock a b) :=
  isProgressive_lintegral_Ioc (isProgressive_coefficientNorm ha hb)

/-- The clock `D` is progressive for the raw filtration of the evaluations. -/
theorem isProgressive_regularClock (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) :
    IsProgressive (evalFiltration (Fin d → ℝ)) (regularClock a b) :=
  isProgressive_lintegral_Ioc fun t ↦ (isProgressive_coefficientNorm ha hb t).indicator
    (measurableSet_lt (isProgressive_coefficientClock ha hb t) measurable_const)

/-- The integral `A` is nondecreasing in time. -/
theorem coefficientClock_mono (x : C(ℝ≥0, Fin d → ℝ)) : Monotone fun t ↦ coefficientClock a b t x := fun _ _ hst ↦
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

/-- The clock `D` is nondecreasing in time. -/
theorem regularClock_mono (x : C(ℝ≥0, Fin d → ℝ)) : Monotone fun t ↦ regularClock a b t x := fun _ _ hst ↦
  lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)

/-- The clock `D` starts at `0`. -/
theorem regularClock_zero (x : C(ℝ≥0, Fin d → ℝ)) : regularClock a b 0 x = 0 := by
  simp [regularClock]

/-- The clock `D` is at most the integral `A`. -/
theorem regularClock_le_coefficientClock (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) : regularClock a b t x ≤ coefficientClock a b t x :=
  lintegral_mono fun s ↦ Set.indicator_le_self _ _ s

/-- The clock `D` is equal to the integral `A` as long as `A` is finite. -/
theorem regularClock_eq_of_lt_top {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : coefficientClock a b t x < ∞) :
    regularClock a b t x = coefficientClock a b t x :=
  setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
    Set.indicator_of_mem (show s ∈ {s | coefficientClock a b s x < ∞} from (coefficientClock_mono x hs.2).trans_lt h) _

/-- For every path, the clock `D` is continuous in time, with values in `[0, ∞]`. -/
theorem continuous_regularClock (x : C(ℝ≥0, Fin d → ℝ)) : Continuous fun t ↦ regularClock a b t x :=
  continuous_lintegral_Ioc_indicator _

/-- The time `τ_n` is at most `t` iff the clock at `t` is at least `n`. -/
theorem clockTime_le_iff {n : ℕ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} : clockTime a b n x ≤ t ↔ (n : ℝ≥0∞) ≤ regularClock a b t x := by
  refine ⟨fun h ↦ ?_, fun h ↦ sInf_le ⟨t, h, rfl⟩⟩
  have h1 : Tendsto (fun s ↦ regularClock a b s x) (𝓝[>] t) (𝓝 (regularClock a b t x)) :=
    (continuous_regularClock x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨_, ⟨s, hs, rfl⟩, hsu⟩ := sInf_lt_iff.1 (lt_of_le_of_lt h (WithTop.coe_lt_coe.2 hu))
  exact le_trans hs (regularClock_mono x (WithTop.coe_le_coe.1 hsu.le))

/-- Before the time `τ_n` the clock is less than `n`. -/
theorem lt_clockTime_iff {n : ℕ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} : (t : WithTop ℝ≥0) < clockTime a b n x ↔ regularClock a b t x < n := by
  rw [← not_le, clockTime_le_iff, not_le]

/-- Up to and including the time `τ_n` the clock is at most `n`. -/
theorem regularClock_le_of_le_clockTime {n : ℕ} {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (h : (t : WithTop ℝ≥0) ≤ clockTime a b n x) :
    regularClock a b t x ≤ n := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [regularClock_zero]
  have h1 : Tendsto (fun s ↦ regularClock a b s x) (𝓝[<] t) (𝓝 (regularClock a b t x)) :=
    (continuous_regularClock x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (s : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hs
  exact (lt_clockTime_iff.1 (hs'.trans_le h)).le

/-- The times `τ_n` are stopping times for the raw filtration of the evaluations. -/
theorem isStoppingTime_clockTime (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) (n : ℕ) :
    IsStoppingTime (evalFiltration (Fin d → ℝ)) (clockTime a b n) := by
  intro t
  have h : {x | clockTime a b n x ≤ t} = {x | (n : ℝ≥0∞) ≤ regularClock a b t x} := by
    ext x
    exact clockTime_le_iff
  rw [h]
  exact measurableSet_le measurable_const ((isProgressive_regularClock ha hb).adapted t)

/-- The times `τ_n` are nondecreasing in `n`. -/
theorem clockTime_mono (x : C(ℝ≥0, Fin d → ℝ)) : Monotone fun n ↦ clockTime a b n x := by
  intro k n hkn
  refine le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩
  exact clockTime_le_iff.2 (le_trans (Nat.cast_le.2 hkn) hs)

/-- If the integral `A` is finite at all times, the times `τ_n` tend to `∞`. -/
theorem tendsto_clockTime {x : C(ℝ≥0, Fin d → ℝ)} (h : ∀ t, coefficientClock a b t x < ∞) :
    Tendsto (fun n ↦ clockTime a b n x) atTop (𝓝 ⊤) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ absurd hc not_top_lt⟩
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 hc.ne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt ((regularClock_le_coefficientClock t x).trans_lt (h t)).ne
  filter_upwards [eventually_ge_atTop n] with k hk
  exact lt_clockTime_iff.2 (hn.trans_le (Nat.cast_le.2 hk))

end Clock

/-! ### The processes `M^f` along a path -/

section Process

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- The functions of `smoothCompactSupport` are of class `C²`. -/
theorem contDiff_two_of_mem_smoothCompactSupport {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) : ContDiff ℝ 2 f :=
  contDiff_infty.1 hf.1 2

/-- For `f` of class `C²` with compact support,
`|½ ∑ a_ij ∂²_ij f(x) + ∑ b_i ∂_i f(x)| ≤ K (∑ |a_ij| + ∑ |b_i|)`, with a constant `K` that depends
only on `f`. -/
theorem exists_enorm_secondOrderOperator_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ K : ℝ≥0, ∀ (A : Matrix (Fin d) (Fin d) ℝ) (β x : Fin d → ℝ),
      ‖secondOrderOperator A β f x‖ₑ ≤ K * (∑ i, ∑ j, ‖A i j‖ₑ + ∑ i, ‖β i‖ₑ) := by
  have hc1 (i : Fin d) : HasCompactSupport (partialDeriv i f) := hc.fderiv_apply ℝ _
  choose K1 hK1 using fun i ↦ exists_enorm_le (contDiff_partialDeriv_one hf i).continuous (hc1 i)
  choose K2 hK2 using fun i j ↦ exists_enorm_le (continuous_partialDeriv_two hf i j) ((hc1 j).fderiv_apply ℝ _)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, K = ∑ i, K1 i + ∑ i, ∑ j, K2 i j := ⟨_, rfl⟩
  have h1 (i : Fin d) : K1 i ≤ K := by
    rw [hK]
    exact (Finset.single_le_sum (f := K1) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans le_self_add
  have h2 (i j : Fin d) : K2 i j ≤ K := by
    rw [hK]
    exact ((Finset.single_le_sum (f := K2 i) (fun _ _ ↦ zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, K2 i j) (fun _ _ ↦ zero_le) (Finset.mem_univ i))).trans le_add_self
  refine ⟨K, fun A β x ↦ ?_⟩
  have h3 : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h4 : ‖∑ i, ∑ j, A i j * partialDeriv i (partialDeriv j f) x‖ₑ ≤ K * ∑ i, ∑ j, ‖A i j‖ₑ := by
    simp only [Finset.mul_sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    rw [enorm_mul, mul_comm]
    gcongr
    exact (hK2 i j x).trans (ENNReal.coe_le_coe.2 (h2 i j))
  have h5 : ‖∑ i, β i * partialDeriv i f x‖ₑ ≤ K * ∑ i, ‖β i‖ₑ := by
    simp only [Finset.mul_sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [enorm_mul, mul_comm]
    gcongr
    exact (hK1 i x).trans (ENNReal.coe_le_coe.2 (h1 i))
  rw [secondOrderOperator, mul_add]
  refine (enorm_add_le _ _).trans (add_le_add ?_ h5)
  rw [enorm_mul]
  exact (mul_le_of_le_one_left zero_le h3).trans h4

/-- The evaluation at `t` is measurable for the σ-field at `t` of the evaluation filtration. -/
theorem measurable_eval_evalFiltration (t : ℝ≥0) : Measurable[evalFiltration (Fin d → ℝ) t] fun x : C(ℝ≥0, Fin d → ℝ) ↦ x t :=
  measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance)
    t le_rfl le_rfl)

/-- For a continuous function `g`, the process `g(x_t)` is progressive for the evaluation
filtration. -/
theorem isStronglyProgressive_comp_eval {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) :
    IsStronglyProgressive (evalFiltration (Fin d → ℝ)) fun t x ↦ g (x t) :=
  StronglyAdapted.isStronglyProgressive_of_continuous
    (fun t ↦ hg.comp_stronglyMeasurable (measurable_eval_evalFiltration t).stronglyMeasurable) fun x ↦ hg.comp x.continuous

/-- The integrand `A_s f(x) = ½ ∑ a_ij(s, x) ∂²_ij f(x_s) + ∑ b_i(s, x) ∂_i f(x_s)` is progressive.
-/
theorem isStronglyProgressive_secondOrderOperator (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : IsStronglyProgressive (evalFiltration (Fin d → ℝ)) fun s x ↦ secondOrderOperator (a s x) (b s x) f (x s) :=
  ((isStronglyProgressive_const _ (1 / 2 : ℝ)).mul (IsStronglyProgressive.finsetSum fun i _ ↦ IsStronglyProgressive.finsetSum fun j _ ↦
    (isStronglyProgressive_entry ha i j).mul (isStronglyProgressive_comp_eval (continuous_partialDeriv_two hf i j)))).add
      (IsStronglyProgressive.finsetSum fun i _ ↦
        (isStronglyProgressive_coordinate hb i).mul (isStronglyProgressive_comp_eval (contDiff_partialDeriv_one hf i).continuous))

/-- The process `M^f` is progressive for the raw filtration of the evaluations, also on the paths
where the integral does not exist. -/
theorem isStronglyProgressive_martingaleProblemProcess (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsStronglyProgressive (evalFiltration (Fin d → ℝ)) (martingaleProblemProcess a b f) := by
  have h0 : IsStronglyProgressive (evalFiltration (Fin d → ℝ)) fun (_ : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) ↦ f (x 0) :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hf.continuous.comp_stronglyMeasurable (measurable_eval_evalFiltration 0).stronglyMeasurable).mono
        ((evalFiltration _).mono zero_le)) fun x ↦ continuous_const
  exact ((isStronglyProgressive_comp_eval hf.continuous).sub h0).sub
    (isStronglyProgressive_integral_Ioc (isStronglyProgressive_secondOrderOperator ha hb hf))

/-- The process `M^f` starts at `0`. -/
theorem martingaleProblemProcess_zero (f : (Fin d → ℝ) → ℝ) (x : C(ℝ≥0, Fin d → ℝ)) : martingaleProblemProcess a b f 0 x = 0 := by
  simp [martingaleProblemProcess]

/-- For `f` of class `C²` with compact support, `∫_0^t |A_s f(x)| ds ≤ K A_t(x)`, where
`A = coefficientClock a b`. -/
theorem exists_lintegral_secondOrderOperator_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) :
    ∃ K : ℝ≥0, ∀ (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
      ∫⁻ s in Set.Ioc 0 t, ‖secondOrderOperator (a s x) (b s x) f (x s)‖ₑ ∂lebesgueNNReal ≤ K * coefficientClock a b t x := by
  obtain ⟨K, hK⟩ := exists_enorm_secondOrderOperator_le hf hc
  refine ⟨K, fun t x ↦ ?_⟩
  rw [coefficientClock, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact lintegral_mono fun s ↦ hK _ _ _

/-- On a path where the clock is finite, the integrand `A_s f(x)` is integrable on every `(0, t]`.
-/
theorem integrableOn_secondOrderOperator (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {t : ℝ≥0} {x : C(ℝ≥0, Fin d → ℝ)} (hx : coefficientClock a b t x < ∞) :
    IntegrableOn (fun s ↦ secondOrderOperator (a s x) (b s x) f (x s)) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨K, hK⟩ := exists_lintegral_secondOrderOperator_le hf hc a b
  exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top
    (measurable_path_of_isProgressive (isStronglyProgressive_secondOrderOperator ha hb hf).isProgressive x)
    ((hK t x).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hx))

/-- On a path where the clock is finite at all times, the process `M^f` is continuous. -/
theorem continuous_martingaleProblemProcess (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {x : C(ℝ≥0, Fin d → ℝ)} (hx : ∀ t, coefficientClock a b t x < ∞) :
    Continuous fun t ↦ martingaleProblemProcess a b f t x :=
  ((hf.continuous.comp x.continuous).sub continuous_const).sub
    (continuous_integral_Ioc fun t ↦ integrableOn_secondOrderOperator ha hb hf hc (hx t))

/-- The process `M^f` stopped at `τ_n` is bounded by `K (n + 1)`, at all times and on every path
where the clock is finite at all times. -/
theorem exists_abs_stoppedProcess_clockTime_le {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) :
    ∃ K : ℝ, ∀ (n : ℕ) (x : C(ℝ≥0, Fin d → ℝ)), (∀ t, coefficientClock a b t x < ∞) → ∀ t,
      |stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x| ≤ K * (n + 1) := by
  obtain ⟨F, hF⟩ := exists_enorm_le hf.continuous hc
  obtain ⟨K, hK⟩ := exists_lintegral_secondOrderOperator_le hf hc a b
  refine ⟨((F + F + K : ℝ≥0) : ℝ), fun n x hx t ↦ ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s = (min (t : WithTop ℝ≥0) (clockTime a b n x)).untopA := ⟨_, rfl⟩
  have h1 : (s : WithTop ℝ≥0) ≤ clockTime a b n x := by
    rw [hs, Kallenberg.Internal.StochasticCalculus.coe_untopA_min]
    exact min_le_right _ _
  have h2 : coefficientClock a b s x ≤ n := by
    rw [← regularClock_eq_of_lt_top (hx s)]
    exact regularClock_le_of_le_clockTime h1
  have h3 : ‖martingaleProblemProcess a b f s x‖ₑ ≤ ((F + F + K * n : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    refine (enorm_sub_le).trans (add_le_add ((enorm_sub_le).trans (add_le_add (hF _) (hF _))) ?_)
    refine (enorm_integral_le_lintegral_enorm _).trans ((hK s x).trans ?_)
    gcongr
  have h4 : |martingaleProblemProcess a b f s x| ≤ ((F + F + K * n : ℝ≥0) : ℝ) := by
    rw [← Real.norm_eq_abs, ← coe_nnnorm]
    exact NNReal.coe_le_coe.2 (ENNReal.coe_le_coe.1 h3)
  have h5 : stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t x = martingaleProblemProcess a b f s x := by
    rw [hs]
    rfl
  rw [h5]
  refine h4.trans ?_
  push_cast
  have hF0 : (0 : ℝ) ≤ F := F.2
  have hK0 : (0 : ℝ) ≤ K := K.2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hF0 hn, mul_nonneg hK0 hn]

end Process

/-! ### Martingales, augmentations and images -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- A martingale with almost surely continuous paths is a martingale for the augmented filtration,
on the completed space. The filtration is arbitrary. -/
theorem martingale_augmentation_of_continuous {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) :
    Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))) N (𝓕.augmentation P) P.completion := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := hc.mono fun ω hω t ↦ hω.continuousWithinAt
  have h1 := Kallenberg.Internal.Martingale.submartingale_augmentation hN.submartingale hrc
  have h2 := Kallenberg.Internal.Martingale.submartingale_augmentation hN.neg.submartingale (hrc.mono fun _ hω ↦ hω.neg)
  exact martingale_iff.2 ⟨h2.neg.congr h1.1 fun t ↦ .of_forall fun ω ↦ neg_neg (N t ω), h1⟩

omit [IsProbabilityMeasure P] in
/-- The integral on a measurable set does not change if the measure is completed. -/
private lemma setIntegral_completion_eq {f : Ω → ℝ} (hf : Measurable f) {C : Set Ω} (hC : MeasurableSet C) :
    ∫ ω in C, f ω ∂P.completion = ∫ ω in C, f ω ∂P := by
  let f' : NullMeasurableSpace Ω P → ℝ := f
  let C' : Set (NullMeasurableSpace Ω P) := C
  have hC' : MeasurableSet C' := hC.nullMeasurableSet
  calc
    ∫ ω in C, f ω ∂P.completion = ∫ ω, C'.indicator f' ω ∂P.completion := by rw [integral_indicator hC']
    _ = ∫ ω, C.indicator f ω ∂P := Kallenberg.Internal.BrownianCalculus.integral_completion_eq_of_measurable P (hf.indicator hC)
    _ = ∫ ω in C, f ω ∂P := integral_indicator hC

/-- A martingale for the augmentation of `𝓕` is a martingale, on the original space, for every
filtration that is contained in the augmentation and to which it is adapted. -/
theorem martingale_of_martingale_augmentation {𝓗 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))) N (𝓕.augmentation P) P.completion)
    (h𝓗 : ∀ t A, MeasurableSet[𝓗 t] A → MeasurableSet[𝓕.augmentation P t] A) (had : StronglyAdapted 𝓗 N) : Martingale N 𝓗 P := by
  have hm (t : ℝ≥0) : Measurable (N t) := ((had t).mono (𝓗.le t)).measurable
  have hint (t : ℝ≥0) : Integrable (N t) P := by
    refine ⟨(hm t).aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 ?_⟩
    rw [← Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable (P := P) (hm t).enorm]
    exact hasFiniteIntegral_iff_enorm.1 (hN.integrable t).2
  have hP : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  refine ⟨had, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝓗.le s) (hint t) (fun C _ _ ↦ (hint s).integrableOn)
    (fun C hC _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  have h := hN.setIntegral_eq hst (h𝓗 s C hC)
  rwa [setIntegral_completion_eq (hm s) (𝓗.le s C hC), setIntegral_completion_eq (hm t) (𝓗.le s C hC)] at h

/-- If `N ∘ X` is a martingale for `𝓕`, and `X` is measurable from `𝓕 t` to `𝓖 t` for every `t`,
then `N` is a martingale for `𝓖` under the law of `X`. -/
theorem martingale_map {Ω' : Type*} {m' : MeasurableSpace Ω'} {𝓖 : Filtration ℝ≥0 m'} {X : Ω → Ω'} (hXm : Measurable X)
    (hX : ∀ t, Measurable[𝓕 t, 𝓖 t] X) {N : ℝ≥0 → Ω' → ℝ} (had : StronglyAdapted 𝓖 N)
    (hN : Martingale (fun t ω ↦ N t (X ω)) 𝓕 P) : Martingale N 𝓖 (P.map X) := by
  have hP : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hm (t : ℝ≥0) : StronglyMeasurable (N t) := (had t).mono (𝓖.le t)
  have hint (t : ℝ≥0) : Integrable (N t) (P.map X) :=
    (integrable_map_measure (hm t).aestronglyMeasurable hXm.aemeasurable).2 (hN.integrable t)
  refine ⟨had, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le s) (hint t) (fun C _ _ ↦ (hint s).integrableOn)
    (fun C hC _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  rw [setIntegral_map (𝓖.le s C hC) (hm s).aestronglyMeasurable hXm.aemeasurable,
    setIntegral_map (𝓖.le s C hC) (hm t).aestronglyMeasurable hXm.aemeasurable]
  exact hN.setIntegral_eq hst (hX s hC)

omit [IsProbabilityMeasure P] in
/-- Every event of `𝓕.rightCont t` belongs to the augmentation of `𝓕` at `t`. -/
private lemma measurableSet_augmentation_of_rightCont (t : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont t] A) :
    MeasurableSet[𝓕.augmentation P t] A :=
  P.le_completionWithin (𝓕.rightCont t) (𝓕.rightCont.le t) A hA

/-- A martingale with almost surely continuous paths is a martingale for the right-continuous
filtration `𝓕.rightCont`. -/
theorem martingale_rightCont_of_continuous {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) :
    Martingale N 𝓕.rightCont P :=
  martingale_of_martingale_augmentation (martingale_augmentation_of_continuous hN hc) measurableSet_augmentation_of_rightCont
    fun t ↦ (hN.stronglyAdapted t).mono (𝓕.le_rightCont t)

end Transfer

/-! ### Optional sampling for a raw filtration -/

section Sampling

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 m}

private lemma stoppedValue_min_natCast {N : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω < ⊤) :
    ∀ᶠ k : ℕ in atTop, stoppedValue N (fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω = stoppedValue N τ ω := by
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 h.ne
  obtain ⟨n, hn⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop n] with k hk
  have h1 : τ ω ≤ ((k : ℝ≥0) : WithTop ℝ≥0) := by
    rw [← ht]
    exact WithTop.coe_le_coe.2 (hn.trans (Nat.cast_le.2 hk))
  simp only [stoppedValue, min_eq_left h1]

/-- Variant of [kallenberg2021], Theorem 9.30, for a filtration `𝓖` that is neither complete nor
right-continuous: let `N` be a martingale for `𝓖`, almost surely bounded by a constant and with
continuous paths, and let `σ ≤ τ` be optional for `𝓖.rightCont`. Then `N_σ` and `N_τ` have the same
integral on every event `C` of the σ-field at `σ` on which `τ` is finite. -/
theorem setIntegral_stoppedValue_eq {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓖 P) {K : ℝ} (hK : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓖.rightCont σ)
    (hτ : IsStoppingTime 𝓖.rightCont τ) (hστ : ∀ᵐ ω ∂P, σ ω ≤ τ ω) {C : Set Ω} (hC : MeasurableSet[hσ.ambientSpace] C)
    (hfin : ∀ᵐ ω ∂P, ω ∈ C → τ ω < ⊤) : ∫ ω in C, stoppedValue N τ ω ∂P = ∫ ω in C, stoppedValue N σ ω ∂P := by
  have hCm : MeasurableSet C := hC.1
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ N t ω := hc.mono fun ω hω t ↦ hω.continuousWithinAt
  have hM := martingale_rightCont_of_continuous hN hc
  have hle : hσ.ambientSpace ≤ m := fun A hA ↦ hA.1
  have key (k : ℕ) : Integrable (stoppedValue N fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) P ∧
      Integrable (stoppedValue N fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) P ∧
        ∫ ω in C, stoppedValue N (fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω ∂P =
          ∫ ω in C, stoppedValue N (fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω ∂P := by
    have hk := isStoppingTime_const 𝓖.rightCont (k : ℝ≥0)
    have hb (ρ : Ω → WithTop ℝ≥0) : IsAEBoundedTime P fun ω ↦ min (ρ ω) ((k : ℝ≥0) : WithTop ℝ≥0) :=
      ⟨k, .of_forall fun ω ↦ min_le_right _ _⟩
    have h1 := Kallenberg.submartingale_stoppedValue_min_le_condExp hM.submartingale hrc hσ (hτ.min hk) (hb τ)
    have h2 := (Kallenberg.submartingale_stoppedValue_min_le_condExp hM.neg.submartingale (hrc.mono fun _ hω ↦ hω.neg) hσ
      (hτ.min hk) (hb τ)).2
    have h3 := (Kallenberg.submartingale_stoppedValue_min_le_condExp hM.submartingale hrc hσ (hσ.min hk) (hb σ)).1
    refine ⟨h1.1, h3, ?_⟩
    have h4 : stoppedValue N (fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
        P[stoppedValue N (fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) | hσ.ambientSpace] := by
      have h5 := condExp_neg (μ := P) (stoppedValue N fun ω ↦ min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) hσ.ambientSpace
      filter_upwards [h1.2, h2, h5, hστ] with ω h1 h2 h5 h6
      have h7 : min (σ ω) (min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) = min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0) := by
        rw [← min_assoc, min_eq_left h6]
      have h8 (N' : ℝ≥0 → Ω → ℝ) : stoppedValue N' (fun ω ↦ min (σ ω) (min (τ ω) ((k : ℝ≥0) : WithTop ℝ≥0))) ω =
          stoppedValue N' (fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω := by
        simp only [stoppedValue, h7]
      have h9 (ρ : Ω → WithTop ℝ≥0) : stoppedValue (-N) ρ = -stoppedValue N ρ := rfl
      rw [h8] at h1 h2
      rw [h9, h9, h5, Pi.neg_apply, Pi.neg_apply] at h2
      linarith
    rw [setIntegral_congr_ae hCm (h4.mono fun ω hω _ ↦ hω), setIntegral_condExp hle h1.1 hC]
  have hlim {ρ : Ω → WithTop ℝ≥0} (hρ : ∀ᵐ ω ∂P, ω ∈ C → ρ ω < ⊤)
      (hi : ∀ k : ℕ, Integrable (stoppedValue N fun ω ↦ min (ρ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) P) :
      Tendsto (fun k : ℕ ↦ ∫ ω in C, stoppedValue N (fun ω ↦ min (ρ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω ∂P) atTop
        (𝓝 (∫ ω in C, stoppedValue N ρ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K) (fun k ↦ (hi k).aestronglyMeasurable.restrict)
      (integrable_const _) (fun k ↦ ae_restrict_of_ae (hK.mono fun ω hω ↦ hω _)) ?_
    filter_upwards [ae_restrict_of_ae hρ, ae_restrict_mem hCm] with ω h1 h2
    exact tendsto_const_nhds.congr' ((stoppedValue_min_natCast (h1 h2)).mono fun k hk ↦ hk.symm)
  have hσfin : ∀ᵐ ω ∂P, ω ∈ C → σ ω < ⊤ := by
    filter_upwards [hfin, hστ] with ω h1 h2 h3 using h2.trans_lt (h1 h3)
  exact tendsto_nhds_unique ((hlim hfin fun k ↦ (key k).1).congr fun k ↦ (key k).2.2) (hlim hσfin fun k ↦ (key k).2.1)

end Sampling

/-! ### The local martingale problem in terms of true martingales -/

section Problem

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- A random path that is adapted to `𝓕` is measurable from `𝓕 t` to the σ-field at `t` of the
evaluation filtration. -/
theorem measurable_evalFiltration_of_adapted (hX : Adapted 𝓕 fun t ω ↦ X ω t) (t : ℝ≥0) :
    Measurable[𝓕 t, evalFiltration (Fin d → ℝ) t] X := by
  have h : (evalFiltration (Fin d → ℝ) t).comap X ≤ 𝓕 t := by
    change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance).comap X ≤ 𝓕 t
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact iSup₂_le fun s hs ↦ (hX s).comap_le.trans (𝓕.mono hs)
  exact measurable_iff_comap_le.2 h

/-- A random path that is adapted to a filtration is a random element of the path space. -/
theorem measurable_of_adapted_eval (hX : Adapted 𝓕 fun t ω ↦ X ω t) : Measurable X :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX t).mono (𝓕.le t) le_rfl

private lemma forall_coefficientClock_lt_top (h : ∀ n : ℕ, ∀ᵐ ω ∂P, coefficientClock a b n (X ω) < ∞) :
    ∀ᵐ ω ∂P, ∀ t, coefficientClock a b t (X ω) < ∞ := by
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (coefficientClock_mono (X ω) hn).trans_lt (hω n)

/-- Sufficient condition for the local martingale problem, on any filtered space: the clock is
almost surely finite and all processes `M^f` stopped at the times `τ_n` are martingales. -/
theorem isLocalMartingaleProblemSolution_of_forall_martingale (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) (hfin : ∀ n : ℕ, ∀ᵐ ω ∂P, coefficientClock a b n (X ω) < ∞)
    (h : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ n : ℕ,
      Martingale (fun t ω ↦ stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t (X ω)) 𝓕 P) :
    IsLocalMartingaleProblemSolution a b 𝓕 P X := by
  have hfin' := forall_coefficientClock_lt_top hfin
  have hXm := measurable_evalFiltration_of_adapted hX
  refine ⟨ha, hb, hX, hfin', fun f hf ↦ ⟨fun t ↦ ?_, fun n ω ↦ clockTime a b n (X ω), ⟨⟨fun n t ↦ ?_, ?_⟩, ?_⟩, fun n ↦ ?_⟩⟩
  · exact ((isStronglyProgressive_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hf)).stronglyAdapted t).comp_measurable
      (hXm t)
  · exact hXm t (isStoppingTime_clockTime ha hb n t)
  · filter_upwards [hfin'] with ω hω using tendsto_clockTime hω
  · exact .of_forall fun ω ↦ clockTime_mono (X ω)
  · have h1 := h f hf n
    convert h1 using 1
    funext t ω
    rw [martingaleProblemProcess_zero, sub_zero]
    rfl

variable [IsProbabilityMeasure P]

/-- If `X` solves the local martingale problem for an arbitrary filtration `𝓕`, the processes `M^f`
stopped at the times `τ_n` are martingales for the augmentation of `𝓕`. -/
theorem martingale_augmentation_of_isLocalMartingaleProblemSolution (h : IsLocalMartingaleProblemSolution a b 𝓕 P X)
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) (n : ℕ) :
    Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (fun t ω ↦ stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t (X ω)) (𝓕.augmentation P) P.completion := by
  have ha := h.isProgressiveFunctional_a
  have hb := h.isProgressiveFunctional_b
  have hf2 := contDiff_two_of_mem_smoothCompactSupport hf
  have hXm := measurable_evalFiltration_of_adapted h.adapted
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓕 P
  have hP : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ martingaleProblemProcess a b f t (X ω) := by
    filter_upwards [h.lintegral_lt_top] with ω hω
    exact continuous_martingaleProblemProcess ha hb hf2 hf.2 hω
  have hloc : IsLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))) (𝓕.augmentation P) P.completion
      fun t ω ↦ martingaleProblemProcess a b f t (X ω) := by
    obtain ⟨had, σ, hσ, hmart⟩ := h.isLocalMartingale f hf
    refine ⟨fun t ↦ (had t).mono (h3 t), σ, ⟨⟨fun n t ↦ h3 t _ (hσ.isStoppingTime n t), hσ.tendsto_top⟩, hσ.mono⟩, fun n ↦ ?_⟩
    have h4 : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess (fun t ω ↦ martingaleProblemProcess a b f t (X ω)) (σ n) t ω -
        martingaleProblemProcess a b f 0 (X ω) := by
      filter_upwards [hc] with ω hω
      exact (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (M := fun t ω ↦ martingaleProblemProcess a b f t (X ω)) hω (σ n)).sub
        continuous_const
    exact martingale_augmentation_of_continuous (m := m) (P := P) (𝓕 := 𝓕) (hmart n) h4
  have hτ : IsStoppingTime (m := (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))) (𝓕.augmentation P)
      fun ω ↦ clockTime a b n (X ω) := fun t ↦ h3 t _ (hXm t (isStoppingTime_clockTime ha hb n t))
  obtain ⟨K, hK⟩ := exists_abs_stoppedProcess_clockTime_le hf2 hf.2 a b
  exact Kallenberg.Internal.StochasticCalculus.martingale_of_isLocalMartingale_of_bounded (P := P.completion)
    (Kallenberg.Internal.StochasticCalculus.isLocalMartingale_stoppedProcess (P := P.completion) h2 hloc
      (hc.mono fun ω hω t ↦ hω.continuousWithinAt) hτ) (h.lintegral_lt_top.mono fun ω hω ↦ hK n (X ω) hω)

/-- If `X` solves the local martingale problem for an arbitrary filtration `𝓕`, the processes `M^f`
stopped at the times `τ_n` are martingales for `𝓕`. -/
theorem martingale_of_isLocalMartingaleProblemSolution (h : IsLocalMartingaleProblemSolution a b 𝓕 P X)
    {f : C₀(Fin d → ℝ, ℝ)} (hf : f ∈ smoothCompactSupport (Fin d → ℝ)) (n : ℕ) :
    Martingale (fun t ω ↦ stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n) t (X ω)) 𝓕 P := by
  have ha := h.isProgressiveFunctional_a
  have hb := h.isProgressiveFunctional_b
  refine martingale_of_martingale_augmentation (martingale_augmentation_of_isLocalMartingaleProblemSolution h hf n)
    (Kallenberg.augmentation_isLeast 𝓕 P).1.2.2 fun t ↦ ?_
  exact ((isStronglyProgressive_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hf)).stronglyAdapted_stoppedProcess
    (isStoppingTime_clockTime ha hb n) t).comp_measurable (measurable_evalFiltration_of_adapted h.adapted t)

/-- If `X` solves the local martingale problem for an arbitrary filtration on an arbitrary
probability space, the law of `X` solves the local martingale problem. -/
theorem isLocalMartingaleProblemLaw_map (h : IsLocalMartingaleProblemSolution a b 𝓕 P X) : IsLocalMartingaleProblemLaw a b (P.map X) := by
  have ha := h.isProgressiveFunctional_a
  have hb := h.isProgressiveFunctional_b
  have hXm := measurable_of_adapted_eval h.adapted
  refine ⟨(Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance,
    isLocalMartingaleProblemSolution_of_forall_martingale ha hb measurable_eval_evalFiltration (fun n ↦ ?_) fun f hf n ↦ ?_⟩
  · have h1 : MeasurableSet {x | coefficientClock a b n x < ∞} :=
      measurableSet_lt (((isProgressive_coefficientClock ha hb).adapted n).mono ((evalFiltration _).le _) le_rfl) measurable_const
    exact (ae_map_iff hXm.aemeasurable h1).2 (h.lintegral_lt_top.mono fun ω hω ↦ hω n)
  · exact martingale_map hXm (measurable_evalFiltration_of_adapted h.adapted)
      ((isStronglyProgressive_martingaleProblemProcess ha hb (contDiff_two_of_mem_smoothCompactSupport hf)).stronglyAdapted_stoppedProcess
        (isStoppingTime_clockTime ha hb n)) (martingale_of_isLocalMartingaleProblemSolution h hf n)

/-- The local martingale problem in terms of true martingales: a probability measure `Q` on the path
space solves the local martingale problem for `(a, b)` iff the integrals
`A_n = ∫_0^n (∑ |a_ij| + ∑ |b_i|) ds` are almost surely finite and every process `M^f`, stopped at a
time `τ_n`, is a martingale for the raw filtration of the evaluations. -/
theorem isLocalMartingaleProblemLaw_iff_forall_martingale (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] :
    IsLocalMartingaleProblemLaw a b Q ↔ (∀ n : ℕ, ∀ᵐ x ∂Q, coefficientClock a b n x < ∞) ∧
      ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ n : ℕ,
        Martingale (stoppedProcess (martingaleProblemProcess a b f) (clockTime a b n)) (evalFiltration (Fin d → ℝ)) Q :=
  ⟨fun h ↦ ⟨fun n ↦ h.isLocalMartingaleProblemSolution.lintegral_lt_top.mono fun _ hx ↦ hx n,
      fun _ hf n ↦ martingale_of_isLocalMartingaleProblemSolution h.isLocalMartingaleProblemSolution hf n⟩,
    fun h ↦ ⟨inferInstance, isLocalMartingaleProblemSolution_of_forall_martingale ha hb measurable_eval_evalFiltration h.1 h.2⟩⟩

end Problem

/-! ### The choice of the filtration -/

section Statement

variable {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-- Check of `IsLocalMartingaleProblemLaw`: `Q` solves the local martingale problem for `(a, b)` iff
it is the law of a process that solves it for some filtration on some probability space. In that
case the canonical process also solves it for the right-continuous and completed filtration. So the
choice of the filtration plays no role. -/
theorem isLocalMartingaleProblemLaw_iff_exists (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} :
    (IsLocalMartingaleProblemLaw a b Q ↔
      ∃ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : Ω → C(ℝ≥0, Fin d → ℝ)),
        IsProbabilityMeasure P ∧ IsLocalMartingaleProblemSolution a b 𝓕 P X ∧ P.map X = Q) ∧
      (IsLocalMartingaleProblemLaw a b Q →
        IsLocalMartingaleProblemSolution (Ω := NullMeasurableSpace C(ℝ≥0, Fin d → ℝ) Q) a b
          ((evalFiltration (Fin d → ℝ)).augmentation Q) Q.completion fun x ↦ x) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · have hQ := h.isProbabilityMeasure
    obtain ⟨h1, h2⟩ := (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 h
    have hup : Measurable (ULift.up : C(ℝ≥0, Fin d → ℝ) → ULift.{u} C(ℝ≥0, Fin d → ℝ)) := measurable_up
    have hupF (t : ℝ≥0) : Measurable[evalFiltration (Fin d → ℝ) t, (evalFiltration (Fin d → ℝ)).comap ULift.down measurable_down t]
        (ULift.up : C(ℝ≥0, Fin d → ℝ) → ULift.{u} C(ℝ≥0, Fin d → ℝ)) := by
      rintro _ ⟨B, hB, rfl⟩
      exact hB
    have hdown (t : ℝ≥0) : Measurable[(evalFiltration (Fin d → ℝ)).comap ULift.down measurable_down t, evalFiltration (Fin d → ℝ) t]
        (ULift.down : ULift.{u} C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ)) := fun B hB ↦ ⟨B, hB, rfl⟩
    refine ⟨ULift.{u} C(ℝ≥0, Fin d → ℝ), inferInstance, Q.map ULift.up, (evalFiltration (Fin d → ℝ)).comap ULift.down measurable_down,
      ULift.down, (Measure.isProbabilityMeasure_map_iff hup.aemeasurable).2 hQ,
      isLocalMartingaleProblemSolution_of_forall_martingale ha hb (fun t ↦ (measurable_eval_evalFiltration t).comp (hdown t)) (fun n ↦ ?_)
        fun f hf n ↦ ?_, ?_⟩
    · have h3 : MeasurableSet {x | coefficientClock a b n x < ∞} :=
        measurableSet_lt (((isProgressive_coefficientClock ha hb).adapted n).mono ((evalFiltration _).le _) le_rfl) measurable_const
      exact (ae_map_iff hup.aemeasurable (measurable_down h3)).2 (h1 n)
    · refine martingale_map hup hupF (fun t ↦ ?_) (h2 f hf n)
      exact ((isStronglyProgressive_martingaleProblemProcess ha hb
        (contDiff_two_of_mem_smoothCompactSupport hf)).stronglyAdapted_stoppedProcess (isStoppingTime_clockTime ha hb n) t).comp_measurable (hdown t)
    · rw [Measure.map_map measurable_down hup]
      exact Measure.map_id
  · rintro ⟨Ω, m, P, 𝓕, X, hP, hX, rfl⟩
    exact isLocalMartingaleProblemLaw_map hX
  · have hQ := h.isProbabilityMeasure
    have h1 := (Kallenberg.augmentation_isLeast (evalFiltration (Fin d → ℝ)) Q).1.2.2
    exact isLocalMartingaleProblemSolution_of_forall_martingale (P := Q.completion) ha hb
      (fun t ↦ (measurable_eval_evalFiltration t).mono (h1 t) le_rfl) (fun n ↦ h.isLocalMartingaleProblemSolution.lintegral_lt_top.mono fun _ hx ↦ hx n)
      fun f hf n ↦ martingale_augmentation_of_isLocalMartingaleProblemSolution h.isLocalMartingaleProblemSolution hf n

end Statement

end Kallenberg.Internal.StochasticEquations
