/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.OptionalJumpDefinitions
public import Kallenberg.Internal.JumpProcess.ReturnTimes
import all Kallenberg.Internal.JumpProcess.ReturnTimes
import Kallenberg.Internal.JumpProcess.Paths
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Backward derivative of a pure-jump semigroup Lemmas for [kallenberg2021], Theorem 13.9, on an arbitrary measurable state space.
-/

@[expose] public section

set_option linter.style.longFile 1700

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

/-- Under an optional rate kernel, the total rate at every state is finite. -/
theorem hasOptionalRateKernel_lt_top {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    (x : S) :
    α x Set.univ < ∞ := by
  obtain ⟨Ω, m, P, 𝓕, X, τ, hP, hX, hj, hτ, hαeq⟩ := hα.2 x
  have hPprob : IsProbabilityMeasure P := hP
  have hτm : Measurable τ := hτ.measurable'
  have hpos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω := by
    filter_upwards [hj] with ω hω
    have hpure : IsPureJumpPath fun t ↦ X t ω := hω.2.1
    have hτeq : τ ω = jumpTime (fun t ↦ X t ω) 1 := hω.2.2
    rw [hτeq, Kallenberg.Internal.JumpProcess.jumpTime_one]
    exact Kallenberg.Internal.JumpProcess.lt_nextJump hpure 0
  have hint : ∫⁻ ω, timeToENNReal (τ ω) ∂P ≠ 0 := by
    intro hzero
    have hae : timeToENNReal ∘ τ =ᵐ[P] 0 :=
      (lintegral_eq_zero_iff (Kallenberg.Internal.JumpProcess.measurable_timeToENNReal.comp hτm)).1 hzero
    obtain ⟨ω, hωpos, hωzero⟩ := (hpos.and (ae_iff.1 hae)).exists
    change timeToENNReal (τ ω) = 0 at hωzero
    cases hτω : τ ω with
    | top => simp [timeToENNReal, hτω] at hωzero
    | coe r =>
      rw [hτω] at hωzero
      have h : (r : ℝ≥0∞) = 0 := hωzero
      have hr0 : r = 0 := by exact_mod_cast h
      rw [hτω, hr0] at hωpos
      simp at hωpos
  have hαuniv : α x Set.univ =
      (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ * P {ω | τ ω ≠ ⊤} := by
    simpa using hαeq Set.univ MeasurableSet.univ
  rw [hαuniv]
  have hprob : P {ω | τ ω ≠ ⊤} ≤ 1 := prob_le_one
  have hinv : (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hint)
  calc
    (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ * P {ω | τ ω ≠ ⊤}
        ≤ (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ * 1 :=
          mul_le_mul_right hprob (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹
    _ = (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ := mul_one _
    _ < ∞ := hinv

/-- The law at a deterministic time of a Markov process started from a Dirac mass is the transition
kernel. -/
private theorem map_X_eq_transition {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {μ : ℝ≥0 → Kernel S S} (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {x : S} (hX0 : ∀ᵐ ω ∂P, X 0 ω = x) (t : ℝ≥0) :
    P.map (X t) = μ t x := by
  have hmap0 : P.map (X 0) = Measure.dirac x := by
    calc
      P.map (X 0) = P.map (fun _ => x) := Measure.map_congr hX0
      _ = P Set.univ • Measure.dirac x := Measure.map_const P x
      _ = Measure.dirac x := by simp
  rw [Kallenberg.Internal.Markov.map_eq_bind_initial hX t, hmap0]
  exact Measure.dirac_bind (Kernel.measurable (μ t)) x

/-- Measurability of the transition operator applied to a measurable function. -/
private theorem measurable_transition {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    (t : ℝ≥0) {f : S → ℝ} (hf : Measurable f) :
    Measurable fun y => ∫ z, f z ∂μ t y :=
  (StronglyMeasurable.integral_kernel (κ := μ t) hf.stronglyMeasurable).measurable

/-- At time zero the transition operator is the identity. -/
private theorem transition_zero_apply {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) {f : S → ℝ}
    (hf : Measurable f) (y : S) :
    ∫ z, f z ∂μ 0 y = f y := by
  rw [hμ.zero, Kernel.id_apply]
  exact integral_dirac' f y hf.stronglyMeasurable

/-- The semigroup law for the transition operator on a bounded measurable function. -/
private theorem transition_add {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    (hμ : Kernel.IsTransitionSemigroup μ) {f : S → ℝ} (hf : Measurable f)
    (hbdd : ∃ C, ∀ x, |f x| ≤ C) (s t : ℝ≥0) (y : S) :
    ∫ z, f z ∂μ (s + t) y = ∫ w, (∫ z, f z ∂μ t w) ∂μ s y := by
  obtain ⟨C, hC⟩ := hbdd
  let κ : Kernel Unit S := Kernel.const Unit (μ s y)
  have hcomp : ((μ t) ∘ₖ κ) () = (μ s y).bind (μ t) := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hprob : IsProbabilityMeasure (((μ t) ∘ₖ κ) ()) := by
    rw [hcomp, ← Kernel.comp_apply, ← hμ.add s t]
    exact (hμ.isMarkovKernel (s + t)).isProbabilityMeasure y
  have hle : Integrable f (((μ t) ∘ₖ κ) ()) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have h1 := Kernel.integral_comp (κ := κ) (η := μ t) (a := ()) hle
  rw [hcomp, Kernel.const_apply] at h1
  rw [hμ.add s t, Kernel.comp_apply]
  exact h1

/-- Right-continuity at zero of the transition operator, from every state. -/
private theorem tendsto_transition_nhdsGT_zero {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (y : S) :
    Tendsto (fun h : ℝ≥0 => ∫ z, f z ∂μ h y) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f y)) := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨Ω, m, P, 𝓕, X, τ, hP, hX, hj, hτ, hαeq⟩ := hα.2 y
  have hPprob : IsProbabilityMeasure P := hP
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = y := hj.mono fun ω hω => hω.1
  have hval (h : ℝ≥0) : (∫ z, f z ∂μ h y) = ∫ ω, f (X h ω) ∂P := by
    rw [← map_X_eq_transition hX hX0 h,
      MeasureTheory.integral_map (hXm h).aemeasurable hf.aestronglyMeasurable]
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun h : ℝ≥0 => f (X h ω)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f y)) := by
    filter_upwards [hj] with ω hω
    have hpure : IsPureJumpPath fun t ↦ X t ω := hω.2.1
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), f y = f (X h ω) := by
      filter_upwards [hpure.eventually_right 0] with h hh
      rw [hh, hω.1]
    exact tendsto_const_nhds.congr' hev
  have htend := tendsto_integral_filter_of_norm_le_const
    (μ := P) (l := 𝓝[>] (0 : ℝ≥0))
    (F := fun (h : ℝ≥0) (ω : Ω) => f (X h ω)) (f := fun _ => f y)
    (Eventually.of_forall fun h => (hf.comp (hXm h)).aestronglyMeasurable)
    ⟨C, Eventually.of_forall fun h => by
      filter_upwards [hj] with ω hω
      rw [Real.norm_eq_abs]
      exact hC (X h ω)⟩
    hlim
  have hconst : ∫ ω, f y ∂P = f y := by
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [hconst] at htend
  exact htend.congr' (Eventually.of_forall fun h => (hval h).symm)

/-- The transition function of a bounded measurable function is continuous in time. -/
theorem continuous_transition_of_hasOptionalRateKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    Continuous fun t : ℝ≥0 ↦ ∫ z, f z ∂μ t x := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨Ω, m, P, 𝓕, X, τ, hP, hX, hj, hτ, hαeq⟩ := hα.2 x
  have hPprob : IsProbabilityMeasure P := hP
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = x := hj.mono fun ω hω => hω.1
  have hlaw (t : ℝ≥0) : P.map (X t) = μ t x := map_X_eq_transition hX hX0 t
  have hval (t : ℝ≥0) : (∫ z, f z ∂μ t x) = ∫ ω, f (X t ω) ∂P := by
    rw [← hlaw t, MeasureTheory.integral_map (hXm t).aemeasurable hf.aestronglyMeasurable]
  have hTbdd : ∀ (t : ℝ≥0) (y : S), |∫ z, f z ∂μ t y| ≤ C := by
    intro t y
    have hprob : IsProbabilityMeasure (μ t y) := (hα.1.isMarkovKernel t).isProbabilityMeasure y
    have h := norm_integral_le_of_norm_le_const (μ := μ t y) (f := f) (C := C)
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
    simpa [Real.norm_eq_abs, measureReal_def, probReal_univ] using h
  rw [continuous_iff_continuousAt]
  intro t
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
  · -- left continuity
    by_cases ht : t = 0
    · subst ht
      have hempty : (Set.Iio (0 : ℝ≥0)) = ∅ := by ext s; simp
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by rw [hempty, nhdsWithin_empty]
      rw [ContinuousWithinAt, hbot]
      exact tendsto_bot
    · have hsub0 : Tendsto (fun s : ℝ≥0 => t - s) (𝓝[<] t) (𝓝 0) := by
        have h : Tendsto (fun s : ℝ≥0 => t - s) (𝓝 t) (𝓝 (t - t)) :=
          (continuous_sub_left t).tendsto t
        have h' : Tendsto (fun s : ℝ≥0 => t - s) (𝓝[<] t) (𝓝 (t - t)) :=
          h.mono_left nhdsWithin_le_nhds
        rwa [tsub_self] at h'
      have hsub : Tendsto (fun s : ℝ≥0 => t - s) (𝓝[<] t) (𝓝[>] (0 : ℝ≥0)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub0 ?_
        filter_upwards [show ∀ᶠ s : ℝ≥0 in 𝓝[<] t, s < t from self_mem_nhdsWithin] with s hs
        exact tsub_pos_of_lt hs
      have hlim : ∀ᵐ ω ∂P,
          Tendsto (fun s : ℝ≥0 => (∫ z, f z ∂μ (t - s) (X s ω)) - f (X s ω))
            (𝓝[<] t) (𝓝 0) := by
        filter_upwards [hj] with ω hω
        have hpure : IsPureJumpPath fun t ↦ X t ω := hω.2.1
        obtain ⟨a, ha⟩ := hpure.eventually_left t
        have hbase : Tendsto (fun s : ℝ≥0 =>
            (∫ z, f z ∂μ (t - s) a) - f a) (𝓝[<] t) (𝓝 0) := by
          have h1 := (tendsto_transition_nhdsGT_zero hα hf ⟨C, hC⟩ a).comp hsub
          have h2 := h1.sub_const (f a)
          simpa using h2
        refine hbase.congr' (ha.mono fun s hs => ?_)
        dsimp only
        rw [hs]
      have hmeas : ∀ᶠ s : ℝ≥0 in 𝓝[<] t,
          AEStronglyMeasurable (fun ω => (∫ z, f z ∂μ (t - s) (X s ω)) - f (X s ω)) P :=
        Eventually.of_forall fun s =>
          (((measurable_transition (t - s) hf).comp (hXm s)).sub
            (hf.comp (hXm s))).aestronglyMeasurable
      have hbound : ∃ C' : ℝ, ∀ᶠ s : ℝ≥0 in 𝓝[<] t,
          ∀ᵐ ω ∂P, ‖(∫ z, f z ∂μ (t - s) (X s ω)) - f (X s ω)‖ ≤ C' := by
        refine ⟨2 * C, Eventually.of_forall fun s => ?_⟩
        filter_upwards [hj] with ω hω
        rw [Real.norm_eq_abs]
        calc
          |(∫ z, f z ∂μ (t - s) (X s ω)) - f (X s ω)|
              ≤ |∫ z, f z ∂μ (t - s) (X s ω)| + |f (X s ω)| := abs_sub _ _
          _ ≤ C + C := add_le_add (hTbdd (t - s) (X s ω)) (hC (X s ω))
          _ = 2 * C := by ring
      have htend := tendsto_integral_filter_of_norm_le_const (μ := P) (l := 𝓝[<] t)
        (F := fun (s : ℝ≥0) (ω : Ω) =>
          (∫ z, f z ∂μ (t - s) (X s ω)) - f (X s ω))
        (f := fun _ => (0 : ℝ)) hmeas hbound hlim
      have hzero : ∫ ω, (0 : ℝ) ∂P = 0 := by simp
      rw [hzero] at htend
      have hdiff : Tendsto (fun s : ℝ≥0 => (∫ z, f z ∂μ t x) -
          (∫ z, f z ∂μ s x)) (𝓝[<] t) (𝓝 0) := by
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hst : s ≤ t := le_of_lt hs
        have hsum : s + (t - s) = t := by
          rw [add_comm, tsub_add_cancel_of_le hst]
        have hprob : IsProbabilityMeasure (μ s x) := (hα.1.isMarkovKernel s).isProbabilityMeasure x
        have h1 : (∫ z, f z ∂μ t x) =
            ∫ y, (∫ z, f z ∂μ (t - s) y) ∂μ s x := by
          simpa [hsum] using transition_add hα.1 hf ⟨C, hC⟩ s (t - s) x
        have hint1 : Integrable (fun y => ∫ z, f z ∂μ (t - s) y) (μ s x) := by
          refine Integrable.of_bound (measurable_transition (t - s) hf).aestronglyMeasurable C
            (Eventually.of_forall fun y => by
              simpa [Real.norm_eq_abs] using hTbdd (t - s) y)
        have hint2 : Integrable (fun y => f y) (μ s x) := by
          refine Integrable.of_bound hf.aestronglyMeasurable C
            (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC y)
        have h3 : (∫ z, f z ∂μ t x) - (∫ z, f z ∂μ s x) =
            ∫ y, ((∫ z, f z ∂μ (t - s) y) - f y) ∂μ s x := by
          rw [h1]
          exact (integral_sub hint1 hint2).symm
        rw [h3, ← hlaw s]
        exact (MeasureTheory.integral_map (hXm s).aemeasurable
          (((measurable_transition (t - s) hf).sub hf).aestronglyMeasurable)).symm
      have hdiff' : Tendsto (fun s : ℝ≥0 => (∫ z, f z ∂μ s x) -
          (∫ z, f z ∂μ t x)) (𝓝[<] t) (𝓝 0) := by
        have h := hdiff.neg
        simpa [neg_sub] using h
      exact (tendsto_sub_nhds_zero_iff).1 hdiff'
  · -- right continuity
    have hlim : ∀ᵐ ω ∂P,
        Tendsto (fun s : ℝ≥0 => f (X s ω)) (𝓝[>] t) (𝓝 (f (X t ω))) := by
      filter_upwards [hj] with ω hω
      refine tendsto_const_nhds.congr' ((hω.2.1.eventually_right t).mono fun s hs => ?_)
      dsimp only
      rw [hs]
    have hmeas : ∀ᶠ s : ℝ≥0 in 𝓝[>] t,
        AEStronglyMeasurable (fun ω => f (X s ω)) P :=
      Eventually.of_forall fun s => (hf.comp (hXm s)).aestronglyMeasurable
    have hbound : ∃ C' : ℝ, ∀ᶠ s : ℝ≥0 in 𝓝[>] t,
        ∀ᵐ ω ∂P, ‖f (X s ω)‖ ≤ C' := by
      refine ⟨C, Eventually.of_forall fun s => ?_⟩
      filter_upwards [hj] with ω hω
      rw [Real.norm_eq_abs]
      exact hC (X s ω)
    have htend := tendsto_integral_filter_of_norm_le_const (μ := P) (l := 𝓝[>] t)
      (F := fun (s : ℝ≥0) (ω : Ω) => f (X s ω))
      (f := fun ω => f (X t ω)) hmeas hbound hlim
    have hres := htend.congr' (Eventually.of_forall fun s => (hval s).symm)
    rwa [← hval t] at hres

/-- The value of a process with almost surely pure-jump paths at a measurable extended random time
is almost everywhere measurable, with no assumption on measurable singletons. -/
private theorem aemeasurable_X_tau {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω => X ((τ ω).untopD 0) ω) P := by
  obtain ⟨ω₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨Y, hYm, hYeq⟩ :=
    Kallenberg.Internal.JumpProcess.exists_measurable_pureJumpPath (P := P) hX hj
  have hmeas : Measurable fun ω => (Y ω).1 ((τ ω).untopD 0) :=
    Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_uncurry.comp
      ((hτ.untopD 0).prodMk hYm)
  have hae : (fun ω => X ((τ ω).untopD 0) ω) =ᵐ[P]
      fun ω => (Y ω).1 ((τ ω).untopD 0) := by
    filter_upwards [hYeq] with ω hω
    rw [hω]
  exact hmeas.aemeasurable.congr hae.symm

/-- On a good path, the state before the first jump is the initial state. -/
private theorem eq_x_of_lt_tau_of_good {Ω S : Type*} {x : S} {X : ℝ≥0 → Ω → S}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hω : X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) < τ ω) : X u ω = x := by
  have hpure : IsPureJumpPath fun t ↦ X t ω := hω.2.1
  have hτeq : τ ω = jumpTime (fun t ↦ X t ω) 1 := hω.2.2
  rw [hτeq, Kallenberg.Internal.JumpProcess.jumpTime_one] at hu
  rw [← hω.1]
  exact Kallenberg.Internal.JumpProcess.eq_of_lt_nextJump (s := 0) (r := u)
    (by positivity : (0 : ℝ≥0) ≤ u) hu

/-- The expected first jump time of an optional rate kernel is nonzero. -/
private theorem lintegral_timeToENNReal_tau_ne_zero {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0}
    {x : S} (hτ : Measurable τ)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1) :
    ∫⁻ ω, timeToENNReal (τ ω) ∂P ≠ 0 := by
  have hpos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω := by
    filter_upwards [hj] with ω hω
    have hpure : IsPureJumpPath fun t ↦ X t ω := hω.2.1
    have hτeq : τ ω = jumpTime (fun t ↦ X t ω) 1 := hω.2.2
    rw [hτeq, Kallenberg.Internal.JumpProcess.jumpTime_one]
    exact Kallenberg.Internal.JumpProcess.lt_nextJump hpure 0
  intro hzero
  have hae : timeToENNReal ∘ τ =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff (Kallenberg.Internal.JumpProcess.measurable_timeToENNReal.comp hτ)).1 hzero
  obtain ⟨ω, hωpos, hωzero⟩ := (hpos.and (ae_iff.1 hae)).exists
  change timeToENNReal (τ ω) = 0 at hωzero
  cases hτω : τ ω with
  | top => simp [timeToENNReal, hτω] at hωzero
  | coe r =>
    rw [hτω] at hωzero
    have h : (r : ℝ≥0∞) = 0 := hωzero
    have hr0 : r = 0 := by exact_mod_cast h
    rw [hτω, hr0] at hωpos
    simp at hωpos

/-- On an event of the past, the law of the process at a later time is the image by the transition
kernel of the law of the current state. -/
private theorem setIntegral_transition_eq {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {μ : ℝ≥0 → Kernel S S} (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
    {φ : S → ℝ} (hφ : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C) :
    ∫ ω in A, φ (X t ω) ∂P =
      ∫ y, (∫ z, φ z ∂μ (t - s) y) ∂((P.restrict A).map (X s)) := by
  obtain ⟨C, hC⟩ := hφb
  have hmarkov : IsMarkovKernel (μ (t - s)) := hX.isMarkovKernel hst
  have hXm (u : ℝ≥0) : Measurable (X u) := (hX.adapted u).mono (𝓕.le u) le_rfl
  have hmap : (P.restrict A).map (X t) = (μ (t - s)) ∘ₘ (P.restrict A).map (X s) :=
    (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓕.le s)
      (hX.adapted s) (hXm t) (μ (t - s))).1 (hX.condProb hst) A hA
  have hleft : ∫ ω in A, φ (X t ω) ∂P =
      ∫ x, φ x ∂((P.restrict A).map (X t)) :=
    (MeasureTheory.integral_map (hXm t).aemeasurable hφ.aestronglyMeasurable).symm
  rw [hleft, hmap]
  let ν : Measure S := (P.restrict A).map (X s)
  let κ : Kernel Unit S := Kernel.const Unit ν
  have hcomp : ((μ (t - s)) ∘ₖ κ) () = (μ (t - s)) ∘ₘ ν := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  have hfin : IsFiniteMeasure (((μ (t - s)) ∘ₖ κ) ()) := by
    rw [hcomp]
    infer_instance
  have hle : Integrable φ (((μ (t - s)) ∘ₖ κ) ()) :=
    Integrable.of_bound hφ.aestronglyMeasurable C
      (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  have h1 := Kernel.integral_comp (κ := κ) (η := μ (t - s)) (a := ()) hle
  rw [hcomp, Kernel.const_apply] at h1
  exact h1

/-- Evaluation of a process at a natural random time multiplied by a fixed time is measurable. -/
private theorem measurable_X_eval_nat {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    {ρ : Ω → ℕ} (hρ : Measurable ρ) (h : ℝ≥0) :
    Measurable fun ω => X ((ρ ω : ℕ) * h) ω := by
  intro B hB
  have hset : (fun ω => X ((ρ ω : ℕ) * h) ω) ⁻¹' B =
      ⋃ k : ℕ, {ω | ρ ω = k} ∩ X ((k : ℝ≥0) * h) ⁻¹' B := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      exact ⟨ρ ω, rfl, hω⟩
    · rintro ⟨k, hk, hω⟩
      simpa [hk] using hω
  rw [hset]
  exact MeasurableSet.iUnion fun k =>
    (hρ (measurableSet_singleton k)).inter ((hX _) hB)

/-- A sum over the natural numbers whose terms vanish past a fixed index. -/
private theorem tsum_ite_lt_eq (h : ℝ≥0∞) (M : ℕ) :
    (∑' k : ℕ, if k < M then h else 0) = M * h := by
  rw [tsum_eq_sum (s := Finset.range M) (f := fun k : ℕ => if k < M then h else 0)]
  · rw [Finset.sum_congr rfl (g := fun _ => h)]
    · simp
    · intro k hk
      exact ite_eq_left (Finset.mem_range.1 hk)
  · intro k hk
    exact ite_eq_right (by simpa using hk)

/-- The event that a stopping time exceeds a deterministic time is measurable. -/
private theorem measurableSet_lt_tau {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) < τ ω} := by
  have h := hτ.measurableSet_le t
  have hset : {ω | (t : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rw [hset]
  exact h.compl

/-- The sum of the tail probabilities at a grid of mesh `h` is comparable to the expected time. -/
private theorem stopped_sum_bounds {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {h : ℝ≥0} (hh : 0 < h)
    (hτm : Measurable τ) :
    let t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
    let A : ℕ → Set Ω := fun k => {ω | (t k : WithTop ℝ≥0) < τ ω}
    let S : ℝ≥0∞ := ∑' k : ℕ, P (A k)
    (∫⁻ ω, timeToENNReal (τ ω) ∂P ≤ (h : ℝ≥0∞) * S ∧
      (h : ℝ≥0∞) * S ≤ ∫⁻ ω, timeToENNReal (τ ω) ∂P + (h : ℝ≥0∞)) ∧
    (h : ℝ≥0∞) * S =
      ∫⁻ ω, (∑' k : ℕ, if (t k : WithTop ℝ≥0) < τ ω then (h : ℝ≥0∞) else 0) ∂P := by
  intro t A S
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (𝓕.le (t k)) _ (measurableSet_lt_tau hτ (t k))
  have hsum_top : (∑' k : ℕ, (h : ℝ≥0∞)) = ⊤ := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine le_antisymm le_top (le_of_forall_lt ?_)
    intro b hb
    have hbtop : b ≠ ⊤ := ne_top_of_lt hb
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := (h : ℝ≥0∞)) (b := b)
      (by exact_mod_cast hh.ne') hbtop
    refine lt_of_lt_of_le hn ?_
    have hsum_eq : (∑ k ∈ Finset.range n, (h : ℝ≥0∞)) = (n : ℝ≥0∞) * (h : ℝ≥0∞) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hsum_eq]
    exact le_iSup (fun m : ℕ => ∑ k ∈ Finset.range m, (h : ℝ≥0∞)) n
  have hg : (fun ω => ∑' k : ℕ, if (t k : WithTop ℝ≥0) < τ ω then (h : ℝ≥0∞) else 0) =
      fun ω => ∑' k : ℕ, (A k).indicator (fun _ => (h : ℝ≥0∞)) ω := by
    funext ω
    refine tsum_congr fun k => ?_
    simp only [A, Set.mem_ofPred_eq, Set.indicator_apply]
  have hInt_eq : (h : ℝ≥0∞) * S =
      ∫⁻ ω, (∑' k : ℕ, if (t k : WithTop ℝ≥0) < τ ω then (h : ℝ≥0∞) else 0) ∂P := by
    rw [hg]
    change (h : ℝ≥0∞) * (∑' k : ℕ, P (A k)) =
      ∫⁻ ω, (∑' k : ℕ, (A k).indicator (fun _ => (h : ℝ≥0∞)) ω) ∂P
    rw [← ENNReal.tsum_mul_left]
    rw [MeasureTheory.lintegral_tsum]
    · refine tsum_congr fun k => ?_
      rw [MeasureTheory.lintegral_indicator_const (hAmeas k) (h : ℝ≥0∞)]
    · intro k
      exact (Measurable.indicator measurable_const (hAmeas k)).aemeasurable
  have hg_eq_top : (∑' k : ℕ, if (t k : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0) then
      (h : ℝ≥0∞) else 0) = ⊤ := by
    have heq : (∑' k : ℕ, if (t k : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0) then
        (h : ℝ≥0∞) else 0) = ∑' k : ℕ, (h : ℝ≥0∞) := by
      refine tsum_congr fun k => ?_
      rw [ite_eq_left (WithTop.coe_lt_top (t k))]
    rw [heq, hsum_top]
  refine ⟨⟨?_, ?_⟩, hInt_eq⟩
  · calc
      ∫⁻ ω, timeToENNReal (τ ω) ∂P ≤
          ∫⁻ ω, (∑' k : ℕ, if (t k : WithTop ℝ≥0) < τ ω then
            (h : ℝ≥0∞) else 0) ∂P := by
        refine lintegral_mono fun ω => ?_
        cases hτω : τ ω with
        | top =>
          rw [hg_eq_top]
          change (∞ : ℝ≥0∞) ≤ ∞
          exact le_rfl
        | coe r =>
          have hcond (k : ℕ) : (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) ↔ k < ⌈r / h⌉₊ := by
            dsimp only [t]
            rw [WithTop.coe_lt_coe, Nat.lt_ceil, lt_div_iff₀ hh]
          have hsum_eq : (∑' k : ℕ,
              if (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) then (h : ℝ≥0∞) else 0) =
              ((⌈r / h⌉₊ : ℝ≥0) : ℝ≥0∞) * (h : ℝ≥0∞) := by
            have hcongr : (∑' k : ℕ,
                if (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) then (h : ℝ≥0∞) else 0) =
                ∑' k : ℕ, if k < ⌈r / h⌉₊ then (h : ℝ≥0∞) else 0 := by
              refine tsum_congr fun k => ?_
              by_cases hk : k < ⌈r / h⌉₊
              · rw [ite_eq_left ((hcond k).2 hk), ite_eq_left hk]
              · rw [ite_eq_right (fun h' => hk ((hcond k).1 h')), ite_eq_right hk]
            rw [hcongr]
            exact tsum_ite_lt_eq (h : ℝ≥0∞) ⌈r / h⌉₊
          have hMlo : r ≤ (⌈r / h⌉₊ : ℝ≥0) * h := by
            have h1 : r / h ≤ (⌈r / h⌉₊ : ℝ≥0) := Nat.le_ceil _
            calc
              r = (r / h) * h := (div_mul_cancel₀ r (ne_of_gt hh)).symm
              _ ≤ (⌈r / h⌉₊ : ℝ≥0) * h := mul_le_mul_left h1 h
          have hMlo' : (r : ℝ≥0∞) ≤ ((⌈r / h⌉₊ : ℝ≥0) : ℝ≥0∞) * (h : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
            exact hMlo
          rw [show timeToENNReal (↑r : WithTop ℝ≥0) = (r : ℝ≥0∞) from rfl, hsum_eq]
          exact hMlo'
      _ = (h : ℝ≥0∞) * S := hInt_eq.symm
  · calc
      (h : ℝ≥0∞) * S =
          ∫⁻ ω, (∑' k : ℕ, if (t k : WithTop ℝ≥0) < τ ω then
            (h : ℝ≥0∞) else 0) ∂P := hInt_eq
      _ ≤ ∫⁻ ω, (timeToENNReal (τ ω) + (h : ℝ≥0∞)) ∂P := by
        refine lintegral_mono fun ω => ?_
        cases hτω : τ ω with
        | top =>
          rw [hg_eq_top]
          change (∞ : ℝ≥0∞) ≤ ∞ + (h : ℝ≥0∞)
          exact le_top
        | coe r =>
          have hcond (k : ℕ) : (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) ↔ k < ⌈r / h⌉₊ := by
            dsimp only [t]
            rw [WithTop.coe_lt_coe, Nat.lt_ceil, lt_div_iff₀ hh]
          have hsum_eq : (∑' k : ℕ,
              if (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) then (h : ℝ≥0∞) else 0) =
              ((⌈r / h⌉₊ : ℝ≥0) : ℝ≥0∞) * (h : ℝ≥0∞) := by
            have hcongr : (∑' k : ℕ,
                if (t k : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0) then (h : ℝ≥0∞) else 0) =
                ∑' k : ℕ, if k < ⌈r / h⌉₊ then (h : ℝ≥0∞) else 0 := by
              refine tsum_congr fun k => ?_
              by_cases hk : k < ⌈r / h⌉₊
              · rw [ite_eq_left ((hcond k).2 hk), ite_eq_left hk]
              · rw [ite_eq_right (fun h' => hk ((hcond k).1 h')), ite_eq_right hk]
            rw [hcongr]
            exact tsum_ite_lt_eq (h : ℝ≥0∞) ⌈r / h⌉₊
          have hMhi : (⌈r / h⌉₊ : ℝ≥0) * h ≤ r + h := by
            have h1 : (⌈r / h⌉₊ : ℝ≥0) < r / h + 1 :=
              Nat.ceil_lt_add_one (by positivity : 0 ≤ r / h)
            have hlt : (⌈r / h⌉₊ : ℝ≥0) * h < r + h := by
              calc
                (⌈r / h⌉₊ : ℝ≥0) * h < (r / h + 1) * h := mul_lt_mul_of_pos_right h1 hh
                _ = r + h := by rw [add_mul, div_mul_cancel₀ r (ne_of_gt hh), one_mul]
            exact hlt.le
          have hMhi' : ((⌈r / h⌉₊ : ℝ≥0) : ℝ≥0∞) * (h : ℝ≥0∞) ≤
              (r : ℝ≥0∞) + (h : ℝ≥0∞) := by
            rw [← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe]
            exact hMhi
          rw [show timeToENNReal (↑r : WithTop ℝ≥0) = (r : ℝ≥0∞) from rfl, hsum_eq]
          exact hMhi'
      _ = ∫⁻ ω, timeToENNReal (τ ω) ∂P + (h : ℝ≥0∞) := by
        have hmeas : Measurable fun ω => timeToENNReal (τ ω) :=
          Kallenberg.Internal.JumpProcess.measurable_timeToENNReal.comp hτm
        rw [MeasureTheory.lintegral_add_left hmeas,
          MeasureTheory.lintegral_const, MeasureTheory.IsProbabilityMeasure.measure_univ, mul_one]

/-- The partial sums of a finite sum of measures converge in `ℝ` to its total mass. -/
private theorem tendsto_partial_sum_toReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hSfin : (∑' k : ℕ, P (A k)) < ∞) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, P.real (A k)) atTop
      (𝓝 (∑' k : ℕ, P (A k)).toReal) := by
  have hpart := ENNReal.tendsto_nat_tsum (fun k => P (A k))
  have h : Tendsto (fun n : ℕ => ENNReal.toReal (∑ k ∈ Finset.range n, P (A k))) atTop
      (𝓝 (∑' k : ℕ, P (A k)).toReal) :=
    (ENNReal.tendsto_toReal (ne_of_lt hSfin)).comp hpart
  have hEq : (fun n : ℕ => ENNReal.toReal (∑ k ∈ Finset.range n, P (A k))) =
      fun n : ℕ => ∑ k ∈ Finset.range n, P.real (A k) := by
    funext n
    rw [ENNReal.toReal_sum (fun k _ => measure_ne_top P (A k))]
    rfl
  rwa [hEq] at h

/-- Expectation of one term of the stopped-grid telescoping sum. -/
private theorem grid_term_expectation {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0} {x : S}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    (hτ : IsStoppingTime 𝓕 τ)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C)
    {h : ℝ≥0} (k : ℕ) :
    ∫ ω, (if (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω then
        f (X ((((k + 1 : ℕ) : ℝ≥0) * h : ℝ≥0)) ω) -
          f (X (((k : ℝ≥0) * h : ℝ≥0)) ω) else 0) ∂P =
      P.real {ω | (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω} *
        (∫ z, f z ∂μ h x - f x) := by
  obtain ⟨C, hC⟩ := hbdd
  have hprob : IsProbabilityMeasure P := inferInstance
  let t : ℕ → ℝ≥0 := fun j => (j : ℝ≥0) * h
  let A : Set Ω := {ω | (t k : WithTop ℝ≥0) < τ ω}
  have hAmeasF : MeasurableSet[𝓕 (t k)] A := measurableSet_lt_tau hτ (t k)
  have hAmeas : MeasurableSet A := (𝓕.le (t k)) _ hAmeasF
  have hXm (u : ℝ≥0) : Measurable (X u) := (hX.adapted u).mono (𝓕.le u) le_rfl
  have hsucc : t (k + 1) = t k + h := by
    dsimp only [t]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hdiff : t (k + 1) - t k = h := by
    rw [hsucc, add_tsub_cancel_left]
  have hle : t k ≤ t (k + 1) := by
    rw [hsucc]
    exact le_add_right le_rfl
  have hfun : (fun ω => if ((k : ℝ≥0) * h : ℝ≥0) < τ ω then
        f (X ((((k + 1 : ℕ) : ℝ≥0) * h : ℝ≥0)) ω) -
          f (X (((k : ℝ≥0) * h : ℝ≥0)) ω) else 0) =
      A.indicator (fun ω => f (X (t (k + 1)) ω) - f (X (t k) ω)) := by
    funext ω
    simp only [A, t, Set.indicator_apply, Set.mem_ofPred_eq]
  have hXeqA : ∀ᵐ ω ∂P, ω ∈ A → X (t k) ω = x := by
    filter_upwards [hj] with ω hω hin
    exact eq_x_of_lt_tau_of_good hω hin
  have hae_restrict : X (t k) =ᵐ[P.restrict A] fun _ => x :=
    (ae_restrict_iff' hAmeas).2 hXeqA
  have hmapA : (P.restrict A).map (X (t k)) = P A • Measure.dirac x := by
    calc
      (P.restrict A).map (X (t k)) = (P.restrict A).map (fun _ => x) :=
        Measure.map_congr hae_restrict
      _ = (P.restrict A) Set.univ • Measure.dirac x := Measure.map_const _ x
      _ = P A • Measure.dirac x := by rw [Measure.restrict_apply_univ]
  have hint1 : Integrable (fun ω => f (X (t (k + 1)) ω)) P :=
    Integrable.of_bound (hf.comp (hXm _)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC (X (t (k + 1)) ω))
  have hint2 : Integrable (fun ω => f (X (t k) ω)) P :=
    Integrable.of_bound (hf.comp (hXm _)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC (X (t k) ω))
  have hfirst : ∫ ω in A, f (X (t (k + 1)) ω) ∂P =
      P.real A * (∫ z, f z ∂μ h x) := by
    have hstep := setIntegral_transition_eq hX hle hAmeasF hf ⟨C, hC⟩
    rw [hstep, hdiff, hmapA]
    rw [MeasureTheory.integral_smul_measure]
    rw [integral_dirac' _ _ (measurable_transition h hf).stronglyMeasurable]
    rw [smul_eq_mul]
    rfl
  have hsecond : ∫ ω in A, f (X (t k) ω) ∂P = P.real A * f x := by
    have hcongr : (fun ω => f (X (t k) ω)) =ᵐ[P.restrict A] fun _ => f x := by
      filter_upwards [hae_restrict] with ω hω
      rw [hω]
    calc
      ∫ ω in A, f (X (t k) ω) ∂P = ∫ ω, f (X (t k) ω) ∂(P.restrict A) := rfl
      _ = ∫ ω, f x ∂(P.restrict A) := integral_congr_ae hcongr
      _ = P.real A * f x := by
        rw [integral_const, smul_eq_mul]
        congr 1
        rw [Measure.real, Measure.real, Measure.restrict_apply_univ]
  rw [hfun, integral_indicator hAmeas, integral_sub hint1.integrableOn hint2.integrableOn,
    hfirst, hsecond, mul_sub]

/-- Comparison of a grid time with a finite time. -/
private theorem grid_lt_tau_iff {h : ℝ≥0} (hh : 0 < h) (r : ℝ≥0) (k : ℕ) :
    ((((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < (↑r : WithTop ℝ≥0)) ↔ k < ⌈r / h⌉₊ := by
  rw [WithTop.coe_lt_coe, Nat.lt_ceil, lt_div_iff₀ hh]

/-- For a finite mean jump time, the stopped-grid identity gives the expectation at the rounded
time in terms of the tail sum and the semigroup increment. -/
private theorem stopped_grid_expectation {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0} {x : S}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    (hτ : IsStoppingTime 𝓕 τ)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C)
    {h : ℝ≥0} (hh : 0 < h)
    (hSfin : (∑' k : ℕ, P {ω | (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω}) < ∞) :
    ∫ ω, (if τ ω = ⊤ then 0 else
        f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) ∂P =
      (∫ z, f z ∂μ h x - f x) *
        (∑' k : ℕ, P {ω | (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω}).toReal := by
  obtain ⟨C, hC⟩ := hbdd
  have hPprob : IsProbabilityMeasure P := inferInstance
  have hτm : Measurable τ := hτ.measurable'
  have hXm (u : ℝ≥0) : Measurable (X u) := (hX.adapted u).mono (𝓕.le u) le_rfl
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f (X 0 ω₀))) (hC (X 0 ω₀))
  let t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
  let A : ℕ → Set Ω := fun k => {ω | (t k : WithTop ℝ≥0) < τ ω}
  let S : ℝ≥0∞ := ∑' k : ℕ, P (A k)
  have hSfin' : S < ∞ := hSfin
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (𝓕.le (t k)) _ (measurableSet_lt_tau hτ (t k))
  let Y : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range n, if (t k : WithTop ℝ≥0) < τ ω then
      (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0
  let ρ : Ω → ℕ := fun ω => if τ ω = ⊤ then 0 else ⌈(τ ω).untopD 0 / h⌉₊
  let Yinf : Ω → ℝ := fun ω => if τ ω = ⊤ then 0 else
    f (X (t (ρ ω)) ω) - f (X 0 ω)
  have hρ_meas : Measurable ρ := by
    refine Measurable.ite (hτm (measurableSet_singleton ⊤)) measurable_const ?_
    exact ((hτm.untopD 0).div_const h).nat_ceil
  have hYinf_meas : Measurable Yinf := by
    have hXρ : Measurable fun ω => X (t (ρ ω)) ω := by
      have := measurable_X_eval_nat hXm hρ_meas h
      simpa [t] using this
    refine Measurable.ite (hτm (measurableSet_singleton ⊤)) measurable_const ?_
    exact (hf.comp hXρ).sub (hf.comp (hXm 0))
  have hterm_meas (k : ℕ) : Measurable fun ω =>
      if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0 := by
    refine Measurable.ite (hAmeas k) ?_ measurable_const
    exact (hf.comp (hXm _)).sub (hf.comp (hXm _))
  have hY_meas (n : ℕ) : Measurable (Y n) := by
    dsimp only [Y]
    exact Finset.measurable_sum _ fun k _ => hterm_meas k
  have hterm_bound (k : ℕ) : ∀ᵐ ω ∂P,
      ‖(if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0)‖ ≤ 2 * C := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    by_cases hk : (t k : WithTop ℝ≥0) < τ ω
    · rw [ite_eq_left hk]
      calc
        |f (X (t (k + 1)) ω) - f (X (t k) ω)|
            ≤ |f (X (t (k + 1)) ω)| + |f (X (t k) ω)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    · rw [ite_eq_right hk, abs_zero]
      linarith
  have hterm_int (k : ℕ) : Integrable (fun ω =>
      if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) P :=
    Integrable.of_bound (hterm_meas k).aestronglyMeasurable (2 * C) (hterm_bound k)
  have hYn (n : ℕ) : ∫ ω, Y n ω ∂P =
      (∑ k ∈ Finset.range n, P.real (A k)) * (∫ z, f z ∂μ h x - f x) := by
    dsimp only [Y]
    rw [integral_finsetSum (Finset.range n) (fun k _ => hterm_int k)]
    calc
      ∑ k ∈ Finset.range n, ∫ ω, (if (t k : WithTop ℝ≥0) < τ ω then
          (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) ∂P
          = ∑ k ∈ Finset.range n, P.real (A k) * (∫ z, f z ∂μ h x - f x) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact grid_term_expectation hX hj hτ hf ⟨C, hC⟩ k
      _ = (∑ k ∈ Finset.range n, P.real (A k)) * (∫ z, f z ∂μ h x - f x) := by
            rw [Finset.sum_mul]
  have hY_bound (n : ℕ) : ∀ᵐ ω ∂P, |Y n ω| ≤ 2 * C := by
    filter_upwards [hj] with ω hω
    have hτeq : τ ω = jumpTime (fun t ↦ X t ω) 1 := hω.2.2
    by_cases htop : τ ω = ⊤
    · have hzero : Y n ω = 0 := by
        dsimp only [Y]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : (t k : WithTop ℝ≥0) < τ ω := by
          rw [htop]; exact WithTop.coe_lt_top _
        rw [ite_eq_left hlt]
        have h1 := eq_x_of_lt_tau_of_good hω hlt
        have h2 : (t (k + 1) : WithTop ℝ≥0) < τ ω := by
          rw [htop]; exact WithTop.coe_lt_top _
        have h3 := eq_x_of_lt_tau_of_good hω h2
        rw [h1, h3, sub_self]
      rw [hzero, abs_zero]
      linarith
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      let hM : ℕ := ⌈r / h⌉₊
      have hltM (k : ℕ) : (t k : WithTop ℝ≥0) < τ ω ↔ k < hM := by
        rw [← hr]
        dsimp only [t, hM]
        exact grid_lt_tau_iff hh r k
      let m := min n hM
      have hY_eq : Y n ω = f (X (t m) ω) - f (X (t 0) ω) := by
        dsimp only [Y]
        have h1 : ∑ k ∈ Finset.range n, (if (t k : WithTop ℝ≥0) < τ ω then
              (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) =
            ∑ k ∈ Finset.range m, (f (X (t (k + 1)) ω) - f (X (t k) ω)) := by
          rw [← Finset.sum_subset (Finset.range_mono (min_le_left n hM))]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [ite_eq_left ((hltM k).2 (lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right n hM)))]
          · intro k hkn hknot
            have hkM : ¬ k < hM := fun hlt =>
              hknot (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hkn) hlt))
            rw [ite_eq_right (fun h' => hkM ((hltM k).1 h'))]
        rw [h1, Finset.sum_range_sub (fun k : ℕ => f (X (t k) ω)) m]
      rw [hY_eq]
      calc
        |f (X (t m) ω) - f (X (t 0) ω)|
            ≤ |f (X (t m) ω)| + |f (X (t 0) ω)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Yinf ω)) := by
    filter_upwards [hj] with ω hω
    by_cases htop : τ ω = ⊤
    · have hzero : ∀ n, Y n ω = 0 := by
        intro n
        dsimp only [Y]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : (t k : WithTop ℝ≥0) < τ ω := by
          rw [htop]; exact WithTop.coe_lt_top _
        rw [ite_eq_left hlt]
        have h1 := eq_x_of_lt_tau_of_good hω hlt
        have h2 : (t (k + 1) : WithTop ℝ≥0) < τ ω := by
          rw [htop]; exact WithTop.coe_lt_top _
        have h3 := eq_x_of_lt_tau_of_good hω h2
        rw [h1, h3, sub_self]
      have hYinf0 : Yinf ω = 0 := by simp [Yinf, htop]
      rw [hYinf0]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [hzero n]
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      let hM : ℕ := ⌈r / h⌉₊
      have hltM (k : ℕ) : (t k : WithTop ℝ≥0) < τ ω ↔ k < hM := by
        rw [← hr]
        dsimp only [t, hM]
        exact grid_lt_tau_iff hh r k
      have hYinf_val : Yinf ω = f (X (t hM) ω) - f (X 0 ω) := by
        dsimp only [Yinf, ρ]
        rw [ite_eq_right htop, ite_eq_right htop, ← hr, WithTop.untopD_coe]
      have hev : ∀ᶠ n : ℕ in atTop, Y n ω = Yinf ω := by
        filter_upwards [eventually_ge_atTop hM] with n hn
        rw [hYinf_val]
        dsimp only [Y]
        have hsum_eq : ∑ k ∈ Finset.range n, (if (t k : WithTop ℝ≥0) < τ ω then
              (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) =
            ∑ k ∈ Finset.range hM, (f (X (t (k + 1)) ω) - f (X (t k) ω)) := by
          rw [← Finset.sum_subset (Finset.range_mono hn)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [ite_eq_left ((hltM k).2 (Finset.mem_range.1 hk))]
          · intro k hkn hknot
            have hkM : ¬ k < hM := fun hlt =>
              hknot (Finset.mem_range.2 hlt)
            rw [ite_eq_right (fun h' => hkM ((hltM k).1 h'))]
        rw [hsum_eq, Finset.sum_range_sub (fun k : ℕ => f (X (t k) ω)) hM]
        have ht0 : t 0 = 0 := by simp [t]
        rw [ht0]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hten := tendsto_integral_filter_of_norm_le_const (μ := P) (l := atTop)
    (F := Y) (f := Yinf)
    (Eventually.of_forall fun n => (hY_meas n).aestronglyMeasurable)
    ⟨2 * C, Eventually.of_forall fun n => (hY_bound n).mono fun ω hω => by
      simpa [Real.norm_eq_abs] using hω⟩
    hYlim
  have hpart := tendsto_partial_sum_toReal (A := A) hSfin'
  have hmul : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, P.real (A k)) *
      (∫ z, f z ∂μ h x - f x)) atTop
      (𝓝 ((∑' k : ℕ, P (A k)).toReal * (∫ z, f z ∂μ h x - f x))) :=
    hpart.mul_const _
  have hten' : Tendsto (fun n : ℕ => ∫ ω, Y n ω ∂P) atTop
      (𝓝 ((∑' k : ℕ, P (A k)).toReal * (∫ z, f z ∂μ h x - f x))) :=
    hmul.congr' (Eventually.of_forall fun n => (hYn n).symm)
  have heq := tendsto_nhds_unique hten hten'
  have hfun_eq : Yinf = fun ω => (if τ ω = ⊤ then 0 else
      f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) := by
    funext ω
    by_cases hω : τ ω = ⊤
    · simp [Yinf, hω]
    · simp [t, Yinf, ρ, hω]
  rw [← hfun_eq]
  calc
    ∫ ω, Yinf ω ∂P = (∑' k : ℕ, P (A k)).toReal * (∫ z, f z ∂μ h x - f x) := heq
    _ = (∫ z, f z ∂μ h x - f x) * (∑' k : ℕ, P (A k)).toReal := mul_comm _ _
    _ = (∫ z, f z ∂μ h x - f x) *
        (∑' k : ℕ, P {ω | (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω}).toReal := rfl

/-- On a pure-jump path, rounding a time up to the next grid point of mesh `h` keeps the path value
eventually as `h` tends to zero. -/
private theorem eventually_X_ceil_mul_eq {S : Type*} {X : ℝ≥0 → S} {r : ℝ≥0}
    (hpure : IsPureJumpPath X) (h1 : jumpTime X 1 = (↑r : WithTop ℝ≥0)) :
    ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      X (((⌈r / h⌉₊ : ℕ) : ℝ≥0) * h) = X r := by
  have h2gt : (↑r : WithTop ℝ≥0) < jumpTime X 2 :=
    Kallenberg.Internal.JumpProcess.lt_jumpTime_succ hpure (n := 1) (s := r) h1
  have hbound_lo (h : ℝ≥0) (hh : 0 < h) : r ≤ (⌈r / h⌉₊ : ℝ≥0) * h := by
    have hle := Nat.le_ceil (r / h)
    calc
      r = (r / h) * h := (div_mul_cancel₀ r (ne_of_gt hh)).symm
      _ ≤ (⌈r / h⌉₊ : ℝ≥0) * h := mul_le_mul_left hle h
  have hbound_hi (h : ℝ≥0) (hh : 0 < h) : (⌈r / h⌉₊ : ℝ≥0) * h < r + h := by
    have hceil := Nat.ceil_lt_add_one (a := r / h) (by positivity : 0 ≤ r / h)
    calc
      (⌈r / h⌉₊ : ℝ≥0) * h < (r / h + 1) * h := mul_lt_mul_of_pos_right hceil hh
      _ = r + h := by rw [add_mul, div_mul_cancel₀ r (ne_of_gt hh), one_mul]
  cases h2 : jumpTime X 2 with
  | top =>
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hrlt : ((((⌈r / h⌉₊ : ℕ) : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < jumpTime X 2 := by
      rw [h2]; exact WithTop.coe_lt_top _
    exact Kallenberg.Internal.JumpProcess.eq_of_jumpTime_eq_coe h1 (hbound_lo h hh) hrlt
  | coe s =>
    have hrs : r < s := by
      rw [h2] at h2gt
      exact WithTop.coe_lt_coe.mp h2gt
    have hδ : 0 < s - r := tsub_pos_of_lt hrs
    have hev : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), h < s - r :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδ)
    filter_upwards [self_mem_nhdsWithin, hev] with h hh hlt
    have hrlt : ((((⌈r / h⌉₊ : ℕ) : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < jumpTime X 2 := by
      have hlt' : r + h < s := by
        rw [add_comm r h, ← add_tsub_cancel_of_le hrs.le, add_comm r (s - r)]
        exact add_lt_add_left hlt r
      rw [h2]
      exact WithTop.coe_lt_coe.2 (hbound_hi h hh |>.trans hlt')
    exact Kallenberg.Internal.JumpProcess.eq_of_jumpTime_eq_coe h1 (hbound_lo h hh) hrlt

/-- Measurability of the integrand of the rounded stopped-grid identity. -/
private theorem measurable_stopped_integrand {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    {τ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) {f : S → ℝ} (hf : Measurable f) (h : ℝ≥0) :
    Measurable fun ω => if τ ω = ⊤ then 0 else
      f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω) := by
  have hρ' : Measurable fun ω => ⌈(τ ω).untopD 0 / h⌉₊ :=
    ((hτ.untopD 0).div_const h).nat_ceil
  have hXρ' : Measurable fun ω => X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω :=
    measurable_X_eval_nat hX hρ' h
  refine Measurable.ite (hτ (measurableSet_singleton ⊤)) measurable_const ?_
  exact (hf.comp hXρ').sub (hf.comp (hX 0))

/-- As the mesh tends to zero, the expectation of the rounded stopped-grid integrand converges to
the expectation at the jump time. -/
private theorem tendsto_stopped_integrand {S : Type v} [MeasurableSpace S]
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0} {x : S}
    (hX : ∀ t, Measurable (X t)) (hτm : Measurable τ)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C) :
    Tendsto (fun h : ℝ≥0 => ∫ ω, (if τ ω = ⊤ then 0 else
        f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) ∂P)
      (𝓝[>] (0 : ℝ≥0))
      (𝓝 (∫ ω, (if τ ω = ⊤ then 0 else f (X ((τ ω).untopD 0) ω) - f x) ∂P)) := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f (X 0 ω₀))) (hC (X 0 ω₀))
  let F : ℝ≥0 → Ω → ℝ := fun h ω => if τ ω = ⊤ then 0 else
    f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)
  let Zlim : Ω → ℝ := fun ω => if τ ω = ⊤ then 0 else f (X ((τ ω).untopD 0) ω) - f x
  have hF_meas (h : ℝ≥0) : Measurable (F h) :=
    measurable_stopped_integrand hX hτm hf h
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun h : ℝ≥0 => F h ω) (𝓝[>] (0 : ℝ≥0)) (𝓝 (Zlim ω)) := by
    filter_upwards [hj] with ω hω
    have hX0 : X 0 ω = x := hω.1
    by_cases htop : τ ω = ⊤
    · have hFconst : ∀ h, F h ω = 0 := by
        intro h; dsimp only [F]; rw [ite_eq_left htop]
      have hZconst : Zlim ω = 0 := by
        dsimp only [Zlim]; rw [ite_eq_left htop]
      rw [hZconst]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun h => (hFconst h).symm)
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      have hτeq1 : jumpTime (fun t ↦ X t ω) 1 = (↑r : WithTop ℝ≥0) := by
        rw [← hω.2.2, ← hr]
      have hev := eventually_X_ceil_mul_eq hω.2.1 hτeq1
      have hevZ : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), F h ω = Zlim ω := by
        filter_upwards [hev] with h hh
        dsimp only [F, Zlim]
        rw [ite_eq_right htop, ite_eq_right htop, ← hr, WithTop.untopD_coe, hh, hX0]
      exact tendsto_const_nhds.congr' (hevZ.mono fun h hh => hh.symm)
  have hbound : ∃ C' : ℝ, ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      ∀ᵐ ω ∂P, ‖F h ω‖ ≤ C' := by
    refine ⟨2 * C, Eventually.of_forall fun h => ?_⟩
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    dsimp only [F]
    by_cases htop : τ ω = ⊤
    · rw [ite_eq_left htop, abs_zero]
      linarith
    · rw [ite_eq_right htop]
      calc
        |f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)|
            ≤ |f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω)| + |f (X 0 ω)| :=
              abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
  have hten := tendsto_integral_filter_of_norm_le_const (μ := P) (l := 𝓝[>] (0 : ℝ≥0))
    (F := F) (f := Zlim)
    (Eventually.of_forall fun h => (hF_meas h).aestronglyMeasurable) hbound hlim
  exact hten

/-- When the sum of the tail probabilities diverges, its partial sums diverge in `ℝ`. -/
private theorem tendsto_partial_sum_atTop_of_tsum_eq_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hS : (∑' k : ℕ, P (A k)) = ⊤) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, P.real (A k)) atTop atTop := by
  have hpart : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, P (A k)) atTop (𝓝 ⊤) := by
    simpa [hS] using ENNReal.tendsto_nat_tsum (fun k => P (A k))
  have hEq : (fun n : ℕ => ENNReal.ofReal (∑ k ∈ Finset.range n, P.real (A k))) =
      fun n : ℕ => ∑ k ∈ Finset.range n, P (A k) := by
    funext n
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => measureReal_nonneg)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [← hEq] at hpart
  exact ENNReal.tendsto_ofReal_nhds_top.1 hpart

/-- The rate kernel is the image of the law of the first-jump position, weighted by the inverse
expected jump time. -/
private theorem integral_alpha_eq {S : Type v} [MeasurableSpace S]
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0} {α : Kernel S S} {x : S}
    (hXm : ∀ t, Measurable (X t)) (hτm : Measurable τ)
    (hpure : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (hαeq : ∀ B, MeasurableSet B →
      α x B = (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ *
        P {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopD 0) ω ∈ B})
    {g : S → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂α x = (∫⁻ ω, timeToENNReal (τ ω) ∂P).toReal⁻¹ *
      ∫ ω, (if τ ω = ⊤ then 0 else g (X ((τ ω).untopD 0) ω)) ∂P := by
  let Z : Ω → S := fun ω => X ((τ ω).untopD 0) ω
  let A : Set Ω := {ω | τ ω ≠ ⊤}
  have hAmeas : MeasurableSet A := (hτm (measurableSet_singleton ⊤)).compl
  have hZ_ae : AEMeasurable Z P := aemeasurable_X_tau hXm hpure hτm
  have hZ_restrict : AEMeasurable Z (P.restrict A) := hZ_ae.restrict
  let ν : Measure S := (P.restrict A).map Z
  have hαsmul : α x = (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ • ν := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.smul_apply, smul_eq_mul, hαeq B hB]
    congr 1
    rw [show ν B = ((P.restrict A).map Z) B from rfl,
      Measure.map_apply_of_aemeasurable hZ_restrict hB,
      Measure.restrict_apply₀' hAmeas.nullMeasurableSet, Set.inter_comm]
    rfl
  rw [hαsmul, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv]
  congr 1
  have h1 : ∫ y, g y ∂ν = ∫ ω, (if τ ω = ⊤ then 0 else g (Z ω)) ∂P := by
    rw [show ν = (P.restrict A).map Z from rfl,
      MeasureTheory.integral_map hZ_restrict hg.aestronglyMeasurable,
      ← MeasureTheory.integral_indicator hAmeas]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    by_cases hω : τ ω = ⊤
    · have hnot : ω ∉ A := by simpa [A] using hω
      rw [Set.indicator_of_notMem hnot, ite_eq_left hω]
    · have hmem : ω ∈ A := by simpa [A] using hω
      rw [Set.indicator_of_mem hmem, ite_eq_right hω]
  rw [h1]

/-- If the expected first jump time is infinite, then at every positive time the transition
operator fixes every bounded measurable function at each starting state. -/
private theorem transition_eq_self_of_lintegral_eq_top {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S}
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0} {x : S}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    (hτ : IsStoppingTime 𝓕 τ)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C)
    {h : ℝ≥0} (hh : 0 < h)
    (he : ∫⁻ ω, timeToENNReal (τ ω) ∂P = ⊤) :
    ∫ z, f z ∂μ h x = f x := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f (X 0 ω₀))) (hC (X 0 ω₀))
  have hτm : Measurable τ := hτ.measurable'
  have hXm (u : ℝ≥0) : Measurable (X u) := (hX.adapted u).mono (𝓕.le u) le_rfl
  let t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
  let A : ℕ → Set Ω := fun k => {ω | (t k : WithTop ℝ≥0) < τ ω}
  let S : ℝ≥0∞ := ∑' k : ℕ, P (A k)
  have hAmeas (k : ℕ) : MeasurableSet (A k) :=
    (𝓕.le (t k)) _ (measurableSet_lt_tau hτ (t k))
  have hS_eq_top : S = ⊤ := by
    have hle : (∫⁻ ω, timeToENNReal (τ ω) ∂P) ≤ (h : ℝ≥0∞) * S :=
      (stopped_sum_bounds (P := P) hτ hh hτm).1.1
    rw [he] at hle
    by_contra hne
    have hSlt : S < ∞ := lt_top_iff_ne_top.2 hne
    have hlt : (h : ℝ≥0∞) * S < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top hSlt
    exact not_lt_of_ge hle hlt
  by_contra hne
  let d : ℝ := (∫ z, f z ∂μ h x) - f x
  have hdne : d ≠ 0 := sub_ne_zero.2 hne
  let Y : ℕ → Ω → ℝ := fun n ω =>
    ∑ k ∈ Finset.range n, if (t k : WithTop ℝ≥0) < τ ω then
      (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0
  have hterm_meas (k : ℕ) : Measurable fun ω =>
      if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0 := by
    refine Measurable.ite (hAmeas k) ?_ measurable_const
    exact (hf.comp (hXm _)).sub (hf.comp (hXm _))
  have hterm_bound (k : ℕ) : ∀ᵐ ω ∂P,
      ‖(if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0)‖ ≤ 2 * C := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    by_cases hk : (t k : WithTop ℝ≥0) < τ ω
    · rw [ite_eq_left hk]
      calc
        |f (X (t (k + 1)) ω) - f (X (t k) ω)|
            ≤ |f (X (t (k + 1)) ω)| + |f (X (t k) ω)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
    · rw [ite_eq_right hk, abs_zero]
      linarith
  have hterm_int (k : ℕ) : Integrable (fun ω =>
      if (t k : WithTop ℝ≥0) < τ ω then
        (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) P :=
    Integrable.of_bound (hterm_meas k).aestronglyMeasurable (2 * C) (hterm_bound k)
  have hYmeas (n : ℕ) : Measurable (Y n) := by
    dsimp only [Y]
    exact Finset.measurable_sum _ fun k _ => hterm_meas k
  have hYn (n : ℕ) : ∫ ω, Y n ω ∂P = (∑ k ∈ Finset.range n, P.real (A k)) * d := by
    dsimp only [Y]
    rw [integral_finsetSum (Finset.range n) (fun k _ => hterm_int k)]
    calc
      ∑ k ∈ Finset.range n, ∫ ω, (if (t k : WithTop ℝ≥0) < τ ω then
            (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) ∂P
          = ∑ k ∈ Finset.range n, P.real (A k) * d := by
            refine Finset.sum_congr rfl fun k _ => ?_
            exact grid_term_expectation hX hj hτ hf ⟨C, hC⟩ k
      _ = (∑ k ∈ Finset.range n, P.real (A k)) * d := by
            rw [Finset.sum_mul]
  have hY_bound (n : ℕ) : ∀ᵐ ω ∂P, |Y n ω| ≤ 2 * C := by
    filter_upwards [hj] with ω hω
    by_cases htop : τ ω = ⊤
    · have hzero : Y n ω = 0 := by
        dsimp only [Y]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : (t k : WithTop ℝ≥0) < τ ω := by rw [htop]; exact WithTop.coe_lt_top _
        rw [ite_eq_left hlt]
        have h1 := eq_x_of_lt_tau_of_good hω hlt
        have h2 : (t (k + 1) : WithTop ℝ≥0) < τ ω := by rw [htop]; exact WithTop.coe_lt_top _
        have h3 := eq_x_of_lt_tau_of_good hω h2
        rw [h1, h3, sub_self]
      rw [hzero, abs_zero]
      linarith
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      let hM : ℕ := ⌈r / h⌉₊
      have hltM (k : ℕ) : (t k : WithTop ℝ≥0) < τ ω ↔ k < hM := by
        rw [← hr]
        dsimp only [t, hM]
        exact grid_lt_tau_iff hh r k
      let m := min n hM
      have hY_eq : Y n ω = f (X (t m) ω) - f (X (t 0) ω) := by
        dsimp only [Y]
        have h1 : ∑ k ∈ Finset.range n, (if (t k : WithTop ℝ≥0) < τ ω then
              (f (X (t (k + 1)) ω) - f (X (t k) ω)) else 0) =
            ∑ k ∈ Finset.range m, (f (X (t (k + 1)) ω) - f (X (t k) ω)) := by
          rw [← Finset.sum_subset (Finset.range_mono (min_le_left n hM))]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [ite_eq_left ((hltM k).2 (lt_of_lt_of_le (Finset.mem_range.1 hk) (min_le_right n hM)))]
          · intro k hkn hknot
            have hkM : ¬ k < hM := fun hlt =>
              hknot (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hkn) hlt))
            rw [ite_eq_right (fun h' => hkM ((hltM k).1 h'))]
        rw [h1, Finset.sum_range_sub (fun k : ℕ => f (X (t k) ω)) m]
      rw [hY_eq]
      calc
        |f (X (t m) ω) - f (X (t 0) ω)|
            ≤ |f (X (t m) ω)| + |f (X (t 0) ω)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _) (hC _)
        _ = 2 * C := by ring
  have hY_int (n : ℕ) : Integrable (Y n) P :=
    Integrable.of_bound (hYmeas n).aestronglyMeasurable (2 * C) (hY_bound n)
  have hInt_le (n : ℕ) : |∫ ω, Y n ω ∂P| ≤ 2 * C := by
    calc
      |∫ ω, Y n ω ∂P| = ‖∫ ω, Y n ω ∂P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖Y n ω‖ ∂P := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (2 * C) ∂P := by
        refine MeasureTheory.integral_mono_ae (hY_int n).norm (integrable_const (2 * C)) ?_
        filter_upwards [hY_bound n] with ω hω
        simpa [Real.norm_eq_abs] using hω
      _ = 2 * C := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hS_tendsto : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, P.real (A k)) atTop atTop :=
    tendsto_partial_sum_atTop_of_tsum_eq_top hS_eq_top
  have hprod_tendsto : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n, P.real (A k)) * |d|) atTop atTop :=
    hS_tendsto.atTop_mul_const (abs_pos.2 hdne)
  have hbig : ∀ᶠ n : ℕ in atTop,
      2 * C < (∑ k ∈ Finset.range n, P.real (A k)) * |d| :=
    hprod_tendsto.eventually (eventually_gt_atTop (2 * C))
  obtain ⟨n, hn⟩ := hbig.exists
  have heq : |∫ ω, Y n ω ∂P| = (∑ k ∈ Finset.range n, P.real (A k)) * |d| := by
    rw [hYn n, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ => measureReal_nonneg)]
  rw [← heq] at hn
  exact not_lt_of_ge (hInt_le n) hn

/-- The derivative at zero of the semigroup, from an optional rate kernel realization. -/
private theorem hasDerivWithinAt_transition_zero_of_witness {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → S} {τ : Ω → WithTop ℝ≥0}
    {α : Kernel S S} {x : S}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, X 0 ω = x ∧ IsPureJumpPath (fun t ↦ X t ω) ∧
      τ ω = jumpTime (fun t ↦ X t ω) 1)
    (hτ : IsStoppingTime 𝓕 τ)
    (hαeq : ∀ B, MeasurableSet B →
      α x B = (∫⁻ ω, timeToENNReal (τ ω) ∂P)⁻¹ *
        P {ω | τ ω ≠ ⊤ ∧ X ((τ ω).untopD 0) ω ∈ B})
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C) :
    HasDerivWithinAt (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x)
      (∫ y, (f y - f x) ∂α x) (Set.Ici 0) 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hτm : Measurable τ := hτ.measurable'
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  let e : ℝ≥0∞ := ∫⁻ ω, timeToENNReal (τ ω) ∂P
  have hepos : e ≠ 0 := lintegral_timeToENNReal_tau_ne_zero hτm hj
  let I : ℝ := ∫ ω, (if τ ω = ⊤ then 0 else f (X ((τ ω).untopD 0) ω) - f x) ∂P
  let L : ℝ := ∫ y, (f y - f x) ∂α x
  have hL : L = e.toReal⁻¹ * I := by
    have hg : Measurable (fun y : S => f y - f x) := hf.sub measurable_const
    have h := integral_alpha_eq hXm hτm (hj.mono fun ω hω => hω.2.1) hαeq hg
    simpa [L, e, I] using h
  let Φ : ℝ≥0 → ℝ := fun h => ∫ z, f z ∂μ h x - f x
  have hmain : Tendsto (fun h : ℝ≥0 => Φ h / (h : ℝ)) (𝓝[>] (0 : ℝ≥0))
      (𝓝 (e.toReal⁻¹ * I)) := by
    by_cases hetop : e = ⊤
    · have hΦ0 : ∀ h : ℝ≥0, 0 < h → Φ h = 0 := by
        intro h hh
        dsimp only [Φ]
        rw [transition_eq_self_of_lintegral_eq_top hX hj hτ hf ⟨C, hC⟩ hh hetop, sub_self]
      have htend0 : Tendsto (fun h : ℝ≥0 => Φ h / (h : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp [hΦ0 h hh]
      rw [hetop, ENNReal.toReal_top, inv_zero, zero_mul]
      exact htend0
    · have helt : e < ∞ := lt_top_iff_ne_top.2 hetop
      have hepos_real : 0 < e.toReal := ENNReal.toReal_pos hepos hetop
      let S : ℝ≥0 → ℝ≥0∞ := fun h =>
        ∑' k : ℕ, P {ω | (((k : ℝ≥0) * h : ℝ≥0) : WithTop ℝ≥0) < τ ω}
      have hSfin (h : ℝ≥0) (hh : 0 < h) : S h < ∞ := by
        have hle : (h : ℝ≥0∞) * S h ≤ e + (h : ℝ≥0∞) :=
          (stopped_sum_bounds (P := P) hτ hh hτm).1.2
        have hlt : (h : ℝ≥0∞) * S h < ∞ :=
          lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨helt, ENNReal.coe_lt_top⟩)
        by_contra hSne
        have hStop : S h = ⊤ := top_unique (not_lt.1 hSne)
        have hmul : (h : ℝ≥0∞) * S h = ⊤ := by
          rw [hStop]
          exact ENNReal.mul_top (by exact_mod_cast hh.ne')
        rw [hmul] at hlt
        exact lt_irrefl ⊤ hlt
      have hSpos (h : ℝ≥0) (hh : 0 < h) : 0 < (S h).toReal := by
        have hlo : e ≤ (h : ℝ≥0∞) * S h := (stopped_sum_bounds (P := P) hτ hh hτm).1.1
        have hSpos_enn : 0 < S h := by
          by_contra hS0
          have hS0' : S h = 0 := le_antisymm (not_lt.1 hS0) (zero_le : (0 : ℝ≥0∞) ≤ S h)
          rw [hS0', mul_zero] at hlo
          exact hepos (le_antisymm hlo (zero_le : (0 : ℝ≥0∞) ≤ e))
        exact ENNReal.toReal_pos hSpos_enn.ne' (ne_of_lt (hSfin h hh))
      have hSlim : Tendsto (fun h : ℝ≥0 => (h : ℝ) * (S h).toReal)
          (𝓝[>] (0 : ℝ≥0)) (𝓝 e.toReal) := by
        let G : ℝ≥0 → ℝ := fun h => if h = 0 then e.toReal else (h : ℝ) * (S h).toReal
        have hG_eq : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), G h = (h : ℝ) * (S h).toReal := by
          filter_upwards [self_mem_nhdsWithin] with h hh
          have hh0 : h ≠ 0 := ne_of_gt (show (0 : ℝ≥0) < h from hh)
          simp [G, hh0]
        have hsub_val : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] (0 : ℝ≥0)) (𝓝 (0 : ℝ)) :=
          (continuous_subtype_val.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
        have hupper_lim : Tendsto (fun h : ℝ≥0 => e.toReal + (h : ℝ))
            (𝓝[>] (0 : ℝ≥0)) (𝓝 e.toReal) := by
          have h := (tendsto_const_nhds (x := e.toReal)).add hsub_val
          simpa using h
        have hG_lim : Tendsto G (𝓝[>] (0 : ℝ≥0)) (𝓝 e.toReal) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim ?_ ?_
          · intro h
            by_cases hh : h = 0
            · simp [G, hh]
            · have hhpos : 0 < h := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ h) (Ne.symm hh)
              have hle := (stopped_sum_bounds (P := P) hτ hhpos hτm).1.1
              have hmul_ne : ((h : ℝ≥0∞) * S h) ≠ ∞ :=
                ne_of_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (hSfin h hhpos))
              have hle' := ENNReal.toReal_mono hmul_ne hle
              simpa [G, hh, S, ENNReal.toReal_mul, ENNReal.coe_toReal] using hle'
          · intro h
            by_cases hh : h = 0
            · simp [G, hh]
            · have hhpos : 0 < h := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ h) (Ne.symm hh)
              have hle := (stopped_sum_bounds (P := P) hτ hhpos hτm).1.2
              have hRne : (e + (h : ℝ≥0∞)) ≠ ∞ :=
                ne_of_lt (ENNReal.add_lt_top.2 ⟨helt, ENNReal.coe_lt_top⟩)
              have hle' := ENNReal.toReal_mono hRne hle
              simpa [G, hh, S, ENNReal.toReal_mul, ENNReal.coe_toReal,
                ENNReal.toReal_add (ne_of_lt helt) (ne_of_lt ENNReal.coe_lt_top)] using hle'
        exact hG_lim.congr' hG_eq
      have hnum_lim : Tendsto (fun h : ℝ≥0 => ∫ ω,
            (if τ ω = ⊤ then 0 else
              f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) ∂P)
            (𝓝[>] (0 : ℝ≥0)) (𝓝 I) :=
        tendsto_stopped_integrand hXm hτm hj hf ⟨C, hC⟩
      have hId (h : ℝ≥0) (hh : 0 < h) :
          ∫ ω, (if τ ω = ⊤ then 0 else
            f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) ∂P =
            Φ h * (S h).toReal := by
        have hgrid := stopped_grid_expectation hX hj hτ hf ⟨C, hC⟩ hh (hSfin h hh)
        dsimp only [Φ]
        exact hgrid
      have hquot_eq : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
          Φ h / (h : ℝ) = (∫ ω, (if τ ω = ⊤ then 0 else
            f (X (((⌈(τ ω).untopD 0 / h⌉₊ : ℕ) : ℝ≥0) * h) ω) - f (X 0 ω)) ∂P) /
            ((h : ℝ) * (S h).toReal) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hSne : (S h).toReal ≠ 0 := ne_of_gt (hSpos h hh)
        have hhne : (h : ℝ) ≠ 0 := by
          have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
          exact ne_of_gt hhpos
        have hden : (h : ℝ) * (S h).toReal ≠ 0 := mul_ne_zero hhne hSne
        rw [div_eq_div_iff hhne hden, hId h hh]
        ring
      have hquot_lim := hnum_lim.div hSlim (ne_of_gt hepos_real)
      have hquot_lim' := hquot_lim.congr' (hquot_eq.mono fun h hh => hh.symm)
      rw [div_eq_inv_mul] at hquot_lim'
      exact hquot_lim'
  have hF0 : (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x) 0 = f x := by
    dsimp only
    rw [Real.toNNReal_zero]
    exact transition_zero_apply hμ hf x
  have hF0' : (∫ z, f z ∂μ (Real.toNNReal 0) x) = f x := hF0
  have hreal : Tendsto (fun s : ℝ => (∫ z, f z ∂μ s.toNNReal x - f x) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (e.toReal⁻¹ * I)) := by
    have hmap : Tendsto (fun s : ℝ => s.toNNReal) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h := continuous_real_toNNReal.tendsto (0 : ℝ)
        simpa using h.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Real.toNNReal_pos.2 hs
    have hcomp := hmain.comp hmap
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    dsimp only [Function.comp_apply, Φ]
    rw [Real.coe_toNNReal s (le_of_lt hs)]
  have hslope : Tendsto (slope (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x) 0)
      (𝓝[Set.Ici (0 : ℝ) \ {0}] (0 : ℝ)) (𝓝 L) := by
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨hle, hne⟩
        exact lt_of_le_of_ne hle (Ne.symm hne)
      · intro hlt
        exact ⟨hlt.le, ne_of_gt hlt⟩
    rw [hset, hL]
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, hF0', sub_zero]
  exact (hasDerivWithinAt_iff_tendsto_slope).2 hslope

/-- A bound on the transition operator applied to a bounded measurable function. -/
private theorem abs_transition_le {S : Type v} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    (hμ : Kernel.IsTransitionSemigroup μ) {f : S → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (t : ℝ≥0) (y : S) : |∫ z, f z ∂μ t y| ≤ C := by
  have hprob : IsProbabilityMeasure (μ t y) := (hμ.isMarkovKernel t).isProbabilityMeasure y
  have h := norm_integral_le_of_norm_le_const (μ := μ t y) (f := f) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  simpa [Real.norm_eq_abs, measureReal_def, probReal_univ] using h

/-- Continuity of the derivative integrand. -/
private theorem continuous_generator_integral {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C) (x : S) :
    Continuous fun t : ℝ≥0 =>
      ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := le_trans (abs_nonneg (f x)) (hC x)
  have hfin : IsFiniteMeasure (α x) := ⟨hasOptionalRateKernel_lt_top hα x⟩
  refine continuous_of_dominated (μ := α x)
    (F := fun (t : ℝ≥0) (y : S) => (∫ z, f z ∂μ t y) - (∫ z, f z ∂μ t x))
    (bound := fun _ => 2 * C) ?_ ?_ ?_ ?_
  · intro t
    exact ((measurable_transition t hf).sub measurable_const).aestronglyMeasurable
  · intro t
    filter_upwards with y
    rw [Real.norm_eq_abs]
    calc
      |(∫ z, f z ∂μ t y) - (∫ z, f z ∂μ t x)|
          ≤ |∫ z, f z ∂μ t y| + |∫ z, f z ∂μ t x| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_transition_le hα.1 hC t y)
        (abs_transition_le hα.1 hC t x)
      _ = 2 * C := by ring
  · exact integrable_const (2 * C)
  · filter_upwards with y
    exact (continuous_transition_of_hasOptionalRateKernel hα hf ⟨C, hC⟩ y).sub
      (continuous_transition_of_hasOptionalRateKernel hα hf ⟨C, hC⟩ x)

/-- For a nonnegative real added to a nonnegative real, `toNNReal` commutes with addition. -/
private theorem toNNReal_add_nonneg {t : ℝ≥0} {u : ℝ} (hu : 0 ≤ u) :
    ((t : ℝ) + u).toNNReal = t + u.toNNReal := by
  have htu : 0 ≤ (t : ℝ) + u := add_nonneg t.coe_nonneg hu
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal _ htu, Real.coe_toNNReal _ hu]

/-- The right derivative at every nonnegative time, from the derivative at zero applied to the
transition operator. -/
private theorem hasDerivWithinAt_right_transition {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C) (x : S) :
    ∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal x)
      (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici (t : ℝ)) (t : ℝ) := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨Ω, m, P, 𝓕, X, τ, hP, hX, hj, hτ, hαeq⟩ := hα.2 x
  have hPprob : IsProbabilityMeasure P := hP
  intro t
  let φ : S → ℝ := fun y => ∫ z, f z ∂μ t y
  have hφ_meas : Measurable φ := measurable_transition t hf
  have hφ_bdd : ∃ C', ∀ y, |φ y| ≤ C' := ⟨C, abs_transition_le hα.1 hC t⟩
  have hH : HasDerivWithinAt (fun u : ℝ => ∫ y, φ y ∂μ u.toNNReal x)
      (∫ y, (φ y - φ x) ∂α x) (Set.Ici 0) 0 :=
    hasDerivWithinAt_transition_zero_of_witness hα.1 hX hj hτ hαeq hφ_meas hφ_bdd
  let H : ℝ → ℝ := fun u => ∫ y, φ y ∂μ u.toNNReal x
  let G : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
  let L : ℝ := ∫ y, (φ y - φ x) ∂α x
  have hH_eq (u : ℝ) (hu : 0 ≤ u) : H u = G ((t : ℝ) + u) := by
    dsimp only [H, G, φ]
    rw [toNNReal_add_nonneg hu, add_comm (t : ℝ≥0) u.toNNReal]
    exact (transition_add hα.1 hf ⟨C, hC⟩ u.toNNReal t x).symm
  have hH0 : H 0 = G (t : ℝ) := by
    have := hH_eq 0 le_rfl
    simpa using this
  have hSlopeH : Tendsto (slope H 0) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope).1 hH
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
      ext s
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨hle, hne⟩
        exact lt_of_le_of_ne hle (Ne.symm hne)
      · intro hlt
        exact ⟨hlt.le, ne_of_gt hlt⟩
    rwa [hset] at h
  have hsub_map : Tendsto (fun s : ℝ => s - (t : ℝ)) (𝓝[>] (t : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := (continuous_sub_right (t : ℝ)).tendsto (t : ℝ)
      simpa using h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact sub_pos.2 hs
  have hcomp := hSlopeH.comp hsub_map
  have hSlopeG : Tendsto (slope G (t : ℝ)) (𝓝[>] (t : ℝ)) (𝓝 L) := by
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hst : s ≠ (t : ℝ) := ne_of_gt hs
    have hsub_pos : 0 < s - (t : ℝ) := sub_pos.2 hs
    have hGs : G s = H (s - (t : ℝ)) := by
      rw [hH_eq (s - (t : ℝ)) hsub_pos.le]
      ring_nf
    have hGt : G (t : ℝ) = H 0 := hH0.symm
    dsimp only [Function.comp_apply]
    rw [slope_def_field H 0 (s - (t : ℝ)), slope_def_field G (t : ℝ) s]
    rw [hGs, hGt, sub_zero]
  have hset : Set.Ici (t : ℝ) \ {(t : ℝ)} = Set.Ioi (t : ℝ) := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle (Ne.symm hne)
    · intro hlt
      exact ⟨hlt.le, ne_of_gt hlt⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  exact hSlopeG

/-- The integrated backward equation, obtained from the right derivative and the one-sided mean
value theorem. -/
private theorem transition_eq_integral_generator {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ y, |f y| ≤ C) (x : S) :
    ∀ t : ℝ≥0, (∫ z, f z ∂μ t x) = f x +
      ∫ u in (0 : ℝ)..(t : ℝ),
        (∫ y, ((∫ z, f z ∂μ u.toNNReal y) - ∫ z, f z ∂μ u.toNNReal x) ∂α x) := by
  let G : ℝ → ℝ := fun s => ∫ z, f z ∂μ s.toNNReal x
  let A : ℝ≥0 → ℝ := fun s =>
    ∫ y, ((∫ z, f z ∂μ s y) - ∫ z, f z ∂μ s x) ∂α x
  let Aext : ℝ → ℝ := fun s => A s.toNNReal
  have hGcont : Continuous G :=
    (continuous_transition_of_hasOptionalRateKernel hα hf hbdd x).comp continuous_real_toNNReal
  have hAcont : Continuous A := continuous_generator_integral hα hf hbdd x
  have hAext_cont : Continuous Aext := hAcont.comp continuous_real_toNNReal
  let Φ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, Aext u
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ (Aext s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hAext_cont.intervalIntegrable 0 s)
      (hAext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hAext_cont.continuousAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.2 fun s => (hΦ_deriv s).continuousAt
  have hG0 : G 0 = f x := by
    dsimp only [G]
    rw [Real.toNNReal_zero]
    exact transition_zero_apply hα.1 hf x
  let H : ℝ → ℝ := fun s => G s - f x - Φ s
  have hH0 : H 0 = 0 := by
    dsimp only [H, Φ]
    rw [hG0, intervalIntegral.integral_same]
    ring
  have hHcont : Continuous H := (hGcont.sub continuous_const).sub hΦ_cont
  have hH_right (t : ℝ≥0) : HasDerivWithinAt H 0 (Set.Ici (t : ℝ)) (t : ℝ) := by
    have hG_right := hasDerivWithinAt_right_transition hα hf hbdd x t
    have hΦ_right : HasDerivWithinAt Φ (A t) (Set.Ici (t : ℝ)) (t : ℝ) := by
      have hder : HasDerivWithinAt Φ (Aext (t : ℝ)) (Set.Ici (t : ℝ)) (t : ℝ) :=
        (hΦ_deriv (t : ℝ)).hasDerivWithinAt
      simpa [Aext, Real.toNNReal_coe] using hder
    have hG_sub : HasDerivWithinAt (fun s : ℝ => G s - f x)
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici (t : ℝ)) (t : ℝ) :=
      hG_right.sub_const (f x)
    have hsub : HasDerivWithinAt (fun s : ℝ => G s - f x - Φ s)
        ((∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) - A t)
        (Set.Ici (t : ℝ)) (t : ℝ) :=
      hG_sub.sub hΦ_right
    have hderiv : (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) - A t = 0 := by
      dsimp only [A]
      ring
    have hres := hsub.congr_deriv hderiv
    simpa [H] using hres
  have hMVT (b : ℝ) (hb : 0 ≤ b) : H b = 0 := by
    have hcontOn : ContinuousOn H (Set.Icc 0 b) := hHcont.continuousOn
    have hderiv : ∀ s ∈ Set.Ico 0 b, HasDerivWithinAt H 0 (Set.Ici s) s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      let tt : ℝ≥0 := s.toNNReal
      have hts : (tt : ℝ) = s := Real.coe_toNNReal s hs0
      have h := hH_right tt
      rwa [hts] at h
    have hbound : ∀ s ∈ Set.Ico 0 b, ‖(0 : ℝ)‖ ≤ 0 := by
      intro s _
      simp
    have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcontOn hderiv hbound b
      ⟨hb, le_rfl⟩
    have h' : ‖H b - H 0‖ ≤ 0 := by simpa using h
    have hzero : H b - H 0 = 0 := norm_le_zero_iff.1 h'
    simpa [hH0] using hzero
  intro t
  have ht := hMVT (t : ℝ) (by exact_mod_cast t.2)
  dsimp only [H, G, Φ, Aext, A] at ht
  rw [Real.toNNReal_coe] at ht
  linarith

/-- [kallenberg2021], Theorem 13.9. For a bounded measurable real function, the transition semigroup
satisfies the Kolmogorov backward equation at every nonnegative time, with a right derivative at
zero, and its derivative is continuous. The state space is only measurable. -/
theorem hasDerivWithinAt_semigroup_of_hasOptionalRateKernel {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (hbdd : ∃ C, ∀ x, |f x| ≤ C) (x : S) :
    (∀ t : ℝ≥0, HasDerivWithinAt (fun s : ℝ ↦ ∫ z, f z ∂μ s.toNNReal x)
        (∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x) (Set.Ici 0) t) ∧
      Continuous fun t : ℝ≥0 ↦ ∫ y, ((∫ z, f z ∂μ t y) - ∫ z, f z ∂μ t x) ∂α x := by
  refine ⟨?_, continuous_generator_integral hα hf hbdd x⟩
  intro t
  let A : ℝ≥0 → ℝ := fun s =>
    ∫ y, ((∫ z, f z ∂μ s y) - ∫ z, f z ∂μ s x) ∂α x
  let Aext : ℝ → ℝ := fun s => A s.toNNReal
  let Φ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, Aext u
  have hAcont : Continuous A := continuous_generator_integral hα hf hbdd x
  have hAext_cont : Continuous Aext := hAcont.comp continuous_real_toNNReal
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ (Aext s) s :=
    intervalIntegral.integral_hasDerivAt_right
      (hAext_cont.intervalIntegrable 0 s)
      (hAext_cont.stronglyMeasurableAtFilter volume (𝓝 s))
      hAext_cont.continuousAt
  have hΨ_deriv : HasDerivAt (fun s : ℝ => f x + Φ s) (A t) (t : ℝ) := by
    have h : HasDerivAt (fun s : ℝ => f x + Φ s) (Aext (t : ℝ)) (t : ℝ) :=
      (hΦ_deriv (t : ℝ)).const_add (f x)
    simpa [Aext, Real.toNNReal_coe] using h
  have hΨ_within : HasDerivWithinAt (fun s : ℝ => f x + Φ s) (A t) (Set.Ici 0) (t : ℝ) :=
    hΨ_deriv.hasDerivWithinAt
  have hcongr : ∀ s ∈ Set.Ici (0 : ℝ), (∫ z, f z ∂μ s.toNNReal x) = f x + Φ s := by
    intro s hs
    have h := transition_eq_integral_generator hα hf hbdd x s.toNNReal
    have hs' : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs
    simpa [Φ, Aext, A, hs'] using h
  exact hΨ_within.congr hcongr (hcongr (t : ℝ) (by exact_mod_cast t.2))

end Kallenberg.Internal.PureJump
