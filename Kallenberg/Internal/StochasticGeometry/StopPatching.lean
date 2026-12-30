/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
-- opened for the private lemma `isStronglyProgressive_indicator_stoppingTime`
import all Kallenberg.Internal.StochasticCalculus.IntegralStopping
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticGeometry.PrimitiveTests

/-! # Auxiliary results: Comparing stopped primitives

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`:
comparing integrals on stopped primitives and patching a progressive process off before the lifetime
and a stopping time. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace StopPatching

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {ζ : Ω → WithTop ℝ≥0} {σ τ : ℕ → Ω → WithTop ℝ≥0}

/-- Two functions with the same integrals on all intervals `(0, t]` up to a horizon `u` agree almost
everywhere on `(0, u]`. -/
private lemma ae_eq_on_Ioc_of_primitive {f g : ℝ≥0 → ℝ} {u : ℝ≥0}
    (hf : ∀ t : ℝ≥0, t ≤ u → IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal)
    (hg : ∀ t : ℝ≥0, t ≤ u → IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal)
    (he : ∀ t : ℝ≥0, t ≤ u →
      (∫ r in Set.Ioc 0 t, f r ∂lebesgueNNReal) = ∫ r in Set.Ioc 0 t, g r ∂lebesgueNNReal) :
    ∀ᵐ s ∂lebesgueNNReal, s ∈ Set.Ioc 0 u → f s = g s := by
  let F : ℝ≥0 → ℝ := (Set.Ioc 0 u).indicator f
  let G : ℝ≥0 → ℝ := (Set.Ioc 0 u).indicator g
  have hF : ∀ t : ℝ≥0, IntegrableOn F (Set.Ioc 0 t) lebesgueNNReal := by
    intro t
    rw [show F = (Set.Ioc 0 u).indicator f from rfl,
      integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, Set.Ioc_inter_Ioc]
    simpa [min_comm] using hf (min u t) (min_le_left u t)
  have hG : ∀ t : ℝ≥0, IntegrableOn G (Set.Ioc 0 t) lebesgueNNReal := by
    intro t
    rw [show G = (Set.Ioc 0 u).indicator g from rfl,
      integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, Set.Ioc_inter_Ioc]
    simpa [min_comm] using hg (min u t) (min_le_left u t)
  have heq : ∀ t : ℝ≥0,
      (∫ r in Set.Ioc 0 t, F r ∂lebesgueNNReal) = ∫ r in Set.Ioc 0 t, G r ∂lebesgueNNReal := by
    intro t
    rw [show F = (Set.Ioc 0 u).indicator f from rfl,
      show G = (Set.Ioc 0 u).indicator g from rfl,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioc]
    have hset : Set.Ioc 0 t ∩ Set.Ioc 0 u = Set.Ioc 0 (min t u) := by
      rw [Set.Ioc_inter_Ioc]
      simp
    rw [hset]
    exact he (min t u) (min_le_right t u)
  have hFG : F =ᵐ[lebesgueNNReal] G :=
    Kallenberg.Internal.StochasticGeometry.PrimitiveTests.unique hF hG heq
  filter_upwards [hFG] with s hs hmem
  simpa [F, G, Set.indicator_of_mem hmem] using hs

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If, on each pair of stopped horizons and before the lifetime, two densities have equal integrals
on every interval `(0, u]`, then they agree almost everywhere before the lifetime. -/
theorem compare (hs : IsAnnouncedBy 𝓕 P ζ σ) (ht : IsAnnouncedBy 𝓕 P ζ τ)
    (a b : ℝ≥0 → Ω → ℝ)
    (h : ∀ i j, ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < ζ ω →
      (u : WithTop ℝ≥0) ≤ σ i ω → (u : WithTop ℝ≥0) ≤ τ j ω →
      IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 u) lebesgueNNReal ∧
      IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 u) lebesgueNNReal ∧
      (∫ s in Set.Ioc 0 u, a s ω ∂lebesgueNNReal) = ∫ s in Set.Ioc 0 u, b s ω ∂lebesgueNNReal) :
    ∀ᵐ ω ∂P, ∀ᵐ (s : ℝ≥0) ∂lebesgueNNReal, (s : WithTop ℝ≥0) < ζ ω → a s ω = b s ω := by
  have hprop : ∀ᵐ ω ∂P, ∀ i j, ∀ u : ℝ≥0, (u : WithTop ℝ≥0) < ζ ω →
      (u : WithTop ℝ≥0) ≤ σ i ω → (u : WithTop ℝ≥0) ≤ τ j ω →
      IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 u) lebesgueNNReal ∧
      IntegrableOn (fun s ↦ b s ω) (Set.Ioc 0 u) lebesgueNNReal ∧
      (∫ s in Set.Ioc 0 u, a s ω ∂lebesgueNNReal) = ∫ s in Set.Ioc 0 u, b s ω ∂lebesgueNNReal := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    exact h i
  filter_upwards [hs.tendsto, ht.tendsto, hprop] with ω hσt hτt hω
  have hlocal : ∀ i j (u : ℝ≥0), (u : WithTop ℝ≥0) < ζ ω →
      (u : WithTop ℝ≥0) ≤ σ i ω → (u : WithTop ℝ≥0) ≤ τ j ω →
      ∀ᵐ (s : ℝ≥0) ∂lebesgueNNReal, s ∈ Set.Ioc 0 u → a s ω = b s ω := by
    intro i j u hu hσu hτu
    refine ae_eq_on_Ioc_of_primitive ?_ ?_ ?_
    · intro t ht
      exact (hω i j t (lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hu)
        (le_trans (WithTop.coe_le_coe.2 ht) hσu)
        (le_trans (WithTop.coe_le_coe.2 ht) hτu)).1
    · intro t ht
      exact (hω i j t (lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hu)
        (le_trans (WithTop.coe_le_coe.2 ht) hσu)
        (le_trans (WithTop.coe_le_coe.2 ht) hτu)).2.1
    · intro t ht
      exact (hω i j t (lt_of_le_of_lt (WithTop.coe_le_coe.2 ht) hu)
        (le_trans (WithTop.coe_le_coe.2 ht) hσu)
        (le_trans (WithTop.coe_le_coe.2 ht) hτu)).2.2
  have hrat : ∀ᵐ (s : ℝ≥0) ∂lebesgueNNReal, ∀ q : ℚ,
      (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) < ζ ω →
      s ∈ Set.Ioc 0 (Real.toNNReal (q : ℝ)) → a s ω = b s ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) < ζ ω
    · obtain ⟨i, hi⟩ := ((tendsto_order.1 hσt).1 (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) hq).exists
      obtain ⟨j, hj⟩ := ((tendsto_order.1 hτt).1 (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) hq).exists
      filter_upwards [hlocal i j (Real.toNNReal (q : ℝ)) hq hi.le hj.le] with s hs
      intro _ hmem
      exact hs hmem
    · exact Eventually.of_forall fun s hq' => absurd hq' hq
  have hne0 : ∀ᵐ (s : ℝ≥0) ∂lebesgueNNReal, s ≠ 0 := by
    rw [ae_iff]
    simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  filter_upwards [hrat, hne0] with s hs hs0 hlt
  have hspos : 0 < s := pos_iff_ne_zero.2 hs0
  cases hζ : ζ ω with
  | top =>
      obtain ⟨q, -, hsq, -⟩ :=
        (NNReal.lt_iff_exists_rat_btwn s (s + 1)).1 (lt_add_one s)
      have hqtop : (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) < ζ ω := by
        rw [hζ]
        exact WithTop.coe_lt_top _
      exact hs q hqtop ⟨hspos, le_of_lt hsq⟩
  | coe c =>
      have hsc : s < c := by
        rw [hζ] at hlt
        exact WithTop.coe_lt_coe.mp hlt
      obtain ⟨q, -, hsq, hqc⟩ := (NNReal.lt_iff_exists_rat_btwn s c).1 hsc
      have hqlt : (Real.toNNReal (q : ℝ) : WithTop ℝ≥0) < ζ ω := by
        rw [hζ]
        exact WithTop.coe_lt_coe.2 hqc
      exact hs q hqlt ⟨hspos, le_of_lt hsq⟩

/-- The indicator of `{t < ζ}` is right-continuous along each path. -/
private lemma isRightContinuous_indicator_lt_time (ζ : Ω → WithTop ℝ≥0) (ω : Ω) :
    IsRightContinuous fun t : ℝ≥0 ↦
      {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  cases hζ : ζ ω with
  | top =>
      have hfun : (fun t : ℝ≥0 ↦
          {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) = fun _ ↦ (1 : ℝ) := by
        funext t
        have hmem : ω ∈ {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'} := by
          simpa [hζ] using (WithTop.coe_lt_top t)
        rw [Set.indicator_of_mem hmem]
      rw [hfun]
      exact IsRightContinuous.const
  | coe c =>
      have hfun : (fun t : ℝ≥0 ↦
          {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
          fun t : ℝ≥0 ↦ if t < c then (1 : ℝ) else 0 := by
        funext t
        by_cases ht : t < c
        · have hmem : ω ∈ {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'} := by
            simpa [hζ] using (WithTop.coe_lt_coe.2 ht)
          rw [Set.indicator_of_mem hmem]
          simp [ht]
        · have hnot : ω ∉ {ω' : Ω | (t : WithTop ℝ≥0) < ζ ω'} := by
            simp only [Set.mem_ofPred_eq, not_lt]
            rw [hζ]
            exact WithTop.coe_le_coe.2 (le_of_not_gt ht)
          rw [Set.indicator_of_notMem hnot]
          simp [ht]
      rw [hfun]
      intro t
      by_cases htr : t < c
      · have hev : ∀ᶠ s : ℝ≥0 in 𝓝[>] t, s < c :=
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htr)
        have hconst : (fun s : ℝ≥0 ↦ if s < c then (1 : ℝ) else 0) =ᶠ[𝓝[>] t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hev] with s hs
          simp [hs]
        have ht1 : (if t < c then (1 : ℝ) else 0) = 1 := by simp [htr]
        exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq hconst ht1
      · have hconst : (fun s : ℝ≥0 ↦ if s < c then (1 : ℝ) else 0) =ᶠ[𝓝[>] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hsc : ¬ s < c := not_lt.mpr (le_trans (le_of_not_gt htr) (le_of_lt hs))
          simp [hsc]
        have ht0 : (if t < c then (1 : ℝ) else 0) = 0 := by simp [htr]
        exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq hconst ht0

omit [𝓕.IsRightContinuous] in
/-- A progressive process multiplied by the indicator of `{s < ζ ∧ s ≤ σ i}` is progressive. -/
theorem mask (h𝓕 : 𝓕.IsCompleteFor P) (hs : IsAnnouncedBy 𝓕 P ζ σ) (i : ℕ)
    {a : ℝ≥0 → Ω → ℝ} (ha : IsStronglyProgressive 𝓕 a) :
    IsStronglyProgressive 𝓕 (fun s ω ↦ if (s : WithTop ℝ≥0) < ζ ω ∧ (s : WithTop ℝ≥0) ≤ σ i ω then a s ω else 0) := by
  have hζ : IsStoppingTime 𝓕 ζ :=
    Kallenberg.isStoppingTime_of_isPredictableTime h𝓕 ⟨σ, hs⟩
  let c : ℝ≥0 → Ω → ℝ := fun s ↦ {ω | (s : WithTop ℝ≥0) < ζ ω}.indicator fun _ ↦ (1 : ℝ)
  have hc_adapted : Adapted 𝓕 c := fun s =>
    measurable_const.indicator (hζ.measurableSet_gt s)
  have hc_rc : ∀ ω, IsRightContinuous fun s ↦ c s ω :=
    fun ω ↦ isRightContinuous_indicator_lt_time ζ ω
  have hc_prog : IsStronglyProgressive 𝓕 c :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      hc_adapted.stronglyAdapted hc_rc
  have hac : IsStronglyProgressive 𝓕 (fun s ω ↦ a s ω * c s ω) := ha.mul hc_prog
  have hmasked : IsStronglyProgressive 𝓕
      (fun s ω ↦ {ω | (s : WithTop ℝ≥0) ≤ σ i ω}.indicator (fun ω ↦ a s ω * c s ω) ω) :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_indicator_stoppingTime hac (hs.isStoppingTime i)
  convert hmasked using 1
  funext s ω
  dsimp only [c]
  by_cases hlt : (s : WithTop ℝ≥0) < ζ ω <;> by_cases hle : (s : WithTop ℝ≥0) ≤ σ i ω
  · have hmemσ : ω ∈ {ω' : Ω | (s : WithTop ℝ≥0) ≤ σ i ω'} := hle
    have hmemζ : ω ∈ {ω' : Ω | (s : WithTop ℝ≥0) < ζ ω'} := hlt
    rw [ite_eq_left ⟨hlt, hle⟩, Set.indicator_of_mem hmemσ, Set.indicator_of_mem hmemζ]
    ring
  · have hnotσ : ω ∉ {ω' : Ω | (s : WithTop ℝ≥0) ≤ σ i ω'} := by simpa using hle
    rw [ite_eq_right (by tauto), Set.indicator_of_notMem hnotσ]
  · have hnotζ : ω ∉ {ω' : Ω | (s : WithTop ℝ≥0) < ζ ω'} := by simpa using hlt
    have hmemσ : ω ∈ {ω' : Ω | (s : WithTop ℝ≥0) ≤ σ i ω'} := hle
    rw [ite_eq_right (by tauto), Set.indicator_of_mem hmemσ, Set.indicator_of_notMem hnotζ]
    ring
  · have hnotζ : ω ∉ {ω' : Ω | (s : WithTop ℝ≥0) < ζ ω'} := by simpa using hlt
    have hnotσ : ω ∉ {ω' : Ω | (s : WithTop ℝ≥0) ≤ σ i ω'} := by simpa using hle
    rw [ite_eq_right (by tauto), Set.indicator_of_notMem hnotσ]

end StopPatching

end Kallenberg.Internal.StochasticGeometry
