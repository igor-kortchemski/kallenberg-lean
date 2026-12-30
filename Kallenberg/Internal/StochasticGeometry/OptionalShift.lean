/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
public import Kallenberg.Internal.StochasticEquations.StrongMarkovProperty
-- `import all` for the private `setIntegral_cond`
import all Kallenberg.Internal.StochasticEquations.StrongMarkovProperty

/-! # Auxiliary results: Shift under a past event

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`.

A solution `X` of a local martingale problem with countably many tests, shifted by an optional time
`τ`, solves the same problem after conditioning on an event `A` of the past of `τ` on which `τ` is
finite. The filtration of the shifted path is formed by the σ-fields at the times `τ + t`. The test
processes of the shifted path are localized by the delays `hit D i n (X ω) - τ ω`: stopped there,
they are the increments after `τ` of the bounded martingales obtained from the test processes of
`X`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.OptionalShift

open StoppedTests

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### The filtration after an optional time -/

section Times

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}

/-- An optional time plus a constant is optional. -/
private lemma isStoppingTime_add (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) : IsStoppingTime 𝓕 fun ω ↦ τ ω + (t : WithTop ℝ≥0) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · simpa using hτ
  · have hw : IsWeaklyOptional 𝓕 τ :=
      Kallenberg.Internal.Martingale.isWeaklyOptional_iff.2 fun s ↦ 𝓕.le_rightCont s _ (hτ s)
    exact hw.isStoppingTime_add ht

/-- The filtration formed by the σ-fields at the times `τ + t`. -/
private noncomputable def shiftedFiltration (hτ : IsStoppingTime 𝓕 τ) : Filtration ℝ≥0 m where
  seq t := (isStoppingTime_add hτ t).ambientSpace
  mono' _ _ hst := Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun _ ↦ add_le_add le_rfl (WithTop.coe_le_coe.2 hst)
  le' _ := fun _ hA ↦ hA.1

/-- The σ-field at `τ` is contained in the σ-field at `τ + t`. -/
private lemma ambientSpace_le_shifted (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) : hτ.ambientSpace ≤ shiftedFiltration hτ t :=
  Kallenberg.Internal.Martingale.ambientSpace_mono hτ (isStoppingTime_add hτ t) fun _ ↦ le_self_add

/-- The past at time `t` is contained in the σ-field at `τ + t`. -/
private lemma le_shifted (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) : 𝓕 t ≤ shiftedFiltration hτ t := by
  obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 t
  rw [← hh]
  exact Kallenberg.Internal.Martingale.ambientSpace_mono h (isStoppingTime_add hτ t) fun _ ↦ le_add_self

/-- The event that `τ` is infinite belongs to the σ-field at `τ + t`. -/
private lemma measurableSet_eq_top (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) : MeasurableSet[shiftedFiltration hτ t] {ω | τ ω = ⊤} :=
  ambientSpace_le_shifted hτ t _ (Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤))

/-- The delay between `τ` and a second optional time `ρ` is optional for the filtration after `τ`.
-/
private lemma isStoppingTime_delay (hτ : IsStoppingTime 𝓕 τ) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    IsStoppingTime (shiftedFiltration hτ) fun ω ↦ if τ ω = ⊤ then ⊤ else ρ ω - τ ω := by
  intro t
  have h : {ω | (if τ ω = ⊤ then ⊤ else ρ ω - τ ω) ≤ (t : WithTop ℝ≥0)} = {ω | ρ ω ≤ τ ω + (t : WithTop ℝ≥0)} ∩ {ω | τ ω = ⊤}ᶜ := by
    ext ω
    by_cases hω : τ ω = ⊤
    · simpa [hω] using (WithTop.coe_lt_top t).not_ge
    · simpa [hω] using (tsub_le_iff_left (a := ρ ω) (b := τ ω) (c := (t : WithTop ℝ≥0)))
  rw [h]
  exact MeasurableSet.inter (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (isStoppingTime_add hτ t) _
    (hρ.measurableSet_stopping_time_le (isStoppingTime_add hτ t))) (measurableSet_eq_top hτ t).compl

/-- For a bounded continuous martingale `N`, the increments of `N` after an optional time `τ` form a
martingale for the filtration after `τ`, under the probability conditioned on an event of the past
of `τ` on which `τ` is finite. -/
private lemma martingale_increment {P : Measure Ω} [IsProbabilityMeasure P] (hτ : IsStoppingTime 𝓕 τ) {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N 𝓕 P) (hNp : IsStronglyProgressive 𝓕 N) {K : ℝ} (hK : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω) {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (hP : P A ≠ 0)
    (hfin : ∀ ω ∈ A, τ ω ≠ ⊤) :
    Martingale (fun (t : ℝ≥0) ω ↦ stoppedValue N (fun ω ↦ τ ω + (t : WithTop ℝ≥0)) ω - stoppedValue N τ ω) (shiftedFiltration hτ)
      (ProbabilityTheory.cond P A) := by
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond P A) := ProbabilityTheory.cond_isProbabilityMeasure hP
  have hm (t : ℝ≥0) : Measurable[shiftedFiltration hτ t] (stoppedValue N fun ω ↦ τ ω + (t : WithTop ℝ≥0)) :=
    (measurable_stoppedValue hNp (isStoppingTime_add hτ t)).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (isStoppingTime_add hτ t)) le_rfl
  have hmτ : Measurable[hτ.ambientSpace] (stoppedValue N τ) :=
    (measurable_stoppedValue hNp hτ).mono (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
  have had : StronglyAdapted (shiftedFiltration hτ)
      fun (t : ℝ≥0) ω ↦ stoppedValue N (fun ω ↦ τ ω + (t : WithTop ℝ≥0)) ω - stoppedValue N τ ω := fun t ↦
    ((hm t).sub (hmτ.mono (ambientSpace_le_shifted hτ t) le_rfl)).stronglyMeasurable
  have hi (t : ℝ≥0) : Integrable (stoppedValue N fun ω ↦ τ ω + (t : WithTop ℝ≥0)) P :=
    Integrable.of_bound ((hm t).mono ((shiftedFiltration hτ).le t) le_rfl).aestronglyMeasurable K (hK.mono fun ω hω ↦ hω _)
  have hiτ : Integrable (stoppedValue N τ) P :=
    Integrable.of_bound (hmτ.mono (fun _ h ↦ h.1) le_rfl).aestronglyMeasurable K (hK.mono fun ω hω ↦ hω _)
  have hint (t : ℝ≥0) : Integrable (fun ω ↦ stoppedValue N (fun ω ↦ τ ω + (t : WithTop ℝ≥0)) ω - stoppedValue N τ ω)
      (ProbabilityTheory.cond P A) :=
    (((hi t).sub hiτ).restrict (s := A)).smul_measure (ENNReal.inv_ne_top.2 hP)
  have hrc {σ : Ω → WithTop ℝ≥0} (h : IsStoppingTime 𝓕 σ) : IsStoppingTime 𝓕.rightCont σ := fun t ↦ 𝓕.le_rightCont t _ (h t)
  refine ⟨had, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq ((shiftedFiltration hτ).le s) (hint t)
    (fun C _ _ ↦ (hint s).integrableOn) (fun C hC _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  have hCA : MeasurableSet[(isStoppingTime_add hτ s).ambientSpace] (C ∩ A) := MeasurableSet.inter hC (ambientSpace_le_shifted hτ s _ hA)
  have hCA' : MeasurableSet[(hrc (isStoppingTime_add hτ s)).ambientSpace] (C ∩ A) :=
    ⟨hCA.1, fun t ↦ 𝓕.le_rightCont t _ (hCA.2 t)⟩
  have h := Kallenberg.Internal.StochasticEquations.setIntegral_stoppedValue_eq hN hK hc (hrc (isStoppingTime_add hτ s))
    (hrc (isStoppingTime_add hτ t)) (.of_forall fun ω ↦ add_le_add le_rfl (WithTop.coe_le_coe.2 hst)) hCA'
    (.of_forall fun ω hω ↦ WithTop.add_lt_top.2 ⟨lt_top_iff_ne_top.2 (hfin ω hω.2), WithTop.coe_lt_top t⟩)
  rw [Kallenberg.Internal.StochasticEquations.setIntegral_cond P ((shiftedFiltration hτ).le s C hC),
    Kallenberg.Internal.StochasticEquations.setIntegral_cond P ((shiftedFiltration hτ).le s C hC),
    integral_sub (hi t).integrableOn hiτ.integrableOn, integral_sub (hi s).integrableOn hiτ.integrableOn, h]

end Times

/-! ### The test processes of a shifted path -/

section Paths

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] {D : Spec Z} {p : C(ℝ≥0, Z)}

/-- The path `p` after the time `s`. -/
private def after (s : ℝ≥0) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z) := ⟨fun t ↦ p (t + s), by fun_prop⟩

/-- The test processes of the path after the time `s` are the increments of the test processes. -/
private lemma val_after (h : IsOK D p) (i : ℕ) (s t : ℝ≥0) : val D i t (after s p) = val D i (s + t) p - val D i s p := by
  have h1 := Kallenberg.Internal.StochasticEquations.integral_lebesgueNNReal_Ioc_add (fun r ↦ D.g i (p r)) s 0 t
  have h2 : ∫ r in Set.Ioc 0 (s + t), D.g i (p r) ∂lebesgueNNReal =
      ∫ r in Set.Ioc 0 s, D.g i (p r) ∂lebesgueNNReal + ∫ r in Set.Ioc s (s + t), D.g i (p r) ∂lebesgueNNReal := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) (le_self_add (a := s) (b := t))]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (h.2 i s)
      ((h.2 i (s + t)).mono_set (Set.Ioc_subset_Ioc_left zero_le))
  have h3 (r : ℝ≥0) : after s p r = p (s + r) := congrArg p (add_comm r s)
  rw [add_zero] at h1
  simp only [val, h3, add_zero, h2, h1]
  ring

/-- If the admissible paths are stable under shifts, the path after the time `s` is admissible with
integrable densities. -/
private lemma ok_after (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, Z)) ∈ D.good) (h : IsOK D p)
    (s : ℝ≥0) : IsOK D (after s p) := by
  refine ⟨stable p h.1 s, fun i t ↦ ?_⟩
  have h1 : IntegrableOn (fun r ↦ D.g i (p r)) (Set.Ioc (s + 0) (s + t)) lebesgueNNReal :=
    (h.2 i (s + t)).mono_set (Set.Ioc_subset_Ioc_left zero_le)
  rw [IntegrableOn, ← Kallenberg.Internal.StochasticEquations.map_add_left_lebesgueNNReal_restrict_Ioc,
    ((continuous_const_add s).measurableEmbedding (add_right_injective s)).integrable_map_iff] at h1
  refine h1.congr (.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply, after, ContinuousMap.coe_mk, add_comm s]

/-- The test process after the time `a`, stopped at the delay between `a` and `c`, is an increment
of the test process stopped at `c`. -/
private lemma val_after_min (h : IsOK D p) (i : ℕ) (a t : ℝ≥0) (c : WithTop ℝ≥0) :
    val D i (min (t : WithTop ℝ≥0) (c - (a : WithTop ℝ≥0))).untopA (after a p) =
      val D i (min ((a + t : ℝ≥0) : WithTop ℝ≥0) c).untopA p - val D i (min (a : WithTop ℝ≥0) c).untopA p := by
  rw [val_after h]
  cases c with
  | top => simp only [WithTop.top_sub_coe, Kallenberg.Internal.StochasticCalculus.untopA_min_top]
  | coe c =>
    rw [← WithTop.coe_sub]
    simp only [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac, ← min_add_add_left, add_tsub_cancel_of_le hac]
    · rw [tsub_eq_zero_of_le hca, min_eq_right zero_le, min_eq_right hca, min_eq_right (hca.trans le_self_add), add_zero, sub_self, sub_self]

end Paths

/-! ### The shifted solution -/

section Shift

variable {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ω : Type*} {m : MeasurableSpace Ω}
  {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The path after `τ` is adapted to the filtration after `τ`. -/
private lemma adapted_after {X : Ω → C(ℝ≥0, Z)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Adapted (shiftedFiltration hτ) fun t ω ↦ after ((τ ω).untopD 0) (X ω) t := by
  classical
  intro t
  have hXp : IsStronglyProgressive 𝓕 fun t ω ↦ X ω t := hX.stronglyAdapted.isStronglyProgressive_of_continuous fun ω ↦ (X ω).continuous
  have h1 : Measurable[shiftedFiltration hτ t] (stoppedValue (fun t ω ↦ X ω t) fun ω ↦ τ ω + (t : WithTop ℝ≥0)) :=
    (measurable_stoppedValue hXp (isStoppingTime_add hτ t)).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (isStoppingTime_add hτ t)) le_rfl
  have h2 : (fun ω ↦ after ((τ ω).untopD 0) (X ω) t) =
      fun ω ↦ if τ ω = ⊤ then X ω t else stoppedValue (fun t ω ↦ X ω t) (fun ω ↦ τ ω + (t : WithTop ℝ≥0)) ω := by
    funext ω
    by_cases hω : τ ω = ⊤
    · rw [ite_eq_left hω]
      change X ω (t + (τ ω).untopD 0) = X ω t
      rw [hω]
      exact congrArg (X ω) (add_zero t)
    · rw [ite_eq_right hω]
      change X ω (t + (τ ω).untopD 0) = X ω (τ ω + (t : WithTop ℝ≥0)).untopA
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hω
      rw [← ha, ← WithTop.coe_add, add_comm a t]
      rfl
  beta_reduce
  rw [h2]
  exact Measurable.ite (measurableSet_eq_top hτ t) ((hX t).mono (le_shifted hτ t) le_rfl) h1

/-- The path after `τ` solves the problem under the probability conditioned on an event of the past
of `τ` on which `τ` is finite, for the augmentation of the filtration after `τ`. -/
private lemma runs_after (h𝓕 : 𝓕.IsCompleteFor P) {D : Spec Z}
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, Z)) ∈ D.good) {X : Ω → C(ℝ≥0, Z)} (h : IsRuns D 𝓕 P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (hP : P A ≠ 0)
    (hfin : ∀ ω ∈ A, τ ω ≠ ⊤) :
    IsRuns (Ω := NullMeasurableSpace Ω (ProbabilityTheory.cond P A)) D ((shiftedFiltration hτ).augmentation (ProbabilityTheory.cond P A))
      (ProbabilityTheory.cond P A).completion fun ω ↦ after ((τ ω).untopD 0) (X ω) := by
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond P A) := ProbabilityTheory.cond_isProbabilityMeasure hP
  obtain ⟨⟨-, -, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (shiftedFiltration hτ) (ProbabilityTheory.cond P A)
  have hYa := adapted_after h.1 hτ
  have ho : ∀ᵐ ω ∂(ProbabilityTheory.cond P A), τ ω ≠ ⊤ ∧ IsOK D (X ω) := by
    filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le h.2.1, ProbabilityTheory.ae_cond_mem hA.1] with ω h1 h2
    exact ⟨hfin ω h2, h1⟩
  have hok : ∀ᵐ ω ∂(ProbabilityTheory.cond P A), IsOK D (after ((τ ω).untopD 0) (X ω)) := ho.mono fun ω hω ↦ ok_after stable hω.2 _
  have hYp (i : ℕ) : IsStronglyProgressive (shiftedFiltration hτ) fun t ω ↦ val D i t (after ((τ ω).untopD 0) (X ω)) := fun t ↦
    (isStronglyProgressive_val D i t).comp_measurable (measurable_fst.prodMk ((measurable_evalFiltration hYa t).comp measurable_snd))
  have hXp (i : ℕ) : IsStronglyProgressive 𝓕 fun t ω ↦ val D i t (X ω) := fun t ↦
    (isStronglyProgressive_val D i t).comp_measurable (measurable_fst.prodMk ((measurable_evalFiltration h.1 t).comp measurable_snd))
  have hσ (i n : ℕ) := isStoppingTime_delay hτ (isStoppingTime_hit h.1 D i n)
  refine ⟨fun t ↦ (hYa t).mono (h3 t) le_rfl, hok, fun i ↦ ⟨⟨fun t ↦ ((hYp i).stronglyAdapted t).mono (h3 t),
    fun n ω ↦ if τ ω = ⊤ then ⊤ else hit D i n (X ω) - τ ω, ⟨⟨fun n t ↦ h3 t _ (hσ i n t), ?_⟩, ?_⟩, fun n ↦ ?_⟩,
    hok.mono fun ω hω ↦ continuous_val hω i⟩⟩
  · refine ho.mono fun ω hω ↦ ?_
    simp only [hω.1, ite_false]
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hω.1
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ absurd hc not_top_lt⟩
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hc.ne
    filter_upwards [(tendsto_hit hω.2 i).eventually (Ioi_mem_nhds (WithTop.coe_lt_top (r + a)))] with n hn
    rw [lt_tsub_iff_right, ← ha, ← WithTop.coe_add]
    exact hn
  · refine .of_forall fun ω k n hkn ↦ ?_
    by_cases hω : τ ω = ⊤
    · simp [hω]
    · simp only [hω, ite_false]
      exact tsub_le_tsub_right (hit_mono D i (X ω) hkn) _
  · let N : ℝ≥0 → Ω → ℝ := stoppedProcess (fun t ω ↦ val D i t (X ω)) fun ω ↦ hit D i n (X ω)
    have hN : Martingale N 𝓕 P := martingale_of_runs h𝓕 h i n
    have hK : ∀ᵐ ω ∂P, ∀ t, |N t ω| ≤ n := h.2.1.mono fun ω hω ↦ abs_stoppedProcess_le hω i n
    have hc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω := h.2.1.mono fun ω hω ↦
      Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (M := fun t ω ↦ val D i t (X ω)) (continuous_val hω i) _
    have h4 := martingale_increment hτ hN ((hXp i).stoppedProcess (isStoppingTime_hit h.1 D i n)) hK hc hA hP hfin
    have h5 : Martingale (stoppedProcess (fun t ω ↦ val D i t (after ((τ ω).untopD 0) (X ω)))
        fun ω ↦ if τ ω = ⊤ then ⊤ else hit D i n (X ω) - τ ω) (shiftedFiltration hτ) (ProbabilityTheory.cond P A) := by
      refine h4.congr ((hYp i).stronglyAdapted_stoppedProcess (hσ i n)) fun t ↦ ?_
      filter_upwards [ho] with ω hω
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hω.1
      have h6 := val_after_min hω.2 i a t (hit D i n (X ω))
      have h7 : (min (t : WithTop ℝ≥0) (if τ ω = ⊤ then ⊤ else hit D i n (X ω) - τ ω)) =
          min (t : WithTop ℝ≥0) (hit D i n (X ω) - (a : WithTop ℝ≥0)) := by
        rw [ite_eq_right hω.1, ha]
      have h8 : (τ ω).untopD 0 = a := by rw [← ha]; rfl
      have h9 : (τ ω).untopA = a := by rw [← ha]; rfl
      have h10 : (τ ω + (t : WithTop ℝ≥0)).untopA = a + t := by rw [← ha, ← WithTop.coe_add]; rfl
      simp only [stoppedValue, N, stoppedProcess, h7, h8, h9, h10]
      exact h6.symm
    have h6 := Kallenberg.Internal.StochasticEquations.martingale_augmentation_of_continuous h5 (hok.mono fun ω hω ↦
      Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (M := fun t ω ↦ val D i t (after ((τ ω).untopD 0) (X ω)))
        (continuous_val hω i) _)
    simp only [val_zero, sub_zero]
    exact h6

/-- Let the random path `X` solve a local martingale problem whose admissible paths are stable under
shifts, let `τ` be an optional time, and let `A` be an event of positive probability in the σ-field
at `τ`, on which `τ` is finite. Then the conditional law, given `A`, of the path `X` shifted by `τ`
solves the same problem. -/
theorem shift (h𝓕 : 𝓕.IsCompleteFor P) {D : Spec Z}
    (stable : ∀ p ∈ D.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, Z)) ∈ D.good) {X : Ω → C(ℝ≥0, Z)} (h : IsRuns D 𝓕 P X)
    {τ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime 𝓕 τ) {A : Set Ω} (ha : MeasurableSet[ht.ambientSpace] A) (hp : P A ≠ 0)
    (hf : ∀ ω ∈ A, τ ω ≠ ⊤) :
    IsLaw D ((ProbabilityTheory.cond P A).map (fun ω ↦ (⟨fun s ↦ X ω (s + (τ ω).untopD 0), by fun_prop⟩ : C(ℝ≥0, Z)))) := by
  have hQ : IsProbabilityMeasure (ProbabilityTheory.cond P A) := ProbabilityTheory.cond_isProbabilityMeasure hp
  obtain ⟨⟨h1, h2, -⟩, -⟩ := Kallenberg.augmentation_isLeast (shiftedFiltration ht) (ProbabilityTheory.cond P A)
  have hQ' : IsProbabilityMeasure (ProbabilityTheory.cond P A).completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion _
  have hY : Measurable fun ω ↦ after ((τ ω).untopD 0) (X ω) :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (adapted_after h.1 ht t).mono ((shiftedFiltration ht).le t) le_rfl
  have h3 := StoppedTests.map h2 (runs_after h𝓕 stable h ht ha hp hf)
  exact (congrArg (IsLaw D) (Kallenberg.Internal.BrownianCalculus.map_completion_eq (ProbabilityTheory.cond P A) hY.aemeasurable)).mp h3

end Shift

end Kallenberg.Internal.StochasticGeometry.OptionalShift
