/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Stopped processes and filtrations

Shared martingale and monotonicity facts for stopped processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Progressive

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A strongly progressive real-valued process is jointly measurable in time and probability. -/
theorem _root_.ProbabilityTheory.IsStronglyProgressive.measurable_uncurry {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    Measurable (Function.uncurry V) := by
  have hVp : IsProgressive 𝓕 V := hV.isProgressive
  let t : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ Set.Iic (n : ℝ≥0) ×ˢ Set.univ
  have htm (n : ℕ) : MeasurableSet (t n) :=
    (measurableSet_Iic (α := ℝ≥0) (a := (n : ℝ≥0))).prod MeasurableSet.univ
  have hcov : (Set.univ : Set (ℝ≥0 × Ω)) ⊆ ⋃ n, t n := by
    intro p _
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact Set.mem_iUnion.2 ⟨n, ⟨hn, trivial⟩⟩
  let f : ∀ n, t n → ℝ := fun n q ↦ V q.1.1 q.1.2
  have hfm (n : ℕ) : Measurable (f n) := by
    let e : t n → Set.Iic (n : ℝ≥0) × Ω := fun q ↦ (⟨q.1.1, q.2.1⟩, q.1.2)
    have he : Measurable e := by
      refine Measurable.prodMk ?_ ?_
      · exact Measurable.subtype_mk (p := fun s : ℝ≥0 ↦ s ≤ (n : ℝ≥0))
          (f := fun q : t n ↦ q.1.1) (measurable_fst.comp measurable_subtype_coe)
          (h := fun q : t n ↦ q.2.1)
      · exact measurable_snd.comp measurable_subtype_coe
    have hprod_le :
        (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n) ≤
          (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0) × Ω)) := by
      change (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n) ≤
        (inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod m
      rw [MeasurableSpace.prod, MeasurableSpace.prod]
      exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.le n)) _
    have he' : @Measurable (t n) (Set.Iic (n : ℝ≥0) × Ω) _
        ((inferInstance : MeasurableSpace (Set.Iic (n : ℝ≥0))).prod (𝓕 n)) e :=
      he.mono le_rfl hprod_le
    have hcomp : Measurable
        ((fun p : Set.Iic (n : ℝ≥0) × Ω ↦ V (p.1 : ℝ≥0) p.2) ∘ e) :=
      (hVp n).comp he'
    have hfun : ((fun p : Set.Iic (n : ℝ≥0) × Ω ↦ V (p.1 : ℝ≥0) p.2) ∘ e) =
        fun q : t n ↦ V q.1.1 q.1.2 := by
      funext q
      rfl
    rw [hfun] at hcomp
    simpa [f] using hcomp
  have htf : ∀ (i j : ℕ) (x : ℝ≥0 × Ω) (hxi : x ∈ t i) (hxj : x ∈ t j),
      f i ⟨x, hxi⟩ = f j ⟨x, hxj⟩ := fun _ _ _ _ _ ↦ rfl
  have hlift : Measurable (Set.iUnionLift t f htf Set.univ hcov) :=
    measurable_iUnionLift htf hcov htm hfm
  have hmem : Measurable fun p : ℝ≥0 × Ω ↦
      (⟨p, trivial⟩ : (Set.univ : Set (ℝ≥0 × Ω))) :=
    measurable_id.subtype_mk
  have hEq : Function.uncurry V = fun p : ℝ≥0 × Ω ↦
      Set.iUnionLift t f htf Set.univ hcov ⟨p, trivial⟩ := by
    funext p
    obtain ⟨n, hn⟩ : ∃ n, p ∈ t n := by
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      exact ⟨n, ⟨hn, trivial⟩⟩
    rw [Set.iUnionLift_of_mem (S := t) (f := f) (hf := htf) (T := Set.univ) (hT := hcov)
      (x := ⟨p, trivial⟩) (i := n) hn]
    rfl
  rw [hEq]
  exact hlift.comp hmem

/-- A strongly progressive real-valued process has measurable time sections. -/
theorem measurable_section_of_isStronglyProgressive {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) (ω : Ω) : Measurable fun s : ℝ≥0 ↦ V s ω :=
  (IsStronglyProgressive.measurable_uncurry hV).comp (measurable_id.prodMk measurable_const)

end Progressive

/-- The ambient σ-field at a deterministic optional time is the filtration at that time. -/
theorem ambientSpace_isStoppingTime_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} (t : ℝ≥0) :
    (isStoppingTime_const 𝓕 t).ambientSpace = 𝓕 t := by
  obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 t
  simpa only [Subsingleton.elim h (isStoppingTime_const 𝓕 t)] using hh

/-- A martingale is a local martingale. -/
theorem isLocalMartingale_of_martingale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P) : IsLocalMartingale 𝓕 P M := by
  refine ⟨hM.stronglyAdapted, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
  have hconst : Martingale (fun (_ : ℝ≥0) (ω : Ω) ↦ M 0 ω) 𝓕 P :=
    martingale_const_fun 𝓕 P (hM.stronglyAdapted 0) (hM.integrable 0)
  have hsub : Martingale (fun (t : ℝ≥0) (ω : Ω) ↦ M t ω - M 0 ω) 𝓕 P := hM.sub hconst
  simpa [stoppedProcess_const_top] using hsub

/-- A continuous local martingale stopped at an optional time is a continuous local martingale. -/
theorem isContinuousLocalMartingale_stoppedProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) := by
  refine ⟨isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale
    (hM.continuous.mono fun ω h ↦ h.isRightContinuous) hτ, ?_⟩
  filter_upwards [hM.continuous] with ω h
  exact continuous_stoppedProcess h τ

/-- Stopping a monotone real path at any time gives a monotone path. -/
theorem monotone_stoppedProcess {Ω : Type*} {V : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : Monotone fun t ↦ V t ω) : Monotone fun t ↦ stoppedProcess V τ t ω := by
  intro s t hst
  refine h (WithTop.coe_le_coe.1 ?_)
  rw [coe_untopA_min, coe_untopA_min]
  exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)

/-- The stopped total supremum increases with the stopping time. -/
theorem monotone_totalSup_stoppedProcess {Ω : Type*} {M : ℝ≥0 → Ω → ℝ}
    {ρ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} (hρm : Monotone fun n ↦ ρ n ω) :
    Monotone fun n ↦ totalSup (stoppedProcess M (ρ n)) ω := by
  intro m n hmn
  refine iSup_le fun t ↦ ?_
  let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ m ω)).untopA
  have hs : min (s : WithTop ℝ≥0) (ρ n ω) = min (t : WithTop ℝ≥0) (ρ m ω) := by
    rw [coe_untopA_min]
    exact min_eq_left ((min_le_right _ _).trans (hρm hmn))
  have hval : stoppedProcess M (ρ m) t ω = stoppedProcess M (ρ n) s ω := by
    simp only [stoppedProcess, ← hs]
  rw [hval]
  exact le_iSup (fun t ↦ ‖stoppedProcess M (ρ n) t ω‖ₑ) s

/-- The terminal value of a stopped process increases with the stopping time. -/
theorem monotone_terminalValue_stoppedProcess {Ω : Type*} {Q : ℝ≥0 → Ω → ℝ}
    {ρ : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} (hρm : Monotone fun n ↦ ρ n ω) :
    Monotone fun n ↦ terminalValue (stoppedProcess Q (ρ n)) ω := by
  intro m n hmn
  refine iSup_le fun t ↦ ?_
  let s : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ m ω)).untopA
  have hs : min (s : WithTop ℝ≥0) (ρ n ω) = min (t : WithTop ℝ≥0) (ρ m ω) := by
    rw [coe_untopA_min]
    exact min_eq_left ((min_le_right _ _).trans (hρm hmn))
  have hval : stoppedProcess Q (ρ m) t ω = stoppedProcess Q (ρ n) s ω := by
    simp only [stoppedProcess, ← hs]
  rw [hval]
  exact le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess Q (ρ n) t ω)) s

end Kallenberg.Internal.StochasticCalculus
