/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.DeterministicPoissonCriterion
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonBoundedness
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Mathlib.Probability.ConditionalExpectation
public import Kallenberg.Internal.LevyProcesses.Completions
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.LebesgueTime
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonCounterexample
public import Kallenberg.Internal.LevyProcesses.SigmaFields

/-! # The criterion for a general filtration, the quasi-left-continuous case, and a counterexample

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### General helpers for deterministic compensators -/

/-- A marked random measure whose expected measure is finite on bounded sets is locally integrable:
the constant times `n` localize its mass process. -/
private lemma hasLocallyIntegrableLimit_markProcess_of_bind_isBoundedlyFinite {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S]
    {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (hμbf : (P.bind ξ).IsBoundedlyFinite) {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    HasLocallyIntegrableLimit 𝓕 P (markProcess ξ B) := by
  classical
  have hmono : ∀ ω, Monotone fun t : ℝ≥0 => markProcess ξ B t ω := by
    intro ω s t hst
    have hfin : ξ ω (Set.Ioc 0 t ×ˢ B) ≠ ⊤ :=
      (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded
        ((Metric.isBounded_Ioc 0 t).prod hb) |>.ne
    exact ENNReal.toReal_mono hfin (measure_mono
      (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) subset_rfl))
  have hstop_le (n : ℕ) (ω : Ω) :
      ∀ t : ℝ≥0, stoppedProcess (markProcess ξ B)
          (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω ≤ markProcess ξ B (n : ℝ≥0) ω := by
    intro t
    by_cases htn : t ≤ (n : ℝ≥0)
    · rw [stoppedProcess_eq_of_le (u := markProcess ξ B)
        (τ := fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) (i := t) (ω := ω)
        (show (t : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) from WithTop.coe_le_coe.mpr htn)]
      exact hmono ω htn
    · have hnt : (n : ℝ≥0) ≤ t := le_of_not_ge htn
      rw [stoppedProcess_eq_of_ge (u := markProcess ξ B)
        (τ := fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) (i := t) (ω := ω)
        (show ((n : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) from WithTop.coe_le_coe.mpr hnt)]
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  refine ⟨fun (n : ℕ) (_ : Ω) => ((n : ℝ≥0) : WithTop ℝ≥0), Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P, fun n => ?_⟩
  change ∫⁻ ω, terminalValue (stoppedProcess (markProcess ξ B)
      (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) ω ∂P < ∞
  calc
    ∫⁻ ω, terminalValue (stoppedProcess (markProcess ξ B)
        (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0))) ω ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (markProcess ξ B (n : ℝ≥0) ω) ∂P := by
          refine lintegral_mono fun ω => ?_
          change (⨆ t : ℝ≥0, ENNReal.ofReal (stoppedProcess (markProcess ξ B)
            (fun _ : Ω => ((n : ℝ≥0) : WithTop ℝ≥0)) t ω)) ≤ _
          exact iSup_le fun t => ENNReal.ofReal_le_ofReal (hstop_le n ω t)
    _ = ∫⁻ ω, ξ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) ∂P := by
          refine lintegral_congr fun ω => ?_
          have hlt : ξ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) ≠ ⊤ :=
            (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded
              ((Metric.isBounded_Ioc 0 (n : ℝ≥0)).prod hb) |>.ne
          simp [markProcess, ENNReal.ofReal_toReal hlt]
    _ = (P.bind ξ) (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) :=
          (Measure.bind_apply (measurableSet_Ioc.prod hB) hξ.measurable.aemeasurable).symm
    _ < ∞ := hμbf.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 (n : ℝ≥0)).prod hb)

/-- For a boundedly finite measure on `ℝ≥0 × S`, the mass of `(0, t] × B` decomposes at `s`. -/
private lemma measure_Ioc_sub_toReal {S : Type*} [MeasurableSpace S] [Bornology S]
    {ν : Measure (ℝ≥0 × S)} (hν : ν.IsBoundedlyFinite)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {s t : ℝ≥0} (hst : s ≤ t) :
    (ν (Set.Ioc 0 t ×ˢ B)).toReal - (ν (Set.Ioc 0 s ×ˢ B)).toReal =
      (ν (Set.Ioc s t ×ˢ B)).toReal := by
  have hfin_s : ν (Set.Ioc 0 s ×ˢ B) ≠ ⊤ :=
    (hν.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 s).prod hb)).ne
  have hfin_st : ν (Set.Ioc s t ×ˢ B) ≠ ⊤ :=
    (hν.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc s t).prod hb)).ne
  have hdisj : Disjoint (Set.Ioc 0 s ×ˢ B) (Set.Ioc s t ×ˢ B) := by
    apply Set.disjoint_left.mpr
    rintro p hp1 hp2
    exact not_lt_of_ge hp1.1.2 hp2.1.1
  have hunion : (Set.Ioc 0 s ×ˢ B) ∪ (Set.Ioc s t ×ˢ B) = Set.Ioc 0 t ×ˢ B := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨⟨hp.1.1, hp.1.2.trans hst⟩, hp.2⟩
      · exact ⟨⟨lt_of_le_of_lt zero_le hp.1.1, hp.1.2⟩, hp.2⟩
    · rintro ⟨hp1, hp2⟩
      by_cases hps : p.1 ≤ s
      · exact Or.inl ⟨⟨hp1.1, hps⟩, hp2⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hps, hp1.2⟩, hp2⟩
  rw [← hunion, measure_union hdisj (measurableSet_Ioc.prod hB), ENNReal.toReal_add hfin_s hfin_st]
  ring

/-- The increment of the mass process over `(s, t] × B`. -/
private lemma markProcess_sub_eq {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    markProcess ξ B t ω - markProcess ξ B s ω = (ξ ω (Set.Ioc s t ×ˢ B)).toReal := by
  simpa [markProcess] using measure_Ioc_sub_toReal (hξ.isBoundedlyFinite ω) hB hb hst

/-- A marked random measure with boundedly finite expectation has integrable mass at fixed times. -/
private lemma integrable_markProcess_of_bind_isBoundedlyFinite {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace S] [Bornology S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (hμbf : (P.bind ξ).IsBoundedlyFinite) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) (t : ℝ≥0) :
    Integrable (markProcess ξ B t) P := by
  have hC : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
  have hCb : Bornology.IsBounded (Set.Ioc 0 t ×ˢ B) := (Metric.isBounded_Ioc 0 t).prod hb
  have hmeas : AEMeasurable (fun ω => ξ ω (Set.Ioc 0 t ×ˢ B)) P :=
    ((Measure.measurable_coe hC).comp hξ.measurable).aemeasurable
  have hfin : ∫⁻ ω, ξ ω (Set.Ioc 0 t ×ˢ B) ∂P ≠ ∞ := by
    rw [← Measure.bind_apply hC hξ.measurable.aemeasurable]
    exact (hμbf.measure_lt_top_of_isBounded hCb).ne
  change Integrable (fun ω => (ξ ω (Set.Ioc 0 t ×ˢ B)).toReal) P
  exact integrable_toReal_of_lintegral_ne_top hmeas hfin

/-- The integral of the mass of a bounded measurable set of `ℝ≥0 × S`. -/
private lemma integral_measure_Ioc_toReal {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {C : Set (ℝ≥0 × S)} (hC : MeasurableSet C) (hCb : Bornology.IsBounded C) :
    ∫ ω, (ξ ω C).toReal ∂P = ((P.bind ξ) C).toReal := by
  have hmeas : AEMeasurable (fun ω => ξ ω C) P :=
    ((Measure.measurable_coe hC).comp hξ.measurable).aemeasurable
  have hfin : ∀ᵐ ω ∂P, ξ ω C < ∞ :=
    ae_of_all _ fun ω => (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hCb
  rw [integral_toReal hmeas hfin, Measure.bind_apply hC hξ.measurable.aemeasurable]

/-- The conditional expectation of an increment of the mass process given the past, when future
restrictions are independent of the past. -/
private lemma condExp_markProcess_sub_eq_of_indep {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → Measure (ℝ≥0 × S)} {μ : Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hξμ : P.bind ξ = μ)
    (hindep : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω => markProcess ξ B t ω - markProcess ξ B s ω | 𝓕 s]
      =ᵐ[P] fun _ => (μ (Set.Ioc s t ×ˢ B)).toReal := by
  let restrict_s : Ω → Measure (ℝ≥0 × S) := fun ω => (ξ ω).restrict (Set.Ioi s ×ˢ Set.univ)
  let C : Set (ℝ≥0 × S) := Set.Ioc s t ×ˢ B
  have hCmeas : MeasurableSet C := measurableSet_Ioc.prod hB
  have hCb : Bornology.IsBounded C := (Metric.isBounded_Ioc s t).prod hb
  have hres : ∀ ω, restrict_s ω C = ξ ω C := by
    intro ω
    dsimp [restrict_s, C]
    rw [Measure.restrict_apply hCmeas]
    congr 1
    ext p
    constructor
    · rintro ⟨hp, _⟩; exact hp
    · intro hp
      exact ⟨hp, hp.1.1, trivial⟩
  have hYeq : (fun ω => markProcess ξ B t ω - markProcess ξ B s ω)
      = fun ω => (ξ ω C).toReal := by
    funext ω
    exact markProcess_sub_eq hξ hB hb hst ω
  have hYeq' : (fun ω => (ξ ω C).toReal) = fun ω => (restrict_s ω C).toReal := by
    funext ω; rw [hres ω]
  have hres_meas : Measurable restrict_s :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure
      (measurableSet_Ioi.prod MeasurableSet.univ)).comp hξ.measurable
  have hg : Measurable fun ν : Measure (ℝ≥0 × S) => (ν C).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_coe hCmeas)
  have hYcomap : Measurable[MeasurableSpace.comap restrict_s inferInstance]
      (fun ω => markProcess ξ B t ω - markProcess ξ B s ω) := by
    rw [hYeq, hYeq']
    exact hg.comp (comap_measurable restrict_s)
  have hYstrong : StronglyMeasurable[MeasurableSpace.comap restrict_s inferInstance]
      (fun ω => markProcess ξ B t ω - markProcess ξ B s ω) := hYcomap.stronglyMeasurable
  have hcond := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap restrict_s inferInstance)
    (m₂ := 𝓕 s) (f := fun ω => markProcess ξ B t ω - markProcess ξ B s ω)
    hres_meas.comap_le (𝓕.le s) hYstrong (hindep s)
  refine hcond.trans (ae_of_all _ fun _ => ?_)
  rw [hYeq]
  rw [integral_measure_Ioc_toReal hξ hCmeas hCb, hξμ]

/-- The compensated mass process is a martingale when future restrictions are independent of the
past. -/
private lemma martingale_markProcess_sub_of_indep {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → Measure (ℝ≥0 × S)} {μ : Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    (hμbf : μ.IsBoundedlyFinite) (hξμ : P.bind ξ = μ)
    (hindep : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P)
    {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Martingale (fun t ω => markProcess ξ B t ω - markProcess (fun _ : Ω => μ) B t ω) 𝓕 P := by
  classical
  let X : ℝ≥0 → Ω → ℝ := markProcess ξ B
  let A : ℝ≥0 → Ω → ℝ := markProcess (fun _ : Ω => μ) B
  let M : ℝ≥0 → Ω → ℝ := fun t ω => X t ω - A t ω
  have hXstrong : StronglyAdapted 𝓕 X := (hadapted B hB hb).stronglyAdapted
  have hAstrong : StronglyAdapted 𝓕 A := by
    intro t
    have hconst : A t = fun _ : Ω => (μ (Set.Ioc 0 t ×ˢ B)).toReal := by
      funext ω; simp [A, markProcess]
    rw [hconst]
    exact stronglyMeasurable_const
  have hMstrong : StronglyAdapted 𝓕 M := hXstrong.sub hAstrong
  refine ⟨hMstrong, fun s t hst => ?_⟩
  have hμbf_bind : (P.bind ξ).IsBoundedlyFinite := by rwa [hξμ]
  have hXs_int : Integrable (X s) P :=
    integrable_markProcess_of_bind_isBoundedlyFinite hξ hμbf_bind hB hb s
  have hXt_int : Integrable (X t) P :=
    integrable_markProcess_of_bind_isBoundedlyFinite hξ hμbf_bind hB hb t
  have hAs_int : Integrable (A s) P := by
    have hconst : A s = fun _ : Ω => (μ (Set.Ioc 0 s ×ˢ B)).toReal := by
      funext ω; simp [A, markProcess]
    rw [hconst]; exact integrable_const _
  have hAt_int : Integrable (A t) P := by
    have hconst : A t = fun _ : Ω => (μ (Set.Ioc 0 t ×ˢ B)).toReal := by
      funext ω; simp [A, markProcess]
    rw [hconst]; exact integrable_const _
  have hMs_int : Integrable (M s) P := hXs_int.sub hAs_int
  have hMt_int : Integrable (M t) P := hXt_int.sub hAt_int
  have hYint : Integrable (fun ω => X t ω - X s ω) P := hXt_int.sub hXs_int
  have hAB_int : Integrable (fun ω => A t ω - A s ω) P := hAt_int.sub hAs_int
  have hYcond := condExp_markProcess_sub_eq_of_indep hξ hξμ hindep hB hb hst
  have hMsg : StronglyMeasurable[𝓕 s] (M s) := hMstrong s
  refine (ae_eq_condExp_of_forall_setIntegral_eq (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m)
    (𝓕.le s) hMt_int (fun C _ _ => hMs_int.integrableOn) ?_ hMsg.aestronglyMeasurable).symm
  intro C hC hCfin
  have hC_amb : MeasurableSet C := (𝓕.le s) C hC
  have hYset : ∫ x in C, (X t x - X s x) ∂P = P.real C * (μ (Set.Ioc s t ×ˢ B)).toReal := by
    have h1 := setIntegral_condExp (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m)
      (𝓕.le s) hYint hC
    rw [← h1]
    have h2 : ∫ x in C, (P[fun ω => X t ω - X s ω | 𝓕 s]) x ∂P =
        ∫ x in C, ((μ (Set.Ioc s t ×ˢ B)).toReal) ∂P := by
      refine setIntegral_congr_ae hC_amb ?_
      filter_upwards [hYcond] with x hx _
      exact hx
    rw [h2, integral_const]
    simp [measureReal_def]
  have hAset : ∫ x in C, (A t x - A s x) ∂P = P.real C * (μ (Set.Ioc s t ×ˢ B)).toReal := by
    have hconst : (fun x : Ω => A t x - A s x) = fun _ => (μ (Set.Ioc s t ×ˢ B)).toReal := by
      funext x
      simp only [A, markProcess]
      exact measure_Ioc_sub_toReal hμbf hB hb hst
    rw [hconst, integral_const]
    simp [measureReal_def]
  have hMsC : IntegrableOn (M s) C P := hMs_int.integrableOn
  have hYC : IntegrableOn (fun x => X t x - X s x) C P := hYint.integrableOn
  have hABC : IntegrableOn (fun x => A t x - A s x) C P := hAB_int.integrableOn
  let f : Ω → ℝ := fun x => M s x + (X t x - X s x)
  let g : Ω → ℝ := fun x => A t x - A s x
  have hfC : IntegrableOn f C P := hMsC.add hYC
  have hgC : IntegrableOn g C P := hABC
  have hdecomp : (fun x => M t x) = fun x => f x - g x := by
    funext x
    simp only [f, g, M, X, A]
    ring
  have hf_int : ∫ x in C, f x ∂P =
      ∫ x in C, M s x ∂P + ∫ x in C, (X t x - X s x) ∂P :=
    integral_add hMsC hYC
  have hMt_set : ∫ x in C, M t x ∂P = ∫ x in C, M s x ∂P := by
    rw [hdecomp, integral_sub hfC hgC, hf_int, hYset, hAset]
    ring
  exact hMt_set.symm

/-- If `ξ` is adapted and has deterministic expectation `μ` with no mass at time `0`, and the
restriction of `ξ` to `(t, ∞) × S` is independent of `𝓕 t` for every `t`, then the constant `μ` is a
compensator of `ξ`. -/
theorem isCompensatorMeasure_const {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] {𝓕 : Filtration ℝ≥0 m}
    {ξ : Ω → Measure (ℝ≥0 × S)} {μ : Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) (hadapted : IsAdaptedMeasure 𝓕 ξ)
    (hμbf : μ.IsBoundedlyFinite) (hμ0 : μ ({0} ×ˢ Set.univ) = 0) (hξμ : P.bind ξ = μ)
    (hindep : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P) :
    IsCompensatorMeasure 𝓕 P ξ (fun _ ↦ μ) := by
  classical
  let constMarked : IsMarkedRandomMeasure (fun _ : Ω => μ) :=
    { measurable := measurable_const
      measure_zero := fun _ => hμ0
      isBoundedlyFinite := fun _ => hμbf }
  let constAdapted : IsAdaptedMeasure 𝓕 (fun _ : Ω => μ) :=
    fun _ _ _ _ => measurable_const
  refine ⟨hξ, constMarked, fun B hB hb => ?_⟩
  have hAinc : IsIncreasingProcess 𝓕 (markProcess (fun _ : Ω => μ) B) :=
    isIncreasingProcess_markProcess constMarked constAdapted hB hb
  have hAint : HasLocallyIntegrableLimit 𝓕 P (markProcess (fun _ : Ω => μ) B) := by
    have hbind : P.bind (fun _ : Ω => μ) = μ := by
      rw [Measure.bind_const, measure_univ, one_smul]
    exact hasLocallyIntegrableLimit_markProcess_of_bind_isBoundedlyFinite constMarked
      (by rw [hbind]; exact hμbf) hB hb
  have hApred : IsStronglyPredictable 𝓕 (markProcess (fun _ : Ω => μ) B) := by
    have hmed : Measurable fun t : ℝ≥0 => μ (Set.Ioc 0 t ×ˢ B) := by
      have hmono : Monotone fun t : ℝ≥0 => μ (Set.Ioc 0 t ×ˢ B) := fun s t hst =>
        measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) subset_rfl)
      exact hmono.measurable
    have hmeas_time : Measurable fun t : ℝ≥0 => (μ (Set.Ioc 0 t ×ˢ B)).toReal :=
      ENNReal.measurable_toReal.comp hmed
    have hfun : Function.uncurry (markProcess (fun _ : Ω => μ) B) =
        fun p : ℝ≥0 × Ω => (μ (Set.Ioc 0 p.1 ×ˢ B)).toReal := by
      funext p
      rfl
    rw [IsStronglyPredictable, hfun]
    exact (Kallenberg.Internal.Discounted.measurable_predictable_of_measurable_time hmeas_time).stronglyMeasurable
  have hloc : IsLocalMartingale 𝓕 P
      (fun t ω => markProcess ξ B t ω - markProcess (fun _ : Ω => μ) B t ω) :=
    (Kallenberg.Internal.Compensator.isLocalMartingale_examples (𝓕 := 𝓕) (P := P)).1 _
      (martingale_markProcess_sub_of_indep hξ hadapted hμbf hξμ hindep hB hb)
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => markProcess ξ B t ω :=
    ae_of_all _ (isIncreasingProcess_markProcess hξ hadapted hB hb).isRightContinuous
  exact ⟨hAinc, hAint, hApred, hloc, hrc⟩

/-! ### Helpers for the counterexample with a constant full filtration -/

/-- Joint measurability in time and sample point of the mass of `(0, t] × B` for a marked random
measure with a deterministic bounded set `B`. -/
private lemma measurable_markProcess_ennreal_const {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : IsMarkedRandomMeasure ξ) {B : Set S} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Measurable fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) := by
  classical
  let qnn : ℚ → ℝ≥0 := fun q => Real.toNNReal (q : ℝ)
  let G : ℚ → ℝ≥0 × Ω → ℝ≥0∞ := fun q p =>
    if (p.1 : ℝ) < (q : ℝ) then ξ p.2 (Set.Ioc 0 (qnn q) ×ˢ B) else ⊤
  have hG_meas (q : ℚ) : Measurable (G q) := by
    have hp1 : Measurable fun p : ℝ≥0 × Ω => (p.1 : ℝ) :=
      NNReal.continuous_coe.measurable.comp measurable_fst
    have hset : MeasurableSet {p : ℝ≥0 × Ω | (p.1 : ℝ) < (q : ℝ)} :=
      measurableSet_lt hp1 measurable_const
    have hC : MeasurableSet (Set.Ioc 0 (qnn q) ×ˢ B) := measurableSet_Ioc.prod hB
    have hfun : Measurable fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 (qnn q) ×ˢ B) :=
      (Measure.measurable_coe hC).comp (hξ.measurable.comp measurable_snd)
    exact Measurable.ite hset hfun measurable_const
  have hGinf : Measurable fun p : ℝ≥0 × Ω => ⨅ q : ℚ, G q p :=
    Measurable.iInf hG_meas
  have hEq : (fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)) =
      fun p : ℝ≥0 × Ω => ⨅ q : ℚ, G q p := by
    funext p
    rcases p with ⟨t, ω⟩
    dsimp only [G]
    let ι := {q : ℚ // (t : ℝ) < (q : ℝ)}
    have hqnn_eq : ∀ q : ι, (qnn q.1 : ℝ) = (q.1 : ℝ) := by
      intro q
      apply Real.coe_toNNReal
      exact le_of_lt (lt_of_le_of_lt t.coe_nonneg q.2)
    have hIoc_prod : (⋂ q : ι, Set.Ioc 0 (qnn q.1) ×ˢ B) = Set.Ioc 0 t ×ˢ B := by
      ext x
      constructor
      · intro hx
        obtain ⟨q0, hq0⟩ := exists_rat_gt (t : ℝ)
        have hxq0 := Set.mem_iInter.mp hx ⟨q0, hq0⟩
        refine ⟨⟨hxq0.1.1, ?_⟩, hxq0.2⟩
        by_contra hle
        have hlt : (t : ℝ) < (x.1 : ℝ) := by exact_mod_cast lt_of_not_ge hle
        obtain ⟨q, htq, hqx⟩ := exists_rat_btwn hlt
        have hmem := Set.mem_iInter.mp hx ⟨q, htq⟩
        have hqnnq : (qnn q : ℝ) = (q : ℝ) :=
          Real.coe_toNNReal _ (le_of_lt (lt_of_le_of_lt t.coe_nonneg htq))
        have hqx' : (qnn q : ℝ) < (x.1 : ℝ) := by rwa [hqnnq]
        exact not_lt_of_ge hmem.1.2 hqx'
      · rintro ⟨hx1, hx2⟩
        refine Set.mem_iInter.mpr fun q => ?_
        have hqle : t ≤ qnn q.1 := by
          rw [← NNReal.coe_le_coe, hqnn_eq q]
          exact le_of_lt q.2
        exact ⟨⟨hx1.1, hx1.2.trans hqle⟩, hx2⟩
    have hdir : Directed (· ⊇ ·) (fun q : ι => Set.Ioc 0 (qnn q.1) ×ˢ B) := by
      intro q1 q2
      rcases le_total q1.1 q2.1 with hle | hle
      · refine ⟨q1, subset_rfl, ?_⟩
        have hqle : qnn q1.1 ≤ qnn q2.1 := by
          apply NNReal.coe_le_coe.mp
          apply Real.toNNReal_mono
          exact_mod_cast hle
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right hqle) subset_rfl
      · refine ⟨q2, ?_, subset_rfl⟩
        have hqle : qnn q2.1 ≤ qnn q1.1 := by
          apply NNReal.coe_le_coe.mp
          apply Real.toNNReal_mono
          exact_mod_cast hle
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right hqle) subset_rfl
    have h_fin : ∃ q : ι, ξ ω (Set.Ioc 0 (qnn q.1) ×ˢ B) ≠ ∞ := by
      obtain ⟨q0, hq0⟩ := exists_rat_gt (t : ℝ)
      refine ⟨⟨q0, hq0⟩, ?_⟩
      exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded
        ((Metric.isBounded_Ioc 0 (qnn q0)).prod hb) |>.ne
    have hmeasure := hdir.measure_iInter (μ := ξ ω)
      (s := fun q : ι => Set.Ioc 0 (qnn q.1) ×ˢ B)
      (fun q => (measurableSet_Ioc.prod hB).nullMeasurableSet) h_fin
    rw [hIoc_prod] at hmeasure
    have hinf_eq : (⨅ q : ℚ, (if (t : ℝ) < (q : ℝ) then ξ ω (Set.Ioc 0 (qnn q) ×ˢ B) else ⊤)) =
        ⨅ q : ι, ξ ω (Set.Ioc 0 (qnn q.1) ×ˢ B) := by
      apply le_antisymm
      · refine le_iInf fun q => ?_
        simpa [q.2] using iInf_le (fun q : ℚ =>
          (if (t : ℝ) < (q : ℝ) then ξ ω (Set.Ioc 0 (qnn q) ×ˢ B) else ⊤)) q.1
      · refine le_iInf fun q => ?_
        by_cases hq : (t : ℝ) < (q : ℝ)
        · simp only [hq, ite_true]
          exact iInf_le (fun q : ι => ξ ω (Set.Ioc 0 (qnn q.1) ×ˢ B)) ⟨q, hq⟩
        · simp only [hq, ite_false]
          exact le_top
    rw [hinf_eq]
    exact hmeasure
  rw [hEq]
  exact hGinf

/-- The measure `lebesgueNNReal × δ_unit` is finite on bounded sets. -/
private lemma isBoundedlyFinite_lebesgueNNReal_prod_dirac_unit :
    (lebesgueNNReal.prod (Measure.dirac ())).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B _ hB
  have hsub : B ⊆ (Prod.fst '' B) ×ˢ (Prod.snd '' B) := Set.subset_prod
  have hle : (lebesgueNNReal.prod (Measure.dirac ())) B ≤
      (lebesgueNNReal.prod (Measure.dirac ())) ((Prod.fst '' B) ×ˢ (Prod.snd '' B)) :=
    measure_mono hsub
  have hfin_left : lebesgueNNReal (Prod.fst '' B) < ∞ :=
    isBoundedlyFinite_lebesgueNNReal.measure_lt_top_of_isBounded hB.image_fst
  have hfin_right : (Measure.dirac () : Measure Unit) (Prod.snd '' B) < ∞ := measure_lt_top _ _
  refine lt_of_le_of_lt hle ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hfin_left hfin_right

/-- For a constant filtration equal to the ambient σ-field, every marked random measure is
predictable. -/
private lemma isPredictableMeasure_const_of_measurable {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [Bornology S] {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ) :
    IsPredictableMeasure (Filtration.const ℝ≥0 m le_rfl) ξ := by
  intro B hB hb
  let 𝓕 : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  have hjoint : Measurable fun p : ℝ≥0 × Ω => ξ p.2 (Set.Ioc 0 p.1 ×ˢ B) :=
    measurable_markProcess_ennreal_const hξ hB hb
  have hreal : Measurable fun p : ℝ≥0 × Ω => (ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal :=
    ENNReal.measurable_toReal.comp hjoint
  change IsStronglyPredictable 𝓕 (markProcess ξ B)
  rw [IsStronglyPredictable]
  have hfun : Function.uncurry (markProcess ξ B) =
      fun p : ℝ≥0 × Ω => (ξ p.2 (Set.Ioc 0 p.1 ×ˢ B)).toReal := by
    funext p
    rfl
  rw [hfun]
  rw [show 𝓕.predictable = (inferInstance : MeasurableSpace ℝ≥0).prod m from
    predictable_const_eq_prod m]
  exact hreal.stronglyMeasurable

/-- [kallenberg2021], Theorem 15.17, for a general filtration: the compensator of an adapted
`S`-marked point process `ξ` on `(0, ∞)` is almost surely the fixed measure `μ` iff `ξ` is an
extended Poisson process with `E ξ = μ`, whose restriction to `(t, ∞) × S` is independent of `𝓕 t`
for every `t`. This independence cannot be omitted, see
`exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq`. -/
theorem compensator_ae_eq_iff_isExtendedPoissonProcess_and_indep {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (μ : Measure (ℝ≥0 × S)) :
    (∀ᵐ ω ∂P, ξh ω = μ) ↔ IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  constructor
  · intro hμ
    exact isExtendedPoissonProcess_of_compensator_ae_eq h𝓕 hξ hξh hμ
  · rintro ⟨hExt, hbind, hindep⟩
    have hξrm : IsMarkedRandomMeasure ξ := hξh.source
    have hadapted : IsAdaptedMeasure 𝓕 ξ := Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hξh
    have hμbf : μ.IsBoundedlyFinite := by
      have h := (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hExt).1
      rwa [hbind] at h
    have hμ0 : μ ({0} ×ˢ Set.univ) = 0 := by
      have hC : MeasurableSet ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) :=
        measurableSet_singleton 0 |>.prod MeasurableSet.univ
      have hzero : ∀ ω, ξ ω ({0} ×ˢ (Set.univ : Set S)) = 0 := fun ω => hξrm.measure_zero ω
      have hbind0 : P.bind ξ ({0} ×ˢ (Set.univ : Set S)) = 0 := by
        rw [Measure.bind_apply hC hξrm.measurable.aemeasurable]
        simp [hzero]
      rwa [hbind] at hbind0
    have hcomp_const : IsCompensatorMeasure 𝓕 P ξ (fun _ => μ) :=
      isCompensatorMeasure_const hξrm hadapted hμbf hμ0 hbind hindep
    have hlocint : IsLocallyIntegrableMeasure 𝓕 P ξ := fun B hB hb =>
      hasLocallyIntegrableLimit_markProcess_of_bind_isBoundedlyFinite hξrm (by rwa [hbind]) hB hb
    obtain ⟨η, _, huniq⟩ := exists_isCompensatorMeasure_and_unique h𝓕 hξrm hadapted hlocint
    have h1 : ∀ᵐ ω ∂P, ξh ω = η ω := huniq ξh hξh
    have h2 : ∀ᵐ ω ∂P, (fun _ : Ω => μ) ω = η ω := huniq (fun _ => μ) hcomp_const
    filter_upwards [h1, h2] with ω h1ω h2ω
    rw [h1ω, ← h2ω]

/-- [kallenberg2021], before Theorem 15.17: a quasi-left-continuous marked point process `ξ` has the
fixed compensator `μ` iff it is a Poisson process with intensity `μ` whose restriction to
`(t, ∞) × S` is independent of `𝓕 t` for every `t`. -/
theorem compensator_ae_eq_iff_isPoissonProcess_and_indep {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [StandardBorelSpace S] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ξ ξh : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedPointProcess ξ P) (hξh : IsCompensatorMeasure 𝓕 P ξ ξh)
    (hql : IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (ξ ω).fst) (μ : Measure (ℝ≥0 × S)) :
    (∀ᵐ ω ∂P, ξh ω = μ) ↔ IsPoissonProcess ξ μ P ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕 t) P := by
  constructor
  · intro hμ
    obtain ⟨hExt, hbind, hindep⟩ :=
      isExtendedPoissonProcess_of_compensator_ae_eq h𝓕 hξ hξh hμ
    have h0 : ∀ s : ℝ≥0, P.bind ξ ({s} ×ˢ (Set.univ : Set S)) = 0 := by
      intro s
      have hql_const := hql (fun _ => (s : WithTop ℝ≥0))
        (isPredictableTime_const 𝓕 P (s : WithTop ℝ≥0))
      have hfst_eq (ω : Ω) : ((ξ ω).fst {s}) = ξ ω ({s} ×ˢ Set.univ) := by
        rw [Measure.fst_apply (measurableSet_singleton s)]
        congr 1
        ext p
        simp
      have hae : ∀ᵐ ω ∂P, ξ ω ({s} ×ˢ Set.univ) = 0 := by
        filter_upwards [hql_const] with ω hω
        have h0ω := hω s rfl
        rwa [hfst_eq ω] at h0ω
      rw [Measure.bind_apply ((measurableSet_singleton s).prod MeasurableSet.univ)
        hξ.measurable.aemeasurable]
      exact (lintegral_eq_zero_iff ((Measure.measurable_coe
        ((measurableSet_singleton s).prod MeasurableSet.univ)).comp hξ.measurable)).2 hae
    have hrm : IsRandomMeasure ξ P := hExt.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
    have hPois_bind : IsPoissonProcess ξ (P.bind ξ) P :=
      (isExtendedPoissonProcess_iff_isPoissonProcess hrm h0).1 hExt
    rw [hbind] at hPois_bind
    exact ⟨hPois_bind, hindep⟩
  · rintro ⟨hPois, hindep⟩
    have hbind : P.bind ξ = μ := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hPois
    have hμbf : μ.IsBoundedlyFinite :=
      Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hPois hξ.ae_isBoundedlyFinite
    let _ : μ.IsBoundedlyFinite := hμbf
    have hindep_masses : HasIndepMarkedMasses ξ P :=
      hasIndepMarkedMasses_of_isPoissonProcess hPois
    have hExt : IsExtendedPoissonProcess ξ P :=
      (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hξ).1 hindep_masses
    exact (compensator_ae_eq_iff_isExtendedPoissonProcess_and_indep h𝓕 hξ hξh μ).2 ⟨hExt, hbind, hindep⟩

/-- [kallenberg2021], Theorem 15.17, the implication from (ii) to (i) can fail for a general
filtration: there are an extended Poisson process `ξ`, adapted to a right-continuous and complete
filtration, and a compensator of `ξ` which is not almost surely a fixed measure. If all the σ-fields
of the filtration are equal, a Poisson process is its own compensator. -/
theorem exists_isExtendedPoissonProcess_not_exists_compensator_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
      (ξ ξh : Ω → Measure (ℝ≥0 × Unit)), IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsExtendedPoissonProcess ξ P ∧ IsCompensatorMeasure 𝓕 P ξ ξh ∧ ¬ ∃ μ, ∀ᵐ ω ∂P, ξh ω = μ := by
  classical
  let ν : Measure (ℝ≥0 × Unit) := lebesgueNNReal.prod (Measure.dirac ())
  have hνsf : SigmaFinite ν := by
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    dsimp only [ν]
    infer_instance
  have hνbf : ν.IsBoundedlyFinite := isBoundedlyFinite_lebesgueNNReal_prod_dirac_unit
  have hν0 (s : ℝ≥0) : ν ({s} ×ˢ (Set.univ : Set Unit)) = 0 := by
    dsimp only [ν]
    rw [Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
    simp
  obtain ⟨Ω₀, m₀, P₀, η, hP₀, hη⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess ν
  have : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  have : LocalizedSpace (ℝ≥0 × Unit) := inferInstance
  have : StandardBorelSpace (ℝ≥0 × Unit) := inferInstance
  have : ν.IsBoundedlyFinite := hνbf
  let good : Measure (ℝ≥0 × Unit) → Prop :=
    fun μ => μ.IsBoundedlyFinite ∧ μ.IsPointMeasure ∧ μ ({0} ×ˢ (Set.univ : Set Unit)) = 0
  have hgood_meas : MeasurableSet {μ : Measure (ℝ≥0 × Unit) | good μ} := by
    have h1 : MeasurableSet {μ : Measure (ℝ≥0 × Unit) | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
      Kallenberg.Internal.PointProcesses.measurableSet_isBoundedlyFinite_and_isPointMeasure
    have h2 : MeasurableSet {μ : Measure (ℝ≥0 × Unit) | μ ({0} ×ˢ (Set.univ : Set Unit)) = 0} := by
      have hC : MeasurableSet ({0} ×ˢ (Set.univ : Set Unit) : Set (ℝ≥0 × Unit)) :=
        (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
      have h := (Measure.measurable_coe hC) (measurableSet_singleton (0 : ℝ≥0∞))
      convert h using 1
      ext μ
      simp
    convert h1.inter h2 using 1
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, good]
    tauto
  let ξ₀ : Ω₀ → Measure (ℝ≥0 × Unit) := fun ω => if good (η ω) then η ω else 0
  have hξ₀_meas : Measurable ξ₀ := by
    refine Measurable.ite (hgood_meas.preimage hη.measurable) hη.measurable measurable_const
  have hξ₀_good : ∀ ω, good (ξ₀ ω) := by
    intro ω
    dsimp only [ξ₀]
    split_ifs with h
    · exact h
    · refine ⟨?_, Kallenberg.Internal.PointProcesses.isPointMeasure_zero_measure, ?_⟩
      · exact inferInstance
      · simp
  have hpt : IsPointProcess η P₀ := Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hη
  have hηbind : P₀.bind η = ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hη0 : ∀ᵐ ω ∂P₀, η ω ({0} ×ˢ (Set.univ : Set Unit)) = 0 := by
    refine ae_measure_eq_zero_of_bind_eq_zero hη.measurable
      ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ) ?_
    rw [hηbind, hν0 0]
  have hη_good : ∀ᵐ ω ∂P₀, good (η ω) := by
    filter_upwards [hpt.ae_isBoundedlyFinite, hpt.ae_isPointMeasure, hη0] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hξ₀_eq : ξ₀ =ᵐ[P₀] η := by
    filter_upwards [hη_good] with ω hω
    dsimp only [ξ₀]
    rw [ite_eq_left hω]
  have hξ₀_pois : IsPoissonProcess ξ₀ ν P₀ :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hξ₀_meas
      (IdentDistrib.of_ae_eq hξ₀_meas.aemeasurable hξ₀_eq) hη
  have hξ₀_bind : P₀.bind ξ₀ = ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hξ₀_pois
  let Ω := NullMeasurableSpace Ω₀ P₀
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := P₀.completion
  let ξ : Ω → Measure (ℝ≥0 × Unit) := ξ₀
  let 𝓕 : Filtration ℝ≥0 mΩ := Filtration.const ℝ≥0 mΩ le_rfl
  have hξ_meas : Measurable ξ := (hξ₀_meas.nullMeasurable (μ := P₀)).measurable'
  have hPprob : IsProbabilityMeasure P := ⟨by change P₀ Set.univ = 1; simp⟩
  have h𝓕rc : 𝓕.IsRightContinuous := by
    refine ⟨fun i => ?_⟩
    rw [Filtration.rightCont_apply]
    by_cases h : (𝓝[>] i).NeBot
    · rw [ite_eq_left h]
      exact (iInf_le (fun j : ℝ≥0 => ⨅ (_ : j > i), (𝓕 j : MeasurableSpace Ω)) (i + 1)).trans
        (iInf_le (fun _ : i + 1 > i => (𝓕 (i + 1) : MeasurableSpace Ω)) (lt_add_one i))
    · rw [ite_eq_right h]
  have h𝓕comp : 𝓕.IsCompleteFor P :=
    { isComplete := inferInstance
      measurableSet_of_null := fun t A hA => by
        change MeasurableSet A
        exact (inferInstance : P.IsComplete).out A hA }
  have hξrm : IsMarkedRandomMeasure ξ :=
    { measurable := hξ_meas
      measure_zero := fun ω => (hξ₀_good ω).2.2
      isBoundedlyFinite := fun ω => (hξ₀_good ω).1 }
  have hbind_ξ : P.bind ξ = ν := by
    change @Measure.bind (NullMeasurableSpace Ω₀ P₀) (ℝ≥0 × Unit) inferInstance _ P₀.completion
      (fun ω : NullMeasurableSpace Ω₀ P₀ => ξ₀ ω) = ν
    rw [bind_completion_eq_bind hξ₀_meas]
    exact hξ₀_bind
  have hξ_rm_ae : IsRandomMeasure ξ P :=
    { measurable := hξ_meas
      ae_isBoundedlyFinite := ae_of_all _ fun ω => (hξ₀_good ω).1 }
  have hξ_pois_P : IsPoissonProcess ξ ν P :=
    isPoissonProcess_completion (P := P₀) (ξ := ξ₀) hξ₀_pois
  have hξ_ext : IsExtendedPoissonProcess ξ P := by
    refine (isExtendedPoissonProcess_iff_isPoissonProcess hξ_rm_ae ?_).2 ?_
    · intro s
      rw [hbind_ξ, hν0 s]
    · rw [hbind_ξ]
      exact hξ_pois_P
  have hξadapted : IsAdaptedMeasure 𝓕 ξ := by
    intro B hB hb t
    change Measurable (markProcess ξ B t)
    exact ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hξ_meas)
  have hξpred : IsPredictableMeasure 𝓕 ξ :=
    isPredictableMeasure_const_of_measurable (m := mΩ) hξrm
  have hξlocint : IsLocallyIntegrableMeasure 𝓕 P ξ := by
    intro B hB hb
    exact hasLocallyIntegrableLimit_markProcess_of_bind_isBoundedlyFinite hξrm
      (by rw [hbind_ξ]; exact hνbf) hB hb
  have hcomp_self : IsCompensatorMeasure 𝓕 P ξ ξ := by
    refine ⟨hξrm, hξrm, fun B hB hb => ?_⟩
    have hAinc := isIncreasingProcess_markProcess hξrm hξadapted hB hb
    have hAint := hξlocint B hB hb
    have hApred := hξpred B hB hb
    exact Kallenberg.Internal.Compensator.isCompensator_self hAinc hAint hApred
  have hnotconst : ¬ ∃ μ : Measure (ℝ≥0 × Unit), ∀ᵐ ω ∂P, ξ ω = μ := by
    rintro ⟨μ, hμ⟩
    let B0 : Set (ℝ≥0 × Unit) := Set.Ioc (0 : ℝ≥0) 1 ×ˢ Set.univ
    have hB0 : MeasurableSet B0 := measurableSet_Ioc.prod MeasurableSet.univ
    have hB0b : Bornology.IsBounded B0 :=
      (Metric.isBounded_Ioc (0 : ℝ≥0) 1).prod Set.finite_univ.isBounded
    have hνB0 : ν B0 = 1 := by
      dsimp only [ν, B0]
      rw [Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 1]
      simp
    have hlaw := hξ_pois_P.hasLaw_apply B0 hB0 (by rw [hνB0]; exact ENNReal.one_ne_top)
    have hνB0nn : (ν B0).toNNReal = 1 := by
      rw [hνB0]
      exact ENNReal.toNNReal_one
    have hlaw1 : HasLaw (fun ω : Ω => ξ ω B0)
        ((poissonMeasure (1 : ℝ≥0)).map fun n : ℕ => (n : ℝ≥0∞)) P := by
      simpa [hνB0nn] using hlaw
    have hval : P {ω : Ω | ξ ω B0 = 0} = ENNReal.ofReal (Real.exp (-1)) := by
      have h1 := hlaw1.measure_eq (p := fun x : ℝ≥0∞ => x = 0)
        (measurableSet_singleton (0 : ℝ≥0∞))
      rw [h1]
      have hset0 : ({x : ℝ≥0∞ | x = 0} : Set ℝ≥0∞) = {0} := by
        ext x
        simp
      rw [hset0]
      rw [Measure.map_apply (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)))
        (measurableSet_singleton (0 : ℝ≥0∞))]
      have hpre : ((fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' {0}) = {0} := by
        ext n
        simp
      rw [hpre, poissonMeasure_singleton]
      norm_num
    have hE : ∀ᵐ ω ∂P, ξ ω B0 = μ B0 := by
      filter_upwards [hμ] with ω hω
      rw [hω]
    have hAmeas : MeasurableSet {ω : Ω | ξ ω B0 = 0} := by
      have hfun : Measurable fun ω : Ω => ξ ω B0 :=
        (Measure.measurable_coe hB0).comp hξ_meas
      have hset : {ω : Ω | ξ ω B0 = 0} = (fun ω : Ω => ξ ω B0) ⁻¹' {0} := by
        ext ω
        simp
      rw [hset]
      exact hfun (measurableSet_singleton (0 : ℝ≥0∞))
    have hnot0 : ENNReal.ofReal (Real.exp (-1)) ≠ 0 := by
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hnot1 : ENNReal.ofReal (Real.exp (-1)) ≠ 1 := by
      have hlt : ENNReal.ofReal (Real.exp (-1)) < 1 :=
        ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
      exact ne_of_lt hlt
    by_cases hc : μ B0 = 0
    · have hAae : ∀ᵐ ω ∂P, ω ∈ {ω : Ω | ξ ω B0 = 0} := by
        filter_upwards [hE] with ω hω
        simp [hω, hc]
      have hcompl : P {ω : Ω | ξ ω B0 = 0}ᶜ = 0 := by
        simpa [Set.compl_ofPred] using (ae_iff.mp hAae)
      have h1 : P {ω : Ω | ξ ω B0 = 0} = 1 := by
        have h := measure_add_measure_compl (μ := P) hAmeas
        rw [hcompl, measure_univ, add_zero] at h
        exact h
      rw [hval] at h1
      exact hnot1 h1
    · have hAae : ∀ᵐ ω ∂P, ω ∉ {ω : Ω | ξ ω B0 = 0} := by
        filter_upwards [hE] with ω hω
        simp [hω, hc]
      have h0 : P {ω : Ω | ξ ω B0 = 0} = 0 := by
        simpa [Set.compl_ofPred] using (ae_iff.mp hAae)
      rw [hval] at h0
      exact hnot0 h0
  refine ⟨Ω, inferInstance, P, 𝓕, ξ, ξ, hPprob, h𝓕rc, h𝓕comp, hξ_ext, hcomp_self, hnotconst⟩

end Kallenberg.Internal.LevyProcesses
