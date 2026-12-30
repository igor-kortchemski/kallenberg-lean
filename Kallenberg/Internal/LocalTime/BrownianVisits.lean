/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.VisitTypes
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.BrownianLocalTimeMean
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.ErgodicTheory.ConservativeFeller
public import Kallenberg.LocalTime.TanakaFormula
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Kallenberg.Internal.Compensator.InaccessibleTimes
import all Kallenberg.Internal.Compensator.InaccessibleTimes
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral

/-! # Auxiliary results: Brownian regeneration and a small realization

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianMarks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

section Helpers

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The right-continuous `σ`-field at a weakly optional time agrees with the ambient `σ`-field at
the same stopping time. -/
private lemma rightSpace_eq_ambientSpace_of_isStoppingTime {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    let hτ_wo : IsWeaklyOptional 𝓕 τ :=
      Kallenberg.Internal.Martingale.isWeaklyOptional_iff.2 (by
        rw [Filtration.IsRightContinuous.eq]
        exact hτ)
    hτ_wo.rightSpace = hτ.ambientSpace := by
  intro hτ_wo
  rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτ_wo).1]
  let hτ_rc : IsStoppingTime 𝓕.rightCont τ := by
    rw [Filtration.IsRightContinuous.eq]
    exact hτ
  have hproof : (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ_wo) = hτ_rc := proof_irrel _ _
  rw [hproof]
  have hEq_t (t : ℝ≥0) : 𝓕.rightCont t = 𝓕 t :=
    congrFun (congrArg Filtration.seq (Filtration.IsRightContinuous.eq (𝓕 := 𝓕))) t
  ext A
  constructor
  · intro hA
    refine ⟨hA.1, fun t => ?_⟩
    exact hEq_t t ▸ hA.2 t
  · intro hA
    refine ⟨hA.1, fun t => ?_⟩
    exact (hEq_t t).symm ▸ hA.2 t

/-- For a Brownian motion and a stopping time `τ`, on `{τ < ∞, X_τ = 0}` the probability of a
shifted-path event equals the stopping-time event probability times the path-law probability. -/
private lemma pathLaw_mul_eq_of_isStoppingTime {X : Ω → CadlagPath ℝ}
    (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {σ : Ω → ℝ≥0}
    (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) {s : Set Ω}
    (hs : MeasurableSet[hτ.ambientSpace] s) :
    P (s ∩ {ω | τ ω < ⊤ ∧ stoppedValue (fun t ω ↦ (X ω).1 t) τ ω = 0} ∩
        {ω | shiftPath (σ ω) (fun t ↦ (X ω).1 t) ∈ B ∧ τ ω ≠ ⊤}) =
      P (s ∩ {ω | τ ω < ⊤ ∧ stoppedValue (fun t ω ↦ (X ω).1 t) τ ω = 0}) *
        (P.map fun ω t ↦ (X ω).1 t) B := by
  let Xproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  let R : Measure (ℝ≥0 → ℝ) := P.map fun ω t ↦ Xproc t ω
  let D : Set Ω := {ω | τ ω < ⊤ ∧ stoppedValue Xproc τ ω = 0}
  let E : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ Xproc t ω) ∈ B ∧ τ ω ≠ ⊤}
  let hτ_wo : IsWeaklyOptional 𝓕 τ := Kallenberg.Internal.Martingale.isWeaklyOptional_iff.2 (by
    rw [Filtration.IsRightContinuous.eq]
    exact hτ)
  have hright : hτ_wo.rightSpace = hτ.ambientSpace :=
    rightSpace_eq_ambientSpace_of_isStoppingTime hτ
  have hDmeas : MeasurableSet[hτ.ambientSpace] D := by
    have hlt : MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} :=
      Kallenberg.Internal.Compensator.measurableSet_lt_top_ambientSpace hτ
    have hval : Measurable[hτ.ambientSpace] (stoppedValue Xproc τ) :=
      Kallenberg.Internal.Compensator.measurable_stoppedValue_ambientSpace
        hX.hasIndepFutureIncrements.adapted (fun ω => (X ω).2.isRightContinuous) hτ
    exact hlt.inter (hval (measurableSet_singleton (0 : ℝ)))
  let τcan : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
  have hτcan : Measurable τcan := hτ.measurable'.untopD 0
  have hXpath : Measurable X :=
    Measurable.subtype_mk (measurable_pi_iff.2 fun t =>
      (hX.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl)
  let φcan : Ω → (ℝ≥0 → ℝ) := fun ω t => Xproc (τcan ω + t) ω - Xproc (τcan ω) ω
  have hφcan : Measurable φcan := by
    refine measurable_pi_iff.2 fun t => ?_
    have heval : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 p.1 :=
      (Kallenberg.Internal.ErgodicTheory.measurable_eval_and_shift_cadlagPath (S := ℝ)).1
    have h1 : Measurable fun ω => Xproc (τcan ω + t) ω :=
      heval.comp ((hτcan.add_const t).prodMk hXpath)
    have h2 : Measurable fun ω => Xproc (τcan ω) ω :=
      heval.comp (hτcan.prodMk hXpath)
    exact h1.sub h2
  let ψcan : Ω → (ℝ≥0 → ℝ) := fun ω => shiftPath (τcan ω) (fun t ↦ Xproc t ω)
  have hψcan : Measurable ψcan := by
    refine measurable_pi_iff.2 fun t => ?_
    have heval : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 p.1 :=
      (Kallenberg.Internal.ErgodicTheory.measurable_eval_and_shift_cadlagPath (S := ℝ)).1
    exact heval.comp ((hτcan.const_add t).prodMk hXpath)
  have hτlt : MeasurableSet {ω | τ ω < ⊤} :=
    Kallenberg.Internal.Compensator.measurableSet_lt_top_of_isStoppingTime' hτ
  have hEeq : E = {ω | ψcan ω ∈ B ∧ τ ω < ⊤} := by
    ext ω
    by_cases htop : τ ω = ⊤
    · simp [E, htop]
    · have htc : τcan ω = σ ω := by
        calc
          τcan ω = (τ ω).untopD 0 := rfl
          _ = ((σ ω : ℝ≥0) : WithTop ℝ≥0).untopD 0 := by rw [hσ ω htop]
          _ = σ ω := WithTop.untopD_coe 0 (σ ω)
      have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
      simp [E, ψcan, htc, hlt, htop]
  have hEmeas : MeasurableSet E := by
    rw [hEeq]
    exact (hψcan hB).inter hτlt
  have hD_eq : ∀ ω ∈ D, τ ω ≠ ⊤ ∧ Xproc (σ ω) ω = 0 ∧ φcan ω = ψcan ω := by
    intro ω hω
    have hlt : τ ω < ⊤ := hω.1
    have hne : τ ω ≠ ⊤ := ne_of_lt hlt
    have htc : τcan ω = σ ω := by
      calc
        τcan ω = (τ ω).untopD 0 := rfl
        _ = ((σ ω : ℝ≥0) : WithTop ℝ≥0).untopD 0 := by rw [hσ ω hne]
        _ = σ ω := WithTop.untopD_coe 0 (σ ω)
    have hstop : stoppedValue Xproc τ ω = Xproc (τcan ω) ω := by
      have huntop : (τ ω).untopA = (τ ω).untopD 0 := by
        cases hcase : τ ω with
        | top => exact (hne hcase).elim
        | coe r =>
            rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top : (↑r : WithTop ℝ≥0) ≠ ⊤)]
            rfl
      simpa [stoppedValue, τcan] using congrArg (fun x : ℝ≥0 => Xproc x ω) huntop
    have hXτ0 : Xproc (τcan ω) ω = 0 := by
      rw [← hstop]
      exact hω.2
    have hXσ0 : Xproc (σ ω) ω = 0 := by
      simpa [htc] using hXτ0
    have hφψ : φcan ω = ψcan ω := by
      funext t
      simp [φcan, ψcan, shiftPath, htc, hXσ0, add_comm]
    exact ⟨hne, hXσ0, hφψ⟩
  let F0 : Set Ω := s ∩ D
  have hF0_right : MeasurableSet[hτ_wo.rightSpace] F0 := by
    rw [hright]
    exact hs.inter hDmeas
  have hF0_fin : ∀ ω ∈ F0, τ ω ≠ ⊤ := fun ω hω => ne_of_lt hω.2.1
  have hmap := Kallenberg.Internal.LocalTime.map_restrict_increments_eq_real
    hX.isBrownianReal hX.hasIndepFutureIncrements hτ_wo hF0_right hF0_fin
  have hmapB := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ B) hmap
  have hBpre : MeasurableSet (φcan ⁻¹' B) := hφcan hB
  rw [Measure.map_apply hφcan hB, Measure.restrict_apply hBpre] at hmapB
  have hsmul : (P F0 • (P.map fun ω t ↦ Xproc t ω)) B = P F0 * R B := by
    simp [R, Measure.smul_apply]
  rw [hsmul] at hmapB
  have hset : (φcan ⁻¹' B) ∩ F0 = E ∩ F0 := by
    ext ω
    constructor
    · intro hω
      rcases hω with ⟨hφB, hF0⟩
      have hD : ω ∈ D := hF0.2
      obtain ⟨hne, -, hφψ⟩ := hD_eq ω hD
      have hφB' : φcan ω ∈ B := hφB
      refine ⟨?_, hF0⟩
      rw [hEeq]
      refine ⟨?_, hD.1⟩
      rw [← hφψ]
      exact hφB'
    · intro hω
      rcases hω with ⟨hE, hF0⟩
      have hD : ω ∈ D := hF0.2
      obtain ⟨hne, -, hφψ⟩ := hD_eq ω hD
      refine ⟨?_, hF0⟩
      rw [hEeq] at hE
      change φcan ω ∈ B
      rw [hφψ]
      exact hE.1
  have hmain : (P.restrict F0) (φcan ⁻¹' B) = P F0 * R B := by
    rw [Measure.restrict_apply hBpre]
    exact hmapB
  have hres : (P.restrict F0) (φcan ⁻¹' B) = P (s ∩ D ∩ E) := by
    rw [Measure.restrict_apply hBpre, hset]
    congr 1
    ext ω
    simp [F0, D, E, and_assoc, and_left_comm, and_comm]
  rw [hres] at hmain
  simpa [F0, R] using hmain

end Helpers

section CondExp

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Conditional expectation version: on `{τ < ∞, X_τ = 0}`, the conditional probability of a
shifted-path event given `𝓕_τ` is the path-law probability. -/
private lemma condExp_shiftPath_eq_pathLaw {X : Ω → CadlagPath ℝ}
    (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {σ : Ω → ℝ≥0}
    (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {B : Set (ℝ≥0 → ℝ)} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (fun t ω' ↦ (X ω').1 t) (σ ω) ω = 0 →
      (P⟦{ω' | shiftPath (σ ω') (fun t ↦ (X ω').1 t) ∈ B ∧ τ ω' ≠ ⊤} | hτ.ambientSpace⟧) ω =
        (P.map fun ω' t ↦ (X ω').1 t).real B := by
  let Xproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  let R : Measure (ℝ≥0 → ℝ) := P.map fun ω t ↦ Xproc t ω
  let D : Set Ω := {ω | τ ω < ⊤ ∧ stoppedValue Xproc τ ω = 0}
  let E : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ Xproc t ω) ∈ B ∧ τ ω ≠ ⊤}
  have hDmeas_h : MeasurableSet[hτ.ambientSpace] D := by
    have hlt : MeasurableSet[hτ.ambientSpace] {ω | τ ω < ⊤} :=
      Kallenberg.Internal.Compensator.measurableSet_lt_top_ambientSpace hτ
    have hval : Measurable[hτ.ambientSpace] (stoppedValue Xproc τ) :=
      Kallenberg.Internal.Compensator.measurable_stoppedValue_ambientSpace
        hX.hasIndepFutureIncrements.adapted (fun ω => (X ω).2.isRightContinuous) hτ
    exact hlt.inter (hval (measurableSet_singleton (0 : ℝ)))
  have hDm : MeasurableSet D := hDmeas_h.1
  let τcan : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0
  have hτcan : Measurable τcan := hτ.measurable'.untopD 0
  have hXpath : Measurable X :=
    Measurable.subtype_mk (measurable_pi_iff.2 fun t =>
      (hX.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl)
  let ψcan : Ω → (ℝ≥0 → ℝ) := fun ω => shiftPath (τcan ω) (fun t ↦ Xproc t ω)
  have hψcan : Measurable ψcan := by
    refine measurable_pi_iff.2 fun t => ?_
    have heval : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 p.1 :=
      (Kallenberg.Internal.ErgodicTheory.measurable_eval_and_shift_cadlagPath (S := ℝ)).1
    exact heval.comp ((hτcan.const_add t).prodMk hXpath)
  have hτlt : MeasurableSet {ω | τ ω < ⊤} :=
    Kallenberg.Internal.Compensator.measurableSet_lt_top_of_isStoppingTime' hτ
  have hEeq : E = {ω | ψcan ω ∈ B ∧ τ ω < ⊤} := by
    ext ω
    by_cases htop : τ ω = ⊤
    · simp [E, htop]
    · have htc : τcan ω = σ ω := by
        calc
          τcan ω = (τ ω).untopD 0 := rfl
          _ = ((σ ω : ℝ≥0) : WithTop ℝ≥0).untopD 0 := by rw [hσ ω htop]
          _ = σ ω := WithTop.untopD_coe 0 (σ ω)
      have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
      simp [E, ψcan, htc, hlt, htop]
  have hEmeas : MeasurableSet E := by
    rw [hEeq]
    exact (hψcan hB).inter hτlt
  have hDEm : MeasurableSet (D ∩ E) := hDm.inter hEmeas
  let fE : Ω → ℝ := E.indicator (fun _ => (1 : ℝ))
  let fD : Ω → ℝ := (D ∩ E).indicator (fun _ => (1 : ℝ))
  let g : Ω → ℝ := D.indicator (fun _ => R.real B)
  have hfE_int : Integrable fE P := (integrable_const (1 : ℝ)).indicator hEmeas
  have hfD_int : Integrable fD P := (integrable_const (1 : ℝ)).indicator hDEm
  have hg_int : Integrable g P := (integrable_const (R.real B)).indicator hDm
  have hle : hτ.ambientSpace ≤ m := fun _ hA => hA.1
  have hg_cond : g =ᵐ[P] condExp hτ.ambientSpace P fD := by
    refine MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hle hfD_int
      (fun s _ _ => hg_int.integrableOn) ?_ ?_
    · intro s hs _
      have hg_int_eq : ∫ x in s, g x ∂P = P.real (s ∩ D) * R.real B := by
        rw [show (fun x => g x) = D.indicator (fun _ => R.real B) from rfl]
        rw [setIntegral_indicator hDm, setIntegral_const]
        simp [smul_eq_mul]
      have hfD_int_eq : ∫ x in s, fD x ∂P = P.real (s ∩ (D ∩ E)) := by
        rw [show (fun x => fD x) = (D ∩ E).indicator (fun _ => (1 : ℝ)) from rfl]
        rw [setIntegral_indicator hDEm, setIntegral_const]
        simp
      rw [hg_int_eq, hfD_int_eq]
      have hmeasure := pathLaw_mul_eq_of_isStoppingTime hX hτ hσ hB hs
      have hset2 : s ∩ (D ∩ E) = s ∩ D ∩ E := by
        ext x
        simp [and_assoc]
      have hreal : (P (s ∩ D ∩ E)).toReal = (P (s ∩ D)).toReal * (R B).toReal := by
        rw [hmeasure, ENNReal.toReal_mul]
      simpa [Measure.real, hset2] using hreal.symm
    · exact ((measurable_const (a := R.real B)).indicator hDmeas_h).aestronglyMeasurable
  have hcond_ind : condExp hτ.ambientSpace P (D.indicator fE) =ᵐ[P]
      D.indicator (condExp hτ.ambientSpace P fE) :=
    MeasureTheory.condExp_indicator (m := hτ.ambientSpace) hfE_int hDmeas_h
  have hfD_eq : D.indicator fE = fD := by
    simpa [fE, fD] using Set.indicator_indicator D E (fun _ => (1 : ℝ))
  have hg_cond' : g =ᵐ[P] condExp hτ.ambientSpace P (D.indicator fE) := by
    rw [hfD_eq]
    exact hg_cond
  have hfinal_ae : D.indicator (condExp hτ.ambientSpace P fE) =ᵐ[P] g :=
    hcond_ind.symm.trans hg_cond'.symm
  filter_upwards [hfinal_ae] with ω hω hτne hX0
  have hτlt' : τ ω < ⊤ := lt_top_iff_ne_top.mpr hτne
  have huntop : (τ ω).untopA = (τ ω).untopD 0 := by
    cases hcase : τ ω with
    | top => exact (hτne hcase).elim
    | coe r =>
        rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top : (↑r : WithTop ℝ≥0) ≠ ⊤)]
        rfl
  have hstop0 : stoppedValue Xproc τ ω = 0 := by
    have hstopeq : stoppedValue Xproc τ ω = Xproc ((τ ω).untopD 0) ω := by
      simpa [stoppedValue] using congrArg (fun x : ℝ≥0 => Xproc x ω) huntop
    have hτcan_eq : (τ ω).untopD 0 = σ ω := by
      calc
        (τ ω).untopD 0 = ((σ ω : ℝ≥0) : WithTop ℝ≥0).untopD 0 := by rw [hσ ω hτne]
        _ = σ ω := WithTop.untopD_coe 0 (σ ω)
    change Xproc (σ ω) ω = 0 at hX0
    rw [hstopeq, hτcan_eq, hX0]
  have hωD : ω ∈ D := ⟨hτlt', hstop0⟩
  have h1 : D.indicator (condExp hτ.ambientSpace P fE) ω = condExp hτ.ambientSpace P fE ω :=
    Set.indicator_of_mem hωD _
  have h2 : g ω = R.real B := by
    simp [g, Set.indicator_of_mem hωD]
  rw [h1, h2] at hω
  simpa [fE, E, R, Xproc] using hω

end CondExp

/-- There exist a probability space with a complete right-continuous filtration, a
càdlàg-path-valued Brownian motion, and a local time of the Brownian motion at zero. -/
theorem exists_model :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (X : Ω → CadlagPath ℝ) (L : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧
        IsFiltrationBrownianReal 𝓕 P (fun t ω ↦ (X ω).1 t) ∧
        IsSemimartingaleLocalTime 𝓕 P (fun t ω ↦ (X ω).1 t) 0 L := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, _, hBc, hB⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ B t ω 0
  have hWm (t : ℝ≥0) : Measurable (W t) := by
    have hproj : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := by fun_prop
    exact hproj.comp (hBm t)
  have hWcont (ω : Ω) : Continuous fun t : ℝ≥0 ↦ W t ω := by
    have hproj : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 := by fun_prop
    exact hproj.comp (hBc ω)
  have hW : IsBrownianReal W P := hB.isBrownianReal 0
  let Ω' := NullMeasurableSpace Ω P
  let m' : MeasurableSpace Ω' := inferInstance
  let P' : Measure Ω' := P.completion
  have hP' : IsProbabilityMeasure P' :=
    @Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Ω mΩ P hP
  have hWc : @IsBrownianReal Ω' m' W P' :=
    @Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion Ω mΩ P W hW
  let 𝓕 : Filtration ℝ≥0 m' := ((Filtration.induced (m := mΩ) W hWm).completed P)
  have hInd : @IsCompleteInducedFiltration Ω' m' ℝ inferInstance 𝓕 P' W :=
    @Kallenberg.Internal.BrownianCalculus.isCompleteInducedFiltration_completed Ω mΩ P ℝ inferInstance W hWm
  have hFil := @Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration
    Ω' m' P' hP' 𝓕 W hWc hInd
  have hBrand : @IsFiltrationBrownianReal Ω' m' 𝓕 P' W := hFil.2.2
  have hM : @MeasureTheory.IsContinuousLocalMartingale Ω' ℝ m' inferInstance inferInstance inferInstance
      𝓕 P' W :=
    (@Kallenberg.isCovariation_brownian Ω' m' P' 𝓕 hP' W hBrand.isBrownianReal
      hBrand.hasIndepFutureIncrements).1
  have hdec : @IsContinuousSemimartingaleDecomposition Ω' m' 𝓕 P' W W fun _ _ ↦ 0 :=
    @Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self Ω' m' P' 𝓕 W hM
  have hcs : @IsContinuousSemimartingale Ω' m' 𝓕 P' W := ⟨W, fun _ _ ↦ 0, hdec⟩
  have h𝓕rc : 𝓕.IsRightContinuous := hFil.2.1
  obtain ⟨L, hL⟩ :=
    (@Kallenberg.Internal.LocalTime.exists_isSemimartingaleLocalTime_and_unique Ω' m' P' hP' 𝓕 h𝓕rc
      hFil.1 W hcs 0).1
  let X : Ω' → CadlagPath ℝ := fun ω ↦ ⟨fun t ↦ W t ω, (hWcont ω).isCadlag⟩
  refine ⟨Ω', m', P', 𝓕, X, L, hP', hFil.2.1, hFil.1, ?_, ?_⟩
  · exact hBrand
  · exact hL

section Target

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → CadlagPath ℝ}

/-- For a Brownian motion and any version of its local time at zero, the terminal value of the local
time is not almost surely zero. -/
theorem not_ae_terminalValue_eq_zero_of_isSemimartingaleLocalTime
    (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P)
    (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0 := by
  intro hae
  have hpos : 0 < P {ω | 0 < L 1 ω} :=
    Kallenberg.Internal.LocalTime.measure_localTime_pos_of_isBrownianReal h𝓕 hB hB𝓕 hL
  have hnull : P {ω | terminalValue L ω ≠ 0} = 0 := by
    rw [ae_iff] at hae
    simpa using hae
  have hsub : {ω | 0 < L 1 ω} ⊆ {ω | terminalValue L ω ≠ 0} := by
    intro ω hω
    have hle : ENNReal.ofReal (L 1 ω) ≤ terminalValue L ω :=
      le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (L t ω)) 1
    have hposterm : 0 < terminalValue L ω :=
      lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hω) hle
    exact ne_of_gt hposterm
  exact (ne_of_gt hpos) (measure_mono_null hsub hnull)

/-- [kallenberg2021], before Theorem 29.15: Brownian motion satisfies the hypotheses of the
excursion theory at `0`: it starts at `0`, it is regenerative at `0`, and the closure of the set of
its zeros is almost surely perfect. -/
theorem isRegenerativeAt_zero_of_isFiltrationBrownianReal
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsFiltrationBrownianReal 𝓕 P fun t ω ↦ (X ω).1 t) :
    (∀ᵐ ω ∂P, (X ω).1 0 = 0) ∧
      IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 0 (P.map fun ω t ↦ (X ω).1 t) P ∧
        ∀ᵐ ω ∂P, Perfect (closure ((X ω).timesAt 0)) := by
  let Xproc : ℝ≥0 → Ω → ℝ := fun t ω ↦ (X ω).1 t
  let R : Measure (ℝ≥0 → ℝ) := P.map fun ω t ↦ Xproc t ω
  have h0 : ∀ᵐ ω ∂P, Xproc 0 ω = 0 :=
    hX.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hXm : Measurable fun ω : Ω => (fun t : ℝ≥0 ↦ Xproc t ω) :=
    measurable_pi_iff.2 fun t =>
      (hX.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hRprob : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hreg : IsRegenerativeAt Xproc 𝓕 0 R P := by
    refine ⟨hX.hasIndepFutureIncrements.adapted, fun ω => (X ω).2, hRprob, ?_⟩
    intro τ hτ σ B hB hsel
    have h := condExp_shiftPath_eq_pathLaw hX hτ hsel hB
    simpa [R, Xproc] using h
  have hM : IsContinuousLocalMartingale 𝓕 P Xproc :=
    (Kallenberg.isCovariation_brownian hX.isBrownianReal hX.hasIndepFutureIncrements).1
  have hcs : IsContinuousSemimartingale 𝓕 P Xproc :=
    ⟨Xproc, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hM⟩
  obtain ⟨L, hL⟩ := (Kallenberg.Internal.LocalTime.exists_isSemimartingaleLocalTime_and_unique h𝓕 hcs 0).1
  have hLnontriv : ¬ ∀ᵐ ω ∂P, terminalValue L ω = 0 :=
    not_ae_terminalValue_eq_zero_of_isSemimartingaleLocalTime h𝓕 hX.isBrownianReal
      hX.hasIndepFutureIncrements hL
  have hperf := Kallenberg.Internal.LocalTime.ae_perfect_and_isNowhereDense_timesAt h𝓕
    (R := R) (a := 0) (L := L) hreg h0 hL hLnontriv
  refine ⟨?_, ?_, ?_⟩
  · simpa [Xproc] using h0
  · simpa [Xproc, R] using hreg
  · filter_upwards [hperf] with ω hω
    rw [hω.1.closed.closure_eq]
    exact hω.1

end Target

end Kallenberg.Internal.LocalTime
