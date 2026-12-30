/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.CanonicalWeakSolutions
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Conditioning.Basic
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing

/-! # Transfer of a solution to another space, with an extension

Used for the statements of `Kallenberg.StochasticEquations.FunctionalSolutions`.

* `condIndepField_comap_iff_of_identDistrib`: conditional independence of σ-fields pulled back by a
  random element depends only on its law.
* `condIndepField_stopped_of_transfer`: for a copy `(ξ, B', X')` of `(X_0, B, X)`, where `X'` is
  conditionally independent of `𝓗` given `(ξ, B')`, the path of `X'` up to `t` is conditionally
  independent of `𝓗` given `ξ` and the path of `B'` up to `t`.
* `exists_filtration_eq_rightCont_sup_null`: the right-continuous and complete version of a
  filtration, on a complete space.
* `isStandardExtension_of_forall_gt`: a standard extension stays one when it is made
  right-continuous and complete.
* `isFiltrationBrownianVec_comp_of_isStandardExtensionBy`: a standard extension preserves Brownian
  motions.
* `exists_isStandardExtensionBy_isSDESolution`: the transfer of a solution. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-! ### Conditional independence and laws -/

section Law

/-- Conditional independence of σ-fields that are pulled back by a random element `φ` depends only
on the law of `φ`. The condition is `𝓖`. -/
theorem condIndepField_comap_iff_of_identDistrib {Ω Ω' T : Type*} {𝓖 𝓕 𝓗 : MeasurableSpace T} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {mT : MeasurableSpace T} {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {φ : Ω → T} {φ' : Ω' → T} (hφ : Measurable φ) (hφ' : Measurable φ') (h : P.map φ = P'.map φ') (h𝓖 : 𝓖 ≤ mT) (h𝓕 : 𝓕 ≤ mT) (h𝓗 : 𝓗 ≤ mT) :
    CondIndepField (𝓖.comap φ) (𝓕.comap φ) (𝓗.comap φ) P ↔ CondIndepField (𝓖.comap φ') (𝓕.comap φ') (𝓗.comap φ') P' := by
  have hg : @Measurable T (T × T × T) mT (@Prod.instMeasurableSpace _ _ 𝓕 (@Prod.instMeasurableSpace _ _ 𝓖 𝓗)) fun x ↦ (x, x, x) :=
    Measurable.prodMk (measurable_id'' h𝓕) (Measurable.prodMk (measurable_id'' h𝓖) (measurable_id'' h𝓗))
  have hid : IdentDistrib φ φ' P P' := ⟨hφ.aemeasurable, hφ'.aemeasurable, h⟩
  exact @Kallenberg.Internal.Exchangeability.condIndepField_iff_of_identDistrib Ω Ω' m m' P P' _ _ T T T 𝓕 𝓖 𝓗 φ φ φ φ' φ' φ'
    (hφ.mono le_rfl h𝓕) (hφ.mono le_rfl h𝓖) (hφ.mono le_rfl h𝓗) (hφ'.mono le_rfl h𝓕) (hφ'.mono le_rfl h𝓖) (hφ'.mono le_rfl h𝓗)
    (@IdentDistrib.comp _ _ _ _ m m' mT (@Prod.instMeasurableSpace _ _ 𝓕 (@Prod.instMeasurableSpace _ _ 𝓖 𝓗)) _ _ _ _ _ hid hg)

end Law

/-! ### Paths up to a fixed time -/

section Stopped

private lemma measurable_eval_comap {Ω E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] (X : Ω → C(ℝ≥0, E)) {s t : ℝ≥0}
    (hst : s ≤ t) : Measurable[(evalFiltration E t).comap X] fun ω ↦ X ω s := by
  have h : MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance ≤ evalFiltration E t :=
    le_iSup₂ (f := fun r (_ : r ≤ t) ↦ MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x r) inferInstance) s hst
  exact fun A hA ↦ ⟨_, h _ ⟨A, hA, rfl⟩, rfl⟩

private lemma comap_driverFiltration_eq {Ω : Type*} {d r : ℕ} (ξ : Ω → Fin d → ℝ) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (t : ℝ≥0) :
    (driverFiltration d r t).comap (fun ω ↦ (ξ ω, B ω)) =
      MeasurableSpace.comap ξ inferInstance ⊔ (evalFiltration (EuclideanSpace ℝ (Fin r)) t).comap B := by
  change (MeasurableSpace.comap Prod.fst inferInstance ⊔
    MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin r)) t)).comap (fun ω ↦ (ξ ω, B ω)) = _
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  rfl

/-- If `X` is adapted to `𝓕` and `B` is an `𝓕`-Brownian motion, then the path of `X` up to `t` is
conditionally independent of `(X_0, B)` given `X_0` and the path of `B` up to `t`: the increments of
`B` after `t` are independent of `𝓕 t`. -/
theorem condIndepField_stopped_of_adapted {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d r : ℕ}
    {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hX : Adapted 𝓕 fun t ω ↦ X ω t) (t : ℝ≥0) :
    CondIndepField ((driverFiltration d r t).comap fun ω ↦ (X ω 0, B ω)) ((evalFiltration (Fin d → ℝ) t).comap X)
      (MeasurableSpace.comap (fun ω ↦ (X ω 0, B ω)) inferInstance) P := by
  have hBa := hB.hasIndepFutureIncrements.adapted
  have hD : (driverFiltration d r t).comap (fun ω ↦ (X ω 0, B ω)) ≤ 𝓕 t := by
    rw [comap_driverFiltration_eq (fun ω ↦ X ω 0) B t]
    exact sup_le ((hX 0).comap_le.trans (𝓕.mono zero_le)) (comap_evalFiltration_le hBa t)
  have hXt := comap_evalFiltration_le hX t
  let I : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin r) := fun ω u ↦ B ω (t + u) - B ω t
  have h𝓑 : MeasurableSpace.comap I inferInstance ≤ m :=
    (Measurable.of_eval fun u ↦ ((hBa _).mono (𝓕.le _) le_rfl).sub ((hBa _).mono (𝓕.le _) le_rfl)).comap_le
  have h1 : CondIndepField ((driverFiltration d r t).comap fun ω ↦ (X ω 0, B ω)) ((evalFiltration (Fin d → ℝ) t).comap X)
      (MeasurableSpace.comap I inferInstance) P :=
    Kallenberg.Internal.Exchangeability.condIndepField_of_indep_sup (hXt.trans (𝓕.le t)) (hD.trans (𝓕.le t)) h𝓑
      (indep_of_indep_of_le_right (hB.hasIndepFutureIncrements.indep t) (sup_le hD hXt))
  have h2 := (Kallenberg.condIndepField_iff_sup_right (hXt.trans (𝓕.le t)) (hD.trans (𝓕.le t)) h𝓑).1 h1
  refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl ?_ h2
  rw [comap_driverFiltration_eq (fun ω ↦ X ω 0) B t]
  refine Measurable.comap_le ?_
  refine @Measurable.prodMk _ _ _ _ _ (_) _ _ ?_ ?_
  · exact (comap_measurable _).mono (le_sup_left.trans le_sup_left) le_rfl
  · refine measurable_of_measurable_eval fun s ↦ ?_
    rcases le_total s t with hst | hts
    · exact (measurable_eval_comap B hst).mono (le_sup_right.trans le_sup_left) le_rfl
    · have h3 : Measurable[MeasurableSpace.comap I inferInstance] fun ω ↦ B ω (t + (s - t)) - B ω t :=
        (measurable_pi_apply (s - t)).comp (comap_measurable I)
      have h4 : Measurable[(MeasurableSpace.comap (fun ω ↦ X ω 0) inferInstance ⊔
          (evalFiltration (EuclideanSpace ℝ (Fin r)) t).comap B) ⊔ MeasurableSpace.comap I inferInstance]
          fun ω ↦ B ω (t + (s - t)) - B ω t + B ω t :=
        @Measurable.add _ _ _ _ _ (_) _ _ (h3.mono le_sup_right le_rfl)
          ((measurable_eval_comap B (le_refl t)).mono (le_sup_right.trans le_sup_left) le_rfl)
      simpa only [add_tsub_cancel_of_le hts, sub_add_cancel] using h4

/-- Step for [kallenberg2021], Lemma 32.16, the compatibility step. Let `B` be an `𝓕`-Brownian
motion and `X` be adapted to `𝓕`, and let `(ξ, B', X')` have the law of `(X_0, B, X)`, on another
space, where `X'` is conditionally independent of `𝓗` given `(ξ, B')`. Then for every `t` the path
of `X'` up to `t` is conditionally independent of `𝓗` given `ξ` and the path of `B'` up to `t`. -/
theorem condIndepField_stopped_of_transfer {Ω Ω' : Type*} {𝓗 : MeasurableSpace Ω'} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {d r : ℕ} {𝓕 : Filtration ℝ≥0 m}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) {ξ : Ω' → Fin d → ℝ} {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X' : Ω' → C(ℝ≥0, Fin d → ℝ)}
    (hξ : Measurable ξ) (hB' : Measurable B') (hX' : Measurable X')
    (hlaw : P'.map (fun ω ↦ ((ξ ω, B' ω), X' ω)) = P.map fun ω ↦ ((X ω 0, B ω), X ω)) (h𝓗 : 𝓗 ≤ m')
    (hind : CondIndepField (MeasurableSpace.comap (fun ω ↦ (ξ ω, B' ω)) inferInstance) (MeasurableSpace.comap X' inferInstance) 𝓗 P')
    (t : ℝ≥0) :
    CondIndepField ((driverFiltration d r t).comap fun ω ↦ (ξ ω, B' ω)) ((evalFiltration (Fin d → ℝ) t).comap X') 𝓗 P' := by
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hX0 : Measurable fun ω ↦ X ω 0 := (hX 0).mono (𝓕.le 0) le_rfl
  have hφ : Measurable fun ω ↦ ((X ω 0, B ω), X ω) := (hX0.prodMk hBm).prodMk hXm
  have hφ' : Measurable fun ω ↦ ((ξ ω, B' ω), X' ω) := (hξ.prodMk hB').prodMk hX'
  -- the property holds for `(X_0, B)`, on the first space, hence for `(ξ, B')`
  have h1 := condIndepField_stopped_of_adapted hB hX t
  have h2 : CondIndepField ((driverFiltration d r t).comap fun ω ↦ (ξ ω, B' ω)) ((evalFiltration (Fin d → ℝ) t).comap X')
      (MeasurableSpace.comap (fun ω ↦ (ξ ω, B' ω)) inferInstance) P' := by
    have h3 := condIndepField_comap_iff_of_identDistrib hφ' hφ hlaw
      (𝓖 := (driverFiltration d r t).comap Prod.fst) (𝓕 := (evalFiltration (Fin d → ℝ) t).comap Prod.snd)
      (𝓗 := MeasurableSpace.comap Prod.fst inferInstance)
      ((MeasurableSpace.comap_mono ((driverFiltration d r).le t)).trans measurable_fst.comap_le)
      ((MeasurableSpace.comap_mono ((evalFiltration _).le t)).trans measurable_snd.comap_le) measurable_fst.comap_le
    simp only [MeasurableSpace.comap_comp] at h3
    exact h3.2 h1
  -- the chain rule
  have hle : (driverFiltration d r t).comap (fun ω ↦ (ξ ω, B' ω)) ≤ MeasurableSpace.comap (fun ω ↦ (ξ ω, B' ω)) inferInstance :=
    MeasurableSpace.comap_mono ((driverFiltration d r).le t)
  have hm : MeasurableSpace.comap (fun ω ↦ (ξ ω, B' ω)) inferInstance ≤ m' := (hξ.prodMk hB').comap_le
  have hXt : (evalFiltration (Fin d → ℝ) t).comap X' ≤ MeasurableSpace.comap X' inferInstance :=
    MeasurableSpace.comap_mono ((evalFiltration _).le t)
  refine Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl le_sup_right
    ((Kallenberg.condIndepField_sup_iff hm h𝓗 (hle.trans hm) (hXt.trans hX'.comap_le)).2 ⟨h2, ?_⟩)
  rw [sup_eq_right.2 hle]
  exact Kallenberg.Internal.Conditioning.condIndepField_mono hXt le_rfl hind

end Stopped

/-! ### Filtrations -/

section Filtrations

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- On a complete probability space, let `𝓗` be a filtration. The σ-fields generated by `𝓗_{t+}` and
the null sets form a filtration, which is right-continuous and complete. Its events at `t` are those
almost surely equal to an event of all the `𝓗 u`, `u > t`. -/
theorem exists_filtration_eq_rightCont_sup_null (hP : P.IsComplete) (𝓗 : Filtration ℝ≥0 m) :
    ∃ 𝓖 : Filtration ℝ≥0 m, (∀ t, 𝓖 t = 𝓗.rightCont t ⊔ MeasurableSpace.generateFrom {A | P A = 0}) ∧ 𝓖.IsRightContinuous ∧
      𝓖.IsCompleteFor P ∧ ∀ t A, MeasurableSet[𝓖 t] A ↔ ∃ B, (∀ u > t, MeasurableSet[𝓗 u] B) ∧ A =ᵐ[P] B := by
  have hnull : MeasurableSpace.generateFrom {A | P A = 0} ≤ m := MeasurableSpace.generateFrom_le fun A hA ↦ hP.out' A hA
  let 𝓖 : Filtration ℝ≥0 m :=
    { seq := fun t ↦ 𝓗.rightCont t ⊔ MeasurableSpace.generateFrom {A | P A = 0}
      mono' := fun s t hst ↦ sup_le_sup_right (𝓗.rightCont.mono hst) _
      le' := fun t ↦ sup_le (𝓗.rightCont.le t) hnull }
  have hN (t : ℝ≥0) (A : Set Ω) (hA : P A = 0) : MeasurableSet[𝓖 t] A :=
    (le_sup_right : _ ≤ 𝓖 t) A (MeasurableSpace.measurableSet_generateFrom hA)
  have haug (t : ℝ≥0) (A : Set Ω) : MeasurableSet[𝓖 t] A ↔ MeasurableSet[𝓗.augmentation P t] A := by
    constructor
    · have h1 : (𝓖 t : MeasurableSpace Ω) ≤ P.completionWithin (𝓗.rightCont t) (𝓗.rightCont.le t) := by
        refine sup_le (P.le_completionWithin _ (𝓗.rightCont.le t)) (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
        have h2 : A =ᵐ[P] (∅ : Set Ω) := ae_eq_empty.2 hA
        exact ⟨∅, @MeasurableSet.empty _ (𝓗.rightCont t), h2⟩
      exact h1 A
    · rintro ⟨C, hC, hAC⟩
      exact measurableSet_of_ae_eq (P := P) (hN t) ((le_sup_left : _ ≤ 𝓖 t) C hC) hAC
  refine ⟨𝓖, fun _ ↦ rfl, ⟨fun t A hA ↦ ?_⟩, ⟨hP, hN⟩, fun t A ↦ ?_⟩
  · have h1 : MeasurableSet[(𝓗.augmentation P).rightCont t] A := by
      rw [Filtration.rightCont_eq] at hA ⊢
      simp only [MeasurableSpace.measurableSet_iInf] at hA
      exact MeasurableSpace.measurableSet_iInf.2 fun u ↦ MeasurableSpace.measurableSet_iInf.2 fun hu ↦ (haug u A).1 (hA u hu)
    exact (haug t A).2 ((Kallenberg.augmentation_isLeast 𝓗 P).1.1.RC t A h1)
  · exact (haug t A).trans ((Kallenberg.augmentation_eq 𝓗 P t).1 A)

/-- Conditional expectations along a right-continuous filtration: if `∫_B ζ = ∫_B E(ζ | 𝓚 u)` for
all `u > s`, then `∫_B ζ = ∫_B E(ζ | 𝓚 s)`. -/
private theorem setIntegral_condExp_of_forall_gt {𝓚 : Filtration ℝ≥0 m} [h𝓚 : 𝓚.IsRightContinuous]
    {ζ : Ω → ℝ} (hζ : Integrable ζ P) {s : ℝ≥0} {B : Set Ω}
    (h : ∀ u > s, ∫ ω in B, ζ ω ∂P = ∫ ω in B, (P[ζ | 𝓚 u]) ω ∂P) :
    ∫ ω in B, ζ ω ∂P = ∫ ω in B, (P[ζ | 𝓚 s]) ω ∂P := by
  obtain ⟨v, hv, hvs, hv0⟩ := exists_seq_strictAnti_tendsto s
  let 𝓛 : Filtration ℕᵒᵈ m :=
    ⟨fun n ↦ 𝓚 (v (OrderDual.ofDual n)), fun a b hab ↦ 𝓚.mono (hv.antitone hab), fun n ↦ 𝓚.le _⟩
  have hinf : (⨅ n, 𝓛 n : MeasurableSpace Ω) = 𝓚 s := by
    refine le_antisymm ?_ (le_iInf fun n ↦ 𝓚.mono (hvs _).le)
    have h1 : (⨅ u > s, 𝓚 u : MeasurableSpace Ω) ≤ 𝓚 s := by
      rw [← Filtration.rightCont_eq]
      exact h𝓚.RC s
    refine le_trans (le_iInf₂ fun u hu ↦ ?_) h1
    obtain ⟨n, hn⟩ := (hv0.eventually_lt_const hu).exists
    exact (iInf_le (fun n ↦ (𝓛 n : MeasurableSpace Ω)) (OrderDual.toDual n)).trans (𝓚.mono hn.le)
  have hlim := (Kallenberg.tendsto_condExp_atBot 𝓛 hζ).2
  rw [hinf] at hlim
  have h2 : Tendsto (fun n ↦ ∫ ω in B, (P[ζ | 𝓛 n]) ω ∂P) atBot (𝓝 (∫ ω in B, (P[ζ | 𝓚 s]) ω ∂P)) :=
    tendsto_setIntegral_of_L1' _
      (Eventually.of_forall fun n ↦ integrable_condExp) hlim B
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) h2
  exact h _ (hvs _)

/-- Let `𝓗` be a standard extension of the right-continuous filtration `𝓚`, and let `𝓖 ⊇ 𝓚` be a
filtration such that every event of `𝓖 s` is almost surely equal to an event of all the `𝓗 u`,
`u > s`. Then `𝓖` is a standard extension of `𝓚`. -/
theorem isStandardExtension_of_forall_gt {𝓚 𝓗 𝓖 : Filtration ℝ≥0 m} [𝓚.IsRightContinuous] (h : IsStandardExtension 𝓚 𝓗 P)
    (hle : ∀ t, 𝓚 t ≤ 𝓖 t) (h𝓖 : ∀ s A, MeasurableSet[𝓖 s] A → ∃ B, (∀ u > s, MeasurableSet[𝓗 u] B) ∧ A =ᵐ[P] B) :
    IsStandardExtension 𝓚 𝓖 P := by
  refine (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp hle).2 fun ζ hζm hζ s ↦ ?_
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le s) hζ (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_) (stronglyMeasurable_condExp.mono (hle s)).aestronglyMeasurable).symm
  obtain ⟨B, hB, hAB⟩ := h𝓖 s A hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
  refine (setIntegral_condExp_of_forall_gt hζ fun u hu ↦ ?_).symm
  have h1 := (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp h.le).1 h ζ hζm hζ u
  rw [← setIntegral_condExp (𝓗.le u) hζ (hB u hu)]
  exact setIntegral_congr_ae (𝓗.le u _ (hB u hu)) (h1.mono fun ω hω _ ↦ hω)

end Filtrations

/-! ### Brownian motion on a standard extension -/

/-- Used for [kallenberg2021], Lemma 32.16, after [kallenberg2021], Theorem 19.4: a Brownian motion
for a filtration is still one for a standard extension of the filtered space. -/
theorem isFiltrationBrownianVec_comp_of_isStandardExtensionBy {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕 : Filtration ℝ≥0 m} {𝓖 : Filtration ℝ≥0 m'}
    {π : Ω' → Ω} (h : IsStandardExtensionBy 𝓕 P 𝓖 P' π) {r : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin r)}
    (hB : IsFiltrationBrownianVec 𝓕 P B) : IsFiltrationBrownianVec 𝓖 P' fun t ω ↦ B t (π ω) := by
  have hπ := h.measurePreserving
  have hBa := hB.hasIndepFutureIncrements.adapted
  have hBm (t : ℝ≥0) : Measurable (B t) := (hBa t).mono (𝓕.le t) le_rfl
  refine ⟨Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving hπ hBm hB.isBrownianVec, fun t A hA ↦ ?_, fun s ↦ ?_⟩
  · exact h.isStandardExtension.le t _ ⟨_, hBa t hA, rfl⟩
  let I : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin r) := fun ω t ↦ B (s + t) ω - B s ω
  have hIm : Measurable I := Measurable.of_eval fun t ↦ (hBm _).sub (hBm _)
  -- the increments are measurable for `𝓕_∞`
  have hI : Measurable[⨆ t, 𝓕 t] I := by
    refine @Measurable.of_eval _ _ _ (_) _ _ fun t ↦ ?_
    exact ((hBa _).mono (le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) _) le_rfl).sub
      ((hBa _).mono (le_iSup (fun t ↦ (𝓕 t : MeasurableSpace Ω)) _) le_rfl)
  have h𝓝 : MeasurableSpace.comap (fun ω ↦ I (π ω)) inferInstance ≤ m' := (hIm.comp hπ.measurable).comap_le
  have h𝓝' : MeasurableSpace.comap (fun ω ↦ I (π ω)) inferInstance ≤ ⨆ t, 𝓕.comap π hπ.measurable t := by
    have h1 : (⨆ t, 𝓕.comap π hπ.measurable t : MeasurableSpace Ω') = (⨆ t, 𝓕 t : MeasurableSpace Ω).comap π :=
      MeasurableSpace.comap_iSup.symm
    rw [h1]
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, hI hA, rfl⟩
  have hind : Indep (MeasurableSpace.comap (fun ω ↦ I (π ω)) inferInstance) (𝓕.comap π hπ.measurable s) P' := by
    refine (Indep_iff _ _ _).2 ?_
    rintro _ _ ⟨A, hA, rfl⟩ ⟨G, hG, rfl⟩
    have h1 := (Indep_iff _ _ _).1 (hB.hasIndepFutureIncrements.indep s) (I ⁻¹' A) G ⟨A, hA, rfl⟩ hG
    have h2 := hπ.measure_preimage (hIm hA).nullMeasurableSet
    have h3 := hπ.measure_preimage (𝓕.le s G hG).nullMeasurableSet
    have h4 := hπ.measure_preimage ((hIm hA).inter (𝓕.le s G hG)).nullMeasurableSet
    exact h4.trans (h1.trans (congrArg₂ (· * ·) h2.symm h3.symm))
  exact indep_of_indep_of_le_right (Kallenberg.Internal.Exchangeability.indep_sup_of_condIndepField (𝓖.le s)
    ((𝓕.comap π hπ.measurable).le s) h𝓝
    (Kallenberg.Internal.Conditioning.condIndepField_mono le_rfl h𝓝' (h.isStandardExtension.condIndepField s)) hind) le_sup_right

/-! ### The transfer of a solution -/

section Transfer

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
  {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- Step for [kallenberg2021], Lemma 32.16, once the extension is given: on a complete probability
space `Ω''` with a surjective measure preserving map `π` to the space of a basic triple
`(𝓕', B', ξ)`, let `X''` be such that `((ξ, B'), X'')` has the law of `((X_0, B), X)`, where
`(X, B)` solves the equation `(σ, b)`, and such that `X''` is conditionally independent of `𝓕'_∞`
given `(ξ, B')`. Then the filtration induced by `X''` and `𝓕'`, made right-continuous and complete,
is a standard extension of `𝓕'`, and `(X'', B')` solves the equation for it. -/
theorem exists_filtration_of_transfer (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hX : IsSDESolution σ b 𝓕 P B X) {Ω' Ω'' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {𝓕' : Filtration ℝ≥0 m'} {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {ξ : Ω' → Fin d → ℝ} (h' : IsBasicTriple 𝓕' P' B' ξ)
    {m'' : MeasurableSpace Ω''} {P'' : Measure Ω''} [IsProbabilityMeasure P''] (hP'' : P''.IsComplete) {π : Ω'' → Ω'}
    (hπ : MeasurePreserving π P'' P') (hπs : Function.Surjective π) {X'' : Ω'' → C(ℝ≥0, Fin d → ℝ)} (hX'' : Measurable X'')
    (hlaw : P''.map (fun ω ↦ ((ξ (π ω), B' (π ω)), X'' ω)) = P.map fun ω ↦ ((X ω 0, B ω), X ω))
    (hind : CondIndepField (MeasurableSpace.comap (fun ω ↦ (ξ (π ω), B' (π ω))) inferInstance) (MeasurableSpace.comap X'' inferInstance)
      (MeasurableSpace.comap π (⨆ t, 𝓕' t)) P'') :
    ∃ 𝓖 : Filtration ℝ≥0 m'',
      ((∀ᵐ ω ∂P'', X'' ω 0 = ξ (π ω)) ∧ P''.map (fun ω ↦ (X'' ω, B' (π ω))) = P.map fun ω ↦ (X ω, B ω)) ∧
        (∀ t, 𝓖 t = ((evalFiltration (Fin d → ℝ)).comap X'' hX'' ⊔ 𝓕'.comap π hπ.measurable).rightCont t ⊔
          MeasurableSpace.generateFrom {A | P'' A = 0}) ∧
        IsStandardExtensionBy 𝓕' P' 𝓖 P'' π ∧ IsSDESolution σ b 𝓖 P'' (fun ω ↦ B' (π ω)) X'' := by
  have hB := hX.isFiltrationBrownianVec
  have hBt := h'.isFiltrationBrownianVec
  have hBa' : Adapted 𝓕' fun t ω ↦ B' ω t := hBt.hasIndepFutureIncrements.adapted
  have hXa : Adapted 𝓕 fun t ω ↦ X ω t := hX.adapted
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hXa t).mono (𝓕.le t) le_rfl
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hBm' : Measurable fun ω ↦ B' (π ω) :=
    (ContinuousMap.measurable_iff_eval.2 fun t ↦ (hBa' t).mono (𝓕'.le t) le_rfl).comp hπ.measurable
  have hX0 : Measurable fun ω ↦ X ω 0 := (hXa 0).mono (𝓕.le 0) le_rfl
  have hξm : Measurable fun ω ↦ ξ (π ω) := (h'.measurable_initial.mono (𝓕'.le 0) le_rfl).comp hπ.measurable
  have hRC' : 𝓕'.IsRightContinuous := h'.isRightContinuous
  have hφ : Measurable fun ω ↦ ((X ω 0, B ω), X ω) := (hX0.prodMk hBm).prodMk hXm
  have hφ' : Measurable fun ω ↦ ((ξ (π ω), B' (π ω)), X'' ω) := (hξm.prodMk hBm').prodMk hX''
  let 𝓚 : Filtration ℝ≥0 m'' := 𝓕'.comap π hπ.measurable
  let 𝓧 : Filtration ℝ≥0 m'' := (evalFiltration (Fin d → ℝ)).comap X'' hX''
  have h𝓚 : (⨆ t, 𝓚 t : MeasurableSpace Ω'') = MeasurableSpace.comap π (⨆ t, 𝓕' t) := MeasurableSpace.comap_iSup.symm
  have h𝓚le : (⨆ t, 𝓚 t : MeasurableSpace Ω'') ≤ m'' := iSup_le 𝓚.le
  have hRC𝓚 : 𝓚.IsRightContinuous := Kallenberg.Internal.BrownianCalculus.isRightContinuous_comap hπ.measurable hπs
  -- the initial value, and the law of the solution
  have hinit : ∀ᵐ ω ∂P'', X'' ω 0 = ξ (π ω) := by
    have hS : MeasurableSet {y : ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) × C(ℝ≥0, Fin d → ℝ) | y.2 0 = y.1.1} :=
      measurableSet_eq_fun ((measurable_eval 0).comp measurable_snd) (measurable_fst.comp measurable_fst)
    have h1 : ∀ᵐ y ∂P.map (fun ω ↦ ((X ω 0, B ω), X ω)), y.2 0 = y.1.1 :=
      (ae_map_iff hφ.aemeasurable hS).2 (ae_of_all _ fun _ ↦ rfl)
    rw [← hlaw] at h1
    exact (ae_map_iff hφ'.aemeasurable hS).1 h1
  have hpair : P''.map (fun ω ↦ (X'' ω, B' (π ω))) = P.map fun ω ↦ (X ω, B ω) := by
    have hg : Measurable fun y : ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) × C(ℝ≥0, Fin d → ℝ) ↦ (y.2, y.1.2) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have h1 := congrArg (fun μ ↦ μ.map fun y ↦ (y.2, y.1.2)) hlaw
    simp only [Measure.map_map hg hφ', Measure.map_map hg hφ] at h1
    exact h1
  -- the raw filtration is a standard extension
  have hstd : IsStandardExtension 𝓚 (𝓧 ⊔ 𝓚) P'' := by
    refine ⟨fun t ↦ le_sup_right, fun t ↦ ?_⟩
    have hD : (driverFiltration d r t).comap (fun ω ↦ (ξ (π ω), B' (π ω))) ≤ 𝓚 t := by
      rw [comap_driverFiltration_eq (fun ω ↦ ξ (π ω)) (fun ω ↦ B' (π ω)) t]
      refine sup_le ?_ (comap_evalFiltration_le (𝓕 := 𝓚) (X := fun ω ↦ B' (π ω)) (fun s A hA ↦ ⟨_, hBa' s hA, rfl⟩) t)
      rintro _ ⟨A, hA, rfl⟩
      exact ⟨_, 𝓕'.mono zero_le _ (h'.measurable_initial hA), rfl⟩
    have h1 := condIndepField_stopped_of_transfer hB hXa hξm hBm' hX'' hlaw (h𝓚 ▸ h𝓚le) hind t
    rw [← h𝓚] at h1
    have h2 : (𝓚 t ⊔ ⨆ s, 𝓚 s : MeasurableSpace Ω'') = ⨆ s, 𝓚 s := sup_eq_right.2 (le_iSup (fun s ↦ (𝓚 s : MeasurableSpace Ω'')) t)
    rw [← h2] at h1
    have h3 := ((Kallenberg.condIndepField_sup_iff (𝓚.le t) h𝓚le (hD.trans (𝓚.le t)) (𝓧.le t)).1 h1).2
    rw [sup_eq_right.2 hD] at h3
    -- the conditioning field may be added to the past
    have h4 := (Kallenberg.condIndepField_iff_sup_right h𝓚le (𝓚.le t) (𝓧.le t)).1 (Kallenberg.Internal.Conditioning.condIndepField_comm.1 h3)
    rw [sup_comm] at h4
    exact Kallenberg.Internal.Conditioning.condIndepField_comm.1 h4
  obtain ⟨𝓖, h𝓖, hRC𝓖, hc𝓖, hae𝓖⟩ := exists_filtration_eq_rightCont_sup_null hP'' (𝓧 ⊔ 𝓚)
  have hle (t : ℝ≥0) : (𝓧 ⊔ 𝓚) t ≤ 𝓖 t := fun A hA ↦
    (hae𝓖 t A).2 ⟨A, fun u hu ↦ (𝓧 ⊔ 𝓚).mono (le_of_lt hu) A hA, EventuallyEq.rfl⟩
  have hext : IsStandardExtensionBy 𝓕' P' 𝓖 P'' π :=
    ⟨hπ, hπs, hRC𝓖, hc𝓖, isStandardExtension_of_forall_gt hstd (fun t ↦ le_sup_right.trans (hle t)) fun s A hA ↦ (hae𝓖 s A).1 hA⟩
  refine ⟨𝓖, ⟨hinit, hpair⟩, h𝓖, hext, ?_⟩
  exact IsSDESolution.of_map_eq hσ hb hX hRC𝓖 hc𝓖 (isFiltrationBrownianVec_comp_of_isStandardExtensionBy hext hBt)
    (fun t ↦ (measurable_eval_comap X'' (le_refl t)).mono (le_sup_left.trans (hle t)) le_rfl) hpair

/-- [kallenberg2021], Lemma 32.16, with the extension of the probability space that (i) needs: let
`(X, B)` solve the equation `(σ, b)`, and let `(𝓕', B', ξ)` be a basic triple on `Ω'`, such that `ξ`
has the law of `X_0`. On an extension `π : Ω'' → Ω'` of the probability space there is a random
continuous path `X''` such that: (i) `X''` is conditionally independent of `𝓕'_∞` given `(ξ, B')`,
`X''_0 = ξ` almost surely, and `(X'', B')` has the law of `(X, B)`; (ii) the filtration `𝓖` induced
by `X''` and `𝓕'`, made right-continuous and complete, is a standard extension of `𝓕'`; (iii)
`(X'', B')` solves the equation `(σ, b)` for `𝓖`. -/
theorem exists_isStandardExtensionBy_isSDESolution (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hX : IsSDESolution σ b 𝓕 P B X) {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓕' : Filtration ℝ≥0 m'} {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {ξ : Ω' → Fin d → ℝ} (h' : IsBasicTriple 𝓕' P' B' ξ)
    (hξ : P'.map ξ = P.map fun ω ↦ X ω 0) :
    ∃ (Ω'' : Type v) (m'' : MeasurableSpace Ω'') (P'' : Measure Ω'') (π : Ω'' → Ω') (hπ : Measurable π)
      (X'' : Ω'' → C(ℝ≥0, Fin d → ℝ)) (hX'' : Measurable X'') (𝓖 : Filtration ℝ≥0 m''), IsProbabilityMeasure P'' ∧
        (CondIndepField (MeasurableSpace.comap (fun ω ↦ (ξ (π ω), B' (π ω))) inferInstance) (MeasurableSpace.comap X'' inferInstance)
            (MeasurableSpace.comap π (⨆ t, 𝓕' t)) P'' ∧
          (∀ᵐ ω ∂P'', X'' ω 0 = ξ (π ω)) ∧ P''.map (fun ω ↦ (X'' ω, B' (π ω))) = P.map fun ω ↦ (X ω, B ω)) ∧
        ((∀ t, 𝓖 t = ((evalFiltration (Fin d → ℝ)).comap X'' hX'' ⊔ 𝓕'.comap π hπ).rightCont t ⊔
            MeasurableSpace.generateFrom {A | P'' A = 0}) ∧
          IsStandardExtensionBy 𝓕' P' 𝓖 P'' π) ∧
        IsSDESolution σ b 𝓖 P'' (fun ω ↦ B' (π ω)) X'' := by
  have hB := hX.isFiltrationBrownianVec
  have hBt := h'.isFiltrationBrownianVec
  have hXa : Adapted 𝓕 fun t ω ↦ X ω t := hX.adapted
  have hXm : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hXa t).mono (𝓕.le t) le_rfl
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦ (hB.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hBm' : Measurable B' := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hBt.hasIndepFutureIncrements.adapted t).mono (𝓕'.le t) le_rfl
  have hX0 : Measurable fun ω ↦ X ω 0 := (hXa 0).mono (𝓕.le 0) le_rfl
  have hξm : Measurable ξ := h'.measurable_initial.mono (𝓕'.le 0) le_rfl
  have h𝓕' : (⨆ t, 𝓕' t : MeasurableSpace Ω') ≤ m' := iSup_le 𝓕'.le
  have hRC' : 𝓕'.IsRightContinuous := h'.isRightContinuous
  -- the drivers have the same law
  have hdrive : P'.map (fun ω ↦ (ξ ω, B' ω)) = P.map fun ω ↦ (X ω 0, B ω) := by
    rw [map_initial_brownian_eq_prod hBt h'.measurable_initial, map_initial_brownian_eq_prod hB (hXa 0), hξ,
      map_brownian_path_eq hBm' hBt.isBrownianVec hBm hB.isBrownianVec]
  -- the extension, and its completion
  have hSB : StandardBorelSpace C(ℝ≥0, Fin d → ℝ) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  obtain ⟨Ω₀, m₀, P₀, π, X₀, hP₀, hπ₀, hπs, hX₀, hid₀, hind₀⟩ :=
    @Kallenberg.exists_extension_transfer Ω' m' P' _ ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) C(ℝ≥0, Fin d → ℝ) Ω' _ _
      (⨆ t, 𝓕' t) _ Ω m P _ (fun ω ↦ (X ω 0, B ω)) X (hX0.prodMk hBm) hXm (fun ω ↦ (ξ ω, B' ω)) id (hξm.prodMk hBm')
      (measurable_id'' h𝓕') ⟨(hξm.prodMk hBm').aemeasurable, (hX0.prodMk hBm).aemeasurable, hdrive⟩
  have hP : IsProbabilityMeasure P₀.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P₀
  have hm₀ : m₀ ≤ (NullMeasurableSpace.instMeasurableSpace : MeasurableSpace (NullMeasurableSpace Ω₀ P₀)) :=
    fun A hA ↦ MeasurableSet.nullMeasurableSet hA
  have hι : @MeasurePreserving (NullMeasurableSpace Ω₀ P₀) Ω₀ _ m₀ id P₀.completion P₀ :=
    ⟨measurable_id'' hm₀, (Kallenberg.Internal.BrownianCalculus.map_completion_eq P₀ aemeasurable_id).trans Measure.map_id⟩
  have hπ : @MeasurePreserving (NullMeasurableSpace Ω₀ P₀) Ω' _ m' π P₀.completion P' := hπ₀.comp hι
  have hX'' : @Measurable (NullMeasurableSpace Ω₀ P₀) C(ℝ≥0, Fin d → ℝ) _ _ X₀ := hX₀.comp hι.measurable
  have hind : @CondIndepField (NullMeasurableSpace Ω₀ P₀) (MeasurableSpace.comap (fun ω ↦ (ξ (π ω), B' (π ω))) inferInstance)
      (MeasurableSpace.comap X₀ inferInstance) (MeasurableSpace.comap π (⨆ t, 𝓕' t)) _ P₀.completion := by
    have h1 := Kallenberg.Internal.Exchangeability.condIndepField_comap_of_measurePreserving hι
      (((hξm.prodMk hBm').comp hπ₀.measurable).comap_le) hX₀.comap_le
      ((MeasurableSpace.comap_mono h𝓕').trans hπ₀.measurable.comap_le) hind₀
    have h2 (𝓜 : MeasurableSpace Ω₀) : @MeasurableSpace.comap (@NullMeasurableSpace Ω₀ m₀ P₀) Ω₀ id 𝓜 = 𝓜 :=
      @MeasurableSpace.comap_id Ω₀ 𝓜
    rw [h2, h2, h2] at h1
    exact h1
  have hlaw : @Measure.map (NullMeasurableSpace Ω₀ P₀) _ _ _ (fun ω ↦ ((ξ (π ω), B' (π ω)), X₀ ω)) P₀.completion =
      P.map fun ω ↦ ((X ω 0, B ω), X ω) :=
    (Kallenberg.Internal.BrownianCalculus.map_completion_eq P₀ hid₀.aemeasurable_fst).trans hid₀.map_eq
  have hcomplete : P₀.completion.IsComplete := inferInstance
  obtain ⟨𝓖, h0, h1, h2, h3⟩ := exists_filtration_of_transfer hσ hb hX h' hcomplete hπ hπs hX'' hlaw hind
  exact ⟨NullMeasurableSpace Ω₀ P₀, inferInstance, P₀.completion, π, hπ.measurable, X₀, hX'', 𝓖, hP, ⟨hind, h0⟩, ⟨h1, h2⟩, h3⟩

end Transfer

end Kallenberg.Internal.StochasticEquations
