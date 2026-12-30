/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.MarkovProperty
import Kallenberg.Internal.Brownian.BrownianMotion
import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
import Kallenberg.Internal.Brownian.StrongMarkov

/-! # Auxiliary results: The family of Brownian laws

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.BrownianFamilies`.

The laws of Brownian motion in `ℝ^d` and in `ℝ` are treated together, by the notion of a family of
laws on the space of continuous paths that is invariant under translations and has independent
increments after every optional time (`IsTranslationFamily`). Such a family has the strong Markov
property and preserves every translation invariant measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Translations and increments of continuous paths -/

section Paths

variable {E : Type*} [NormedAddCommGroup E]

/-- The path `ω` translated by the vector `y`. -/
def translatePath (y : E) (ω : ContinuousPath E) : ContinuousPath E := ⟨fun t ↦ y + ω.1 t, continuous_const.add ω.2⟩

/-- The increments `t ↦ ω (s + t) - ω s` of the path `ω` after the time `s`. -/
def pathIncrement (s : ℝ≥0) (ω : ContinuousPath E) : ContinuousPath E :=
  ⟨fun t ↦ ω.1 (s + t) - ω.1 s, (ω.2.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- The shifted path is the translate by its initial value of the path of the increments. -/
theorem translatePath_pathIncrement (s : ℝ≥0) (ω : ContinuousPath E) :
    translatePath (ω.1 s) (pathIncrement s ω) = ω.shift s := by
  refine Subtype.ext (funext fun t ↦ ?_)
  change ω.1 s + (ω.1 (s + t) - ω.1 s) = ω.1 (t + s)
  rw [add_sub_cancel, add_comm s t]

/-- Two successive translations of a path. -/
theorem translatePath_translatePath (y z : E) (ω : ContinuousPath E) :
    translatePath y (translatePath z ω) = translatePath (y + z) ω :=
  Subtype.ext (funext fun _ ↦ (add_assoc _ _ _).symm)

/-- The translation by `0` is the identity. -/
theorem translatePath_zero : translatePath (0 : E) = id :=
  funext fun _ ↦ Subtype.ext (funext fun _ ↦ zero_add _)

variable [MeasurableSpace E]

/-- The coordinates are measurable on the space of continuous paths. -/
theorem measurable_continuousPath_eval (t : ℝ≥0) : Measurable fun ω : ContinuousPath E ↦ ω.1 t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

/-- A map into the space of continuous paths is measurable if its coordinates are. -/
theorem measurable_continuousPath_of_eval {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ContinuousPath E}
    (h : ∀ t, Measurable fun ω ↦ (f ω).1 t) : Measurable f :=
  Measurable.subtype_mk (measurable_pi_iff.2 h)

/-- A measure on the space of continuous paths is determined by its image on the product space. -/
theorem map_continuousPath_val_injective :
    Function.Injective fun ρ : Measure (ContinuousPath E) ↦ ρ.map Subtype.val := by
  intro ρ ρ' h
  refine Measure.ext fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h' := congrArg (fun η : Measure (ℝ≥0 → E) ↦ η B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using h'

variable [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- The value of a continuous path at a random time is measurable. -/
theorem measurable_continuousPath_eval_time {σ : ContinuousPath E → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω : ContinuousPath E ↦ ω.1 (σ ω) := by
  have h : Measurable (Function.uncurry fun (t : ℝ≥0) (ω : ContinuousPath E) ↦ ω.1 t) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ω.2) measurable_continuousPath_eval
  exact h.comp (hσ.prodMk measurable_id)

/-- The translated path is a measurable function of the vector and the path. -/
theorem measurable_translatePath_uncurry : Measurable fun p : E × ContinuousPath E ↦ translatePath p.1 p.2 :=
  measurable_continuousPath_of_eval fun t ↦ measurable_fst.add ((measurable_continuousPath_eval t).comp measurable_snd)

/-- The translation by a vector is measurable on the space of continuous paths. -/
theorem measurable_translatePath (y : E) : Measurable (translatePath y) :=
  measurable_translatePath_uncurry.comp measurable_prodMk_left

/-- The path of the increments after a random time is measurable. -/
theorem measurable_pathIncrement {σ : ContinuousPath E → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω : ContinuousPath E ↦ pathIncrement (σ ω) ω :=
  measurable_continuousPath_of_eval fun t ↦
    (measurable_continuousPath_eval_time (hσ.add_const t)).sub (measurable_continuousPath_eval_time hσ)

omit [SecondCountableTopology E] in
/-- The path shifted by a random time is measurable. -/
theorem measurable_continuousPath_shift {σ : ContinuousPath E → ℝ≥0} (hσ : Measurable σ) :
    Measurable fun ω : ContinuousPath E ↦ ω.shift (σ ω) :=
  measurable_continuousPath_of_eval fun t ↦ measurable_continuousPath_eval_time (hσ.const_add t)

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The coordinates are adapted to the right-continuous filtration of the space of continuous paths.
-/
theorem adapted_pathRightCont : Adapted (Filtration.pathRightCont (S := E) Continuous) fun t ω ↦ ω.1 t := by
  intro t
  refine Measurable.mono ?_ (Filtration.le_rightCont (𝓕 := Filtration.induced
    (fun (t : ℝ≥0) (ω : ContinuousPath E) ↦ ω.1 t) measurable_continuousPath_eval) t) le_rfl
  exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)

/-- The value of the path at an optional time `τ`, with the time `0` where `τ = ∞`, is
`𝓕_τ`-measurable. -/
theorem measurable_ambientSpace_continuousPath_eval {τ : ContinuousPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    Measurable[hτ.ambientSpace] fun ω : ContinuousPath E ↦ ω.1 ((τ ω).untopD 0) := by
  have hT : MeasurableSet[hτ.ambientSpace] {ω | τ ω = ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤)
  have h0 : StronglyAdapted (Filtration.pathRightCont (S := E) Continuous) fun t (ω : ContinuousPath E) ↦ ω.1 t :=
    fun t ↦ (adapted_pathRightCont t).stronglyMeasurable
  have h1 : Measurable[hτ.ambientSpace] (stoppedValue (fun t (ω : ContinuousPath E) ↦ ω.1 t) τ) :=
    (measurable_stoppedValue (h0.isStronglyProgressive_of_continuous fun ω ↦ ω.2) hτ).mono
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hτ) le_rfl
  have h2 : Measurable[hτ.ambientSpace] fun ω : ContinuousPath E ↦ ω.1 0 := by
    refine fun B hB ↦ ⟨measurable_continuousPath_eval 0 hB, fun t ↦ ?_⟩
    exact ((Filtration.pathRightCont Continuous).mono zero_le _ (adapted_pathRightCont 0 hB)).inter (hτ t)
  classical
  have h3 : (fun ω : ContinuousPath E ↦ ω.1 ((τ ω).untopD 0)) =
      {ω | τ ω = ⊤}.piecewise (fun ω ↦ ω.1 0) (stoppedValue (fun t (ω : ContinuousPath E) ↦ ω.1 t) τ) := by
    funext ω
    by_cases h : τ ω = ⊤
    · rw [Set.piecewise_eq_of_mem {ω | τ ω = ⊤} _ _ h, h, WithTop.untopD_top]
    · rw [Set.piecewise_eq_of_notMem {ω | τ ω = ⊤} _ _ h, stoppedValue]
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
      rw [← hr]
      rfl
  rw [h3]
  exact Measurable.piecewise hT h2 h1

end Paths

/-! ### Translation invariant families of laws with independent increments -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The kernel `Q`, `x ↦ P_x`, from `E` to the space of continuous paths is translation invariant
with independent increments: `P_x` is a probability measure, the image of `P_0` by the translation
by `x`; the path starts at `x`; and after an optional time `τ` for the right-continuous filtration,
on `{τ < ∞}`, the increments of the path are independent of `𝓕_τ` with law `P_0`. The families of
the laws of Brownian motion are of this type; see `isTranslationFamily_of_isBrownianFamily` and
`isTranslationFamily_of_isRealBrownianFamily`. -/
structure IsTranslationFamily (Q : Kernel E (ContinuousPath E)) : Prop where
  isMarkovKernel : IsMarkovKernel Q
  eq_map_zero : ∀ x, Q x = (Q 0).map (translatePath x)
  ae_eval_zero : ∀ x, ∀ᵐ ω ∂Q x, ω.1 0 = x
  map_restrict_pathIncrement : ∀ (x : E) (τ : ContinuousPath E → WithTop ℝ≥0)
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (F : Set (ContinuousPath E)), MeasurableSet[hτ.ambientSpace] F →
      (∀ ω ∈ F, τ ω ≠ ⊤) → ((Q x).restrict F).map (fun ω ↦ pathIncrement ((τ ω).untopD 0) ω) = Q x F • Q 0

variable [BorelSpace E] [SecondCountableTopology E] {Q : Kernel E (ContinuousPath E)}

/-- The law `P_y` is the image of `P_x` by the translation by `y - x`. -/
theorem IsTranslationFamily.eq_map_translatePath (hQ : IsTranslationFamily Q) (x y : E) :
    Q y = (Q x).map (translatePath (y - x)) := by
  rw [hQ.eq_map_zero x, hQ.eq_map_zero y, Measure.map_map (measurable_translatePath _) (measurable_translatePath _)]
  congr 1
  funext ω
  rw [Function.comp_apply, translatePath_translatePath, sub_add_cancel]

/-- The expectation under `P_x` in terms of `P_0`. -/
theorem IsTranslationFamily.lintegral_eq (hQ : IsTranslationFamily Q) (x : E) {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ ω, ξ ω ∂Q x = ∫⁻ ω, ξ (translatePath x ω) ∂Q 0 := by
  rw [hQ.eq_map_zero x, lintegral_map hξ (measurable_translatePath x)]

/-- The strong Markov property, in integral form: for an optional time `τ` for the right-continuous
filtration, an event `F` of `𝓕_τ` where `τ` is finite, and a measurable `ξ ≥ 0`,
`E_x (ξ ∘ θ_τ ; F) = E_x (E_{X_τ} ξ ; F)`. -/
theorem IsTranslationFamily.setLIntegral_shift (hQ : IsTranslationFamily Q) (x : E) {τ : ContinuousPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath E)} (hF : MeasurableSet[hτ.ambientSpace] F)
    (hFt : ∀ ω ∈ F, τ ω ≠ ⊤) {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ ω in F, ξ (ω.shift ((τ ω).untopD 0)) ∂Q x = ∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x := by
  have := hQ.isMarkovKernel
  have hσ : Measurable fun ω ↦ (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hV := measurable_ambientSpace_continuousPath_eval hτ
  have hVm := measurable_continuousPath_eval_time hσ
  have hΔ := measurable_pathIncrement hσ
  have hj : (((Q x).restrict F).map fun ω ↦ ω.1 ((τ ω).untopD 0)).prod (Q 0) =
      ((Q x).restrict F).map fun ω ↦ (ω.1 ((τ ω).untopD 0), pathIncrement ((τ ω).untopD 0) ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    have h1 := congrArg (fun ν : Measure (ContinuousPath E) ↦ ν b) (hQ.map_restrict_pathIncrement x τ hτ _
      (MeasurableSet.inter (hV ha) hF) fun ω hω ↦ hFt ω hω.2)
    simp only [Measure.map_apply hΔ hb, Measure.restrict_apply (hΔ hb), Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply (hVm.prodMk hΔ) (ha.prod hb), Measure.map_apply hVm ha, Measure.restrict_apply (hVm ha), ← h1,
      Measure.restrict_apply ((hVm.prodMk hΔ) (ha.prod hb))]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hξ' : Measurable fun p : E × ContinuousPath E ↦ ξ (translatePath p.1 p.2) := hξ.comp measurable_translatePath_uncurry
  calc
    ∫⁻ ω in F, ξ (ω.shift ((τ ω).untopD 0)) ∂Q x =
        ∫⁻ ω in F, ξ (translatePath (ω.1 ((τ ω).untopD 0)) (pathIncrement ((τ ω).untopD 0) ω)) ∂Q x := by
      simp only [translatePath_pathIncrement]
    _ = ∫⁻ p, ξ (translatePath p.1 p.2) ∂((((Q x).restrict F).map fun ω ↦ ω.1 ((τ ω).untopD 0)).prod (Q 0)) := by
      rw [hj, lintegral_map hξ' (hVm.prodMk hΔ)]
    _ = ∫⁻ y, ∫⁻ ω', ξ ω' ∂Q y ∂((Q x).restrict F).map fun ω ↦ ω.1 ((τ ω).untopD 0) := by
      rw [lintegral_prod _ hξ'.aemeasurable]
      exact lintegral_congr fun y ↦ (hQ.lintegral_eq y hξ).symm
    _ = _ := lintegral_map hξ.lintegral_kernel hVm

/-- The strong Markov property: for an optional time `τ` for the right-continuous filtration and a
measurable `ξ ≥ 0`, `E_x (ξ ∘ θ_τ | 𝓕_τ) = E_{X_τ} ξ` almost surely on `{τ < ∞}`. -/
theorem IsTranslationFamily.condLExp_shift (hQ : IsTranslationFamily Q) (x : E) {τ : ContinuousPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) :
    ∀ᵐ ω ∂Q x, τ ω ≠ ⊤ → ((Q x)⁻[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (ω.shift ((τ ω).untopD 0)) | hτ.ambientSpace]) ω =
      ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0)) := by
  have := hQ.isMarkovKernel
  have hle : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (ContinuousPath E)) := fun _ h ↦ h.1
  have hT : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} :=
    Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
  have hY : Measurable[hτ.ambientSpace] ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ ∫⁻ ω', ξ ω' ∂Q (ω.1 ((τ ω).untopD 0))) :=
    (hξ.lintegral_kernel.comp (measurable_ambientSpace_continuousPath_eval hτ)).indicator hT
  have h := ae_eq_condLExp (hm := hle) (Q x) ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (ω.shift ((τ ω).untopD 0))) hY fun F hF ↦ by
    rw [setLIntegral_indicator (hle _ hT), setLIntegral_indicator (hle _ hT)]
    exact (hQ.setLIntegral_shift x hτ (MeasurableSet.inter hT hF) (fun ω hω ↦ hω.1) hξ).symm
  filter_upwards [h] with ω hω hne
  rw [← hω, Set.indicator_of_mem (show ω ∈ {ω | τ ω ≠ ⊤} from hne)]

/-- The Markov property at a fixed time, in integral form: `E_x (ξ ∘ θ_t ; F) = E_x (E_{X_t} ξ ; F)`
for an event `F` of `𝓕_{t+}`. -/
theorem IsTranslationFamily.setLIntegral_shift_const (hQ : IsTranslationFamily Q) (x : E) (t : ℝ≥0) {F : Set (ContinuousPath E)}
    (hF : MeasurableSet[Filtration.pathRightCont Continuous t] F) {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ ω in F, ξ (ω.shift t) ∂Q x = ∫⁻ ω in F, ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
  obtain ⟨hτ, h⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.pathRightCont (S := E) Continuous) t
  exact hQ.setLIntegral_shift x hτ (h ▸ hF) (fun _ _ ↦ WithTop.coe_ne_top) hξ

/-- The Markov property at a fixed time, for expectations: `E_x (ξ ∘ θ_t) = E_x (E_{X_t} ξ)`. -/
theorem IsTranslationFamily.lintegral_shift (hQ : IsTranslationFamily Q) (x : E) (t : ℝ≥0) {ξ : ContinuousPath E → ℝ≥0∞}
    (hξ : Measurable ξ) : ∫⁻ ω, ξ (ω.shift t) ∂Q x = ∫⁻ ω, ∫⁻ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
  simpa only [Measure.restrict_univ] using hQ.setLIntegral_shift_const x t MeasurableSet.univ hξ

/-- A translation invariant family with independent increments is a Markov family for the
right-continuous filtration. -/
theorem IsTranslationFamily.isMarkovFamily (hQ : IsTranslationFamily Q) :
    IsMarkovFamily (fun t ω ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q where
  isMarkovKernel := hQ.isMarkovKernel
  adapted := adapted_pathRightCont
  measurable_shift t := measurable_continuousPath_shift measurable_const
  shift_shift s t ω := Subtype.ext (funext fun r ↦ congrArg ω.1 (add_assoc r s t))
  eval_shift _ _ _ := rfl
  ae_eval_zero := hQ.ae_eval_zero
  condProb_shift x t := by
    have := hQ.isMarkovKernel
    refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict ((Filtration.pathRightCont Continuous).le t)
      (adapted_pathRightCont t) (measurable_continuousPath_shift measurable_const) Q).2 fun F hF ↦ Measure.ext fun B hB ↦ ?_
    have hs : Measurable (ContinuousPath.shift t : ContinuousPath E → _) := measurable_continuousPath_shift measurable_const
    have h := hQ.setLIntegral_shift_const x t hF (measurable_one.indicator hB)
    simp only [lintegral_indicator_one hB] at h
    rw [Measure.map_apply hs hB, Measure.bind_apply hB Q.aemeasurable,
      lintegral_map (Q.measurable_coe hB) (measurable_continuousPath_eval t), ← h]
    exact (lintegral_indicator_one (hs hB)).symm

/-- Every translation invariant measure `μ` on `E`, such as Lebesgue measure, is invariant under a
translation invariant family with independent increments: `∫ E_x (ξ ∘ θ_s) μ(dx) = ∫ E_x ξ μ(dx)`
for a measurable `ξ ≥ 0`. -/
theorem IsTranslationFamily.lintegral_lintegral_shift (hQ : IsTranslationFamily Q) (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    (s : ℝ≥0) {ξ : ContinuousPath E → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ ω, ξ (ω.shift s) ∂Q x ∂μ = ∫⁻ x, ∫⁻ ω, ξ ω ∂Q x ∂μ := by
  have := hQ.isMarkovKernel
  have hG : Measurable fun y ↦ ∫⁻ ω, ξ ω ∂Q y := hξ.lintegral_kernel
  have h1 (x : E) : ∫⁻ ω, ξ (ω.shift s) ∂Q x = ∫⁻ ω, ∫⁻ ω', ξ ω' ∂Q (x + ω.1 s) ∂Q 0 := by
    rw [hQ.lintegral_shift x s hξ]
    exact hQ.lintegral_eq x (hG.comp (measurable_continuousPath_eval s))
  simp only [h1]
  rw [lintegral_lintegral_swap]
  · simp only [lintegral_add_right_eq_self (μ := μ) (fun y ↦ ∫⁻ ω, ξ ω ∂Q y), lintegral_const, measure_univ, mul_one]
  · exact (hG.comp (measurable_fst.add ((measurable_continuousPath_eval s).comp measurable_snd))).aemeasurable

end Family

/-! ### The laws of Brownian motion -/

section Laws

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}

/-- The isometry of `ℝ` onto the Euclidean space of dimension `1`. -/
private def toLine (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ x

private lemma measurable_toLine : Measurable toLine := by
  unfold toLine
  fun_prop

private lemma toLine_sub (x y : ℝ) : toLine x - toLine y = toLine (x - y) := rfl

/-- A real Brownian motion, seen in the Euclidean space of dimension `1`. -/
private lemma isBrownianVec_toLine {B : ℝ≥0 → Ω → ℝ} [IsProbabilityMeasure P] (hB : IsBrownianReal B P) :
    IsBrownianVec (fun t ω ↦ toLine (B t ω)) P :=
  ⟨fun _ ↦ hB, iIndepFun.of_subsingleton⟩

/-- The map from the paths in the line to the real paths. -/
private def linePath (y : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) : ℝ := y t 0

private lemma measurable_linePath : Measurable linePath :=
  measurable_pi_iff.2 fun t ↦
    (show Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 by fun_prop).comp (measurable_pi_apply t)

/-- All real Brownian motions have the same law on the path space. -/
theorem map_path_eq_of_isBrownianReal [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianReal B P) (hBm' : ∀ t, Measurable (B' t)) (hB' : IsBrownianReal B' P') :
    P'.map (fun ω t ↦ B' t ω) = P.map fun ω t ↦ B t ω := by
  have h := congrArg (Measure.map linePath) (Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec
    (fun t ↦ measurable_toLine.comp (hBm t)) (isBrownianVec_toLine hB) (fun t ↦ measurable_toLine.comp (hBm' t))
    (isBrownianVec_toLine hB'))
  rwa [Measure.map_map measurable_linePath (measurable_pi_iff.2 fun t ↦ measurable_toLine.comp (hBm' t)),
    Measure.map_map measurable_linePath (measurable_pi_iff.2 fun t ↦ measurable_toLine.comp (hBm t))] at h

/-- For a real `𝓕`-Brownian motion and an `𝓕⁺`-optional time `τ`, on an event `F` of `𝓕⁺_τ` where
`τ` is finite, the law of the increments after `τ` is `P(F)` times the law of the Brownian motion.
-/
theorem map_restrict_increments_eq_real [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) {F : Set Ω}
    (hF : MeasurableSet[hτ.rightSpace] F) (hFt : ∀ ω ∈ F, τ ω ≠ ⊤) :
    (P.restrict F).map (fun ω (t : ℝ≥0) ↦ B ((τ ω).untopD 0 + t) ω - B ((τ ω).untopD 0) ω) = P F • P.map fun ω t ↦ B t ω := by
  have hBm (t : ℝ≥0) : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hlift : Measurable fun (y : ℝ≥0 → ℝ) t ↦ toLine (y t) :=
    measurable_pi_iff.2 fun t ↦ measurable_toLine.comp (measurable_pi_apply t)
  have hF' : HasIndepFutureIncrements (fun t ω ↦ toLine (B t ω)) 𝓕 P := by
    refine ⟨fun t ↦ measurable_toLine.comp (hB𝓕.adapted t), fun s ↦ indep_of_indep_of_le_left (hB𝓕.indep s) ?_⟩
    have e : (fun ω (t : ℝ≥0) ↦ toLine (B (s + t) ω) - toLine (B s ω)) =
        (fun (y : ℝ≥0 → ℝ) t ↦ toLine (y t)) ∘ fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω := rfl
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hlift.comap_le
  have h := congrArg (Measure.map linePath) (Kallenberg.Internal.Brownian.map_restrict_increments_eq (isBrownianVec_toLine hB) hF' hτ hF hFt)
  have hσ : Measurable fun ω ↦ (τ ω).untopD 0 := (Kallenberg.Internal.Martingale.isWeaklyOptional_iff.1 hτ).measurable'.untopD 0
  have hae : AEMeasurable (fun ω (t : ℝ≥0) ↦ toLine (B ((τ ω).untopD 0 + t) ω) - toLine (B ((τ ω).untopD 0) ω)) P := by
    have h1 := Kallenberg.Internal.Brownian.aemeasurable_shiftPath_of_ae_continuous hBm hB.cont hσ
    have h2 : Measurable fun (y : ℝ≥0 → ℝ) t ↦ toLine (y t - y 0) :=
      measurable_pi_iff.2 fun t ↦ measurable_toLine.comp ((measurable_pi_apply t).sub (measurable_pi_apply 0))
    convert h2.comp_aemeasurable h1 using 1
    funext ω t
    simp only [Function.comp_apply, shiftPath, zero_add, add_comm t, toLine_sub]
  have hpath : Measurable fun ω (t : ℝ≥0) ↦ toLine (B t ω) := hlift.comp (measurable_pi_iff.2 hBm)
  rw [AEMeasurable.map_map_of_aemeasurable measurable_linePath.aemeasurable hae.restrict,
    Measure.map_smul _ measurable_linePath.aemeasurable, Measure.map_map measurable_linePath hpath] at h
  exact h

/-- A real process on the image space is a Brownian motion if its composition with the map is. -/
private lemma isBrownianReal_map {g : Ω → Ω'} (hg : Measurable g) {W : ℝ≥0 → Ω' → ℝ} (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous fun t ↦ W t ω) (h : IsBrownianReal (fun t ω ↦ W t (g ω)) P) : IsBrownianReal W (P.map g) where
  hasLaw I := by
    have hI : Measurable fun ω ↦ I.restrict fun t ↦ W t ω :=
      (Finset.measurable_restrict I).comp (measurable_pi_iff.2 hWm)
    refine ⟨hI.aemeasurable, ?_⟩
    rw [Measure.map_map hI hg]
    exact (h.hasLaw I).map_eq
  cont := ae_of_all _ hWc

/-- A process in `ℝ^d` on the image space is a Brownian motion if its composition with the map is.
-/
private lemma isBrownianVec_map {ι : Type*} [Fintype ι] {g : Ω → Ω'} (hg : Measurable g) {W : ℝ≥0 → Ω' → EuclideanSpace ℝ ι}
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t ↦ W t ω) (h : IsBrownianVec (fun t ω ↦ W t (g ω)) P) :
    IsBrownianVec W (P.map g) where
  isBrownianReal i := isBrownianReal_map hg (fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hWm t))
    (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hWc ω)) (h.isBrownianReal i)
  iIndepFun := by
    have hm (i : ι) : Measurable fun e (t : ℝ≥0) ↦ W t e i :=
      measurable_pi_iff.2 fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hWm t)
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets ↦ ?_
    have h' := iIndepFun_iff_measure_inter_preimage_eq_mul.1 h.iIndepFun S hsets
    rw [Measure.map_apply hg (Finset.measurableSet_biInter S fun i hi ↦ hm i (hsets i hi))]
    have hpre : g ⁻¹' (⋂ i ∈ S, (fun e (t : ℝ≥0) ↦ W t e i) ⁻¹' sets i) =
        ⋂ i ∈ S, (fun ω (t : ℝ≥0) ↦ W t (g ω) i) ⁻¹' sets i := by
      simp only [Set.preimage_iInter]
      rfl
    rw [hpre, h']
    exact Finset.prod_congr rfl fun i hi ↦ (Measure.map_apply hg (hm i (hsets i hi))).symm

/-- A product of measures on `ℝ` that are absolutely continuous is absolutely continuous. -/
private lemma pi_absolutelyContinuous_pi {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≪ ν) (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦ μ) ≪ Measure.pi fun _ : Fin d ↦ ν := by
  induction d with
  | zero => rw [Measure.pi_of_empty (fun _ ↦ μ) 0, Measure.pi_of_empty (fun _ ↦ ν) 0]
  | succ n ih =>
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm.map_eq,
      ← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm.map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

/-- The law of a Brownian motion in `ℝ^d` at a time `h > 0` is absolutely continuous. For `d = 0`
the volume is a Dirac measure. -/
theorem map_absolutelyContinuous_volume_of_isBrownianVec {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    {h : ℝ≥0} (hh : 0 < h) : P.map (B h) ≪ volume := by
  rw [(Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB h).map_eq, ← (Kallenberg.Internal.Brownian.hasLaw_toLp_pi_gaussianReal h).map_eq,
    ← (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  exact (pi_absolutelyContinuous_pi (gaussianReal_absolutelyContinuous 0 hh.ne') d).map (PiLp.volume_preserving_toLp (Fin d)).measurable

end Laws

/-! ### Brownian families are translation invariant with independent increments -/

section Brownian

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {Q : Kernel E (ContinuousPath E)}

omit [SecondCountableTopology E] in
/-- The process `X - x` of the coordinates minus a constant has increments independent of the
filtration of the coordinates, if this holds for its own filtration. -/
private lemma hasIndepFutureIncrements_coordinates {P : Measure (ContinuousPath E)} {x : E}
    (h : HasIndepFutureIncrements (fun t (ω : ContinuousPath E) ↦ ω.1 t - x)
      (Filtration.induced _ fun t ↦ (measurable_continuousPath_eval t).sub_const x) P) :
    HasIndepFutureIncrements (fun t (ω : ContinuousPath E) ↦ ω.1 t - x)
      (Filtration.induced (fun t (ω : ContinuousPath E) ↦ ω.1 t) measurable_continuousPath_eval) P := by
  refine ⟨fun t ↦ ?_, fun s ↦ indep_of_indep_of_le_right (h.indep s) (iSup₂_le fun r hr ↦ measurable_iff_comap_le.1 ?_)⟩
  · have h1 : Measurable[Filtration.induced (fun t (ω : ContinuousPath E) ↦ ω.1 t) measurable_continuousPath_eval t]
        fun ω : ContinuousPath E ↦ ω.1 t := measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
    exact h1.sub_const x
  · have h1 : Measurable[Filtration.induced (fun t (ω : ContinuousPath E) ↦ ω.1 t - x)
        (fun t ↦ (measurable_continuousPath_eval t).sub_const x) s] fun ω : ContinuousPath E ↦ ω.1 r - x :=
      measurable_iff_comap_le.2 (le_iSup₂_of_le r hr le_rfl)
    simpa only [sub_add_cancel] using h1.add_const x

/-- The image on the product space of the law of `X - x`. -/
private lemma map_val_map_translatePath_neg (P : Measure (ContinuousPath E)) (x : E) :
    (P.map (translatePath (-x))).map Subtype.val = P.map fun ω t ↦ ω.1 t - x := by
  rw [Measure.map_map measurable_subtype_coe (measurable_translatePath _)]
  congr 1
  funext ω t
  exact neg_add_eq_sub _ _

/-- The criterion used for the two Brownian families. -/
private lemma isTranslationFamily_of_increments (hQm : IsMarkovKernel Q)
    (hlaw : ∀ x y, (Q x).map (fun ω t ↦ ω.1 t - x) = (Q y).map fun ω t ↦ ω.1 t - y) (h0 : ∀ x, ∀ᵐ ω ∂Q x, ω.1 0 - x = 0)
    (hind : ∀ x, HasIndepFutureIncrements (fun t (ω : ContinuousPath E) ↦ ω.1 t - x)
      (Filtration.induced _ fun t ↦ (measurable_continuousPath_eval t).sub_const x) (Q x))
    (hinc : ∀ x (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E))),
      HasIndepFutureIncrements (fun t (ω : ContinuousPath E) ↦ ω.1 t - x) 𝓕 (Q x) →
      ∀ (τ : ContinuousPath E → WithTop ℝ≥0) (hτ : IsWeaklyOptional 𝓕 τ) (F : Set (ContinuousPath E)),
        MeasurableSet[hτ.rightSpace] F → (∀ ω ∈ F, τ ω ≠ ⊤) →
        ((Q x).restrict F).map (fun ω (t : ℝ≥0) ↦ (ω.1 ((τ ω).untopD 0 + t) - x) - (ω.1 ((τ ω).untopD 0) - x)) =
          Q x F • (Q x).map fun ω t ↦ ω.1 t - x) : IsTranslationFamily Q where
  isMarkovKernel := hQm
  eq_map_zero x := by
    have h : (Q x).map (translatePath (-x)) = Q 0 := by
      have h1 : (Q x).map (translatePath (-x)) = (Q 0).map (translatePath (-0)) :=
        map_continuousPath_val_injective (by simp only [map_val_map_translatePath_neg, hlaw x 0])
      rw [h1, neg_zero, translatePath_zero, Measure.map_id]
    rw [← h, Measure.map_map (measurable_translatePath _) (measurable_translatePath _)]
    have h2 : translatePath x ∘ translatePath (-x) = id := by
      funext ω
      rw [Function.comp_apply, translatePath_translatePath, add_neg_cancel, translatePath_zero]
    rw [h2, Measure.map_id]
  ae_eval_zero x := (h0 x).mono fun ω hω ↦ sub_eq_zero.1 hω
  map_restrict_pathIncrement x τ hτ F hF hFt := by
    have hτ' : IsWeaklyOptional (Filtration.induced (fun t (ω : ContinuousPath E) ↦ ω.1 t) measurable_continuousPath_eval) τ :=
      Kallenberg.Internal.Martingale.isWeaklyOptional_iff.2 hτ
    have hF' : MeasurableSet[hτ'.rightSpace] F := by
      rw [(Kallenberg.Internal.Martingale.rightSpace_eq hτ').1]
      exact hF
    have h := hinc x _ (hasIndepFutureIncrements_coordinates (hind x)) τ hτ' F hF' hFt
    refine map_continuousPath_val_injective ?_
    have hΔ := measurable_pathIncrement (E := E) (hτ.measurable'.untopD 0)
    change Measure.map Subtype.val _ = Measure.map Subtype.val _
    rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, Measure.map_map measurable_subtype_coe hΔ]
    rw [hlaw x 0] at h
    simp only [sub_sub_sub_cancel_right, sub_zero] at h
    exact h

/-- The family of the translates of a law. -/
private lemma exists_kernel_translatePath (ν : Measure (ContinuousPath E)) [IsProbabilityMeasure ν] :
    ∃ Q : Kernel E (ContinuousPath E), ∀ x, Q x = ν.map (translatePath x) := by
  refine ⟨(Kernel.id ×ₖ Kernel.const E ν).map fun p ↦ translatePath p.1 p.2, fun x ↦ ?_⟩
  rw [Kernel.map_apply _ measurable_translatePath_uncurry, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_translatePath_uncurry measurable_prodMk_left]
  rfl

end General

variable {d : ℕ}

/-- The laws of Brownian motion in `ℝ^d` form a translation invariant family with independent
increments. -/
theorem isTranslationFamily_of_isBrownianFamily {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) : IsTranslationFamily Q := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ (hQ x).iIndepFun.isProbabilityMeasure⟩
  have hm (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 t - x :=
    (measurable_continuousPath_eval t).sub_const x
  refine isTranslationFamily_of_increments hQm (fun x y ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) fun x 𝓕 h𝓕 τ hτ F hF hFt ↦ ?_
  · exact Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec (hm y) (hQ y) (hm x) (hQ x)
  · filter_upwards [ae_all_iff.2 fun i ↦ ((hQ x).isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i
  · exact Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced (hm x) (hQ x)
  · exact Kallenberg.Internal.Brownian.map_restrict_increments_eq (hQ x) h𝓕 hτ hF hFt

/-- The laws of Brownian motion in `ℝ` form a translation invariant family with independent
increments. -/
theorem isTranslationFamily_of_isRealBrownianFamily {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) :
    IsTranslationFamily Q := by
  have hQm : IsMarkovKernel Q := ⟨fun x ↦ ((hQ x).hasLaw_eval 0).isProbabilityMeasure⟩
  have hm (x : ℝ) (t : ℝ≥0) : Measurable fun ω : ContinuousPath ℝ ↦ ω.1 t - x := (measurable_continuousPath_eval t).sub_const x
  refine isTranslationFamily_of_increments hQm (fun x y ↦ ?_) (fun x ↦ (hQ x).eval_zero_ae_eq_zero) (fun x ↦ ?_)
    fun x 𝓕 h𝓕 τ hτ F hF hFt ↦ ?_
  · exact map_path_eq_of_isBrownianReal (hm y) (hQ y) (hm x) (hQ x)
  · exact Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real (hm x) (hQ x)
  · exact map_restrict_increments_eq_real (hQ x) h𝓕 hτ hF hFt

/-- There is at most one family of the laws of Brownian motion in `ℝ^d`. -/
theorem isBrownianFamily_unique {Q Q' : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (hQ' : IsBrownianFamily Q') : Q = Q' := by
  have hT := isTranslationFamily_of_isBrownianFamily hQ
  have hT' := isTranslationFamily_of_isBrownianFamily hQ'
  have := hT.isMarkovKernel
  have := hT'.isMarkovKernel
  have h0 : Q 0 = Q' 0 := by
    refine map_continuousPath_val_injective ?_
    have h := Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec (fun t ↦ (measurable_continuousPath_eval t).sub_const 0) (hQ' 0)
      (fun t ↦ (measurable_continuousPath_eval t).sub_const 0) (hQ 0)
    simpa only [sub_zero] using h
  exact Kernel.ext fun x ↦ by rw [hT.eq_map_zero, hT'.eq_map_zero, h0]

/-- There is at most one family of the laws of Brownian motion in `ℝ`. -/
theorem isRealBrownianFamily_unique {Q Q' : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (hQ' : IsRealBrownianFamily Q') :
    Q = Q' := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hQ
  have hT' := isTranslationFamily_of_isRealBrownianFamily hQ'
  have := hT.isMarkovKernel
  have := hT'.isMarkovKernel
  have h0 : Q 0 = Q' 0 := by
    refine map_continuousPath_val_injective ?_
    have h := map_path_eq_of_isBrownianReal (fun t ↦ (measurable_continuousPath_eval t).sub_const 0) (hQ' 0)
      (fun t ↦ (measurable_continuousPath_eval t).sub_const 0) (hQ 0)
    simpa only [sub_zero] using h
  exact Kernel.ext fun x ↦ by rw [hT.eq_map_zero, hT'.eq_map_zero, h0]

/-- The laws of Brownian motion in `ℝ^d`, for all starting points, form a kernel. -/
theorem exists_isBrownianFamily (d : ℕ) :
    ∃ Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))), IsBrownianFamily Q := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, -, hBc, hB⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let f : Ω → ContinuousPath (EuclideanSpace ℝ (Fin d)) := fun ω ↦ ⟨fun t ↦ B t ω, hBc ω⟩
  have hf : Measurable f := measurable_continuousPath_of_eval hBm
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hP
  obtain ⟨Q, hQ⟩ := exists_kernel_translatePath (P.map f)
  refine ⟨Q, fun x ↦ ?_⟩
  rw [hQ, Measure.map_map (measurable_translatePath x) hf]
  refine isBrownianVec_map ((measurable_translatePath x).comp hf) (fun t ↦ (measurable_continuousPath_eval t).sub_const x)
    (fun ω ↦ ω.2.sub continuous_const) ?_
  have e : (fun t ω ↦ ((translatePath x ∘ f) ω).1 t - x) = B := by
    funext t ω
    exact add_sub_cancel_left _ _
  rwa [e]

/-- The laws of Brownian motion in `ℝ`, for all starting points, form a kernel. -/
theorem exists_isRealBrownianFamily : ∃ Q : Kernel ℝ (ContinuousPath ℝ), IsRealBrownianFamily Q := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, -, hBc, hB⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 1
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  let f : Ω → ContinuousPath ℝ := fun ω ↦ ⟨fun t ↦ B t ω 0, hc.comp (hBc ω)⟩
  have hf : Measurable f := measurable_continuousPath_of_eval fun t ↦ hc.measurable.comp (hBm t)
  have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hP
  obtain ⟨Q, hQ⟩ := exists_kernel_translatePath (P.map f)
  refine ⟨Q, fun x ↦ ?_⟩
  rw [hQ, Measure.map_map (measurable_translatePath x) hf]
  refine isBrownianReal_map ((measurable_translatePath x).comp hf) (fun t ↦ (measurable_continuousPath_eval t).sub_const x)
    (fun ω ↦ ω.2.sub continuous_const) ?_
  have e : (fun t ω ↦ ((translatePath x ∘ f) ω).1 t - x) = fun t ω ↦ B t ω 0 := by
    funext t ω
    exact add_sub_cancel_left _ _
  rw [e]
  exact hB.isBrownianReal 0

/-- The laws of Brownian motion in `ℝ^d` form exactly one family, and it is a Markov family for the
right-continuous filtration. The same holds in `ℝ`. -/
theorem existsUnique_isBrownianFamily_and_isMarkovFamily (d : ℕ) :
    (∃! Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))), IsBrownianFamily Q) ∧
      (∀ Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))), IsBrownianFamily Q →
        IsMarkovFamily (fun t ω ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q) ∧
      (∃! Q : Kernel ℝ (ContinuousPath ℝ), IsRealBrownianFamily Q) ∧
      ∀ Q : Kernel ℝ (ContinuousPath ℝ), IsRealBrownianFamily Q →
        IsMarkovFamily (fun t ω ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q := by
  obtain ⟨Q, hQ⟩ := exists_isBrownianFamily d
  obtain ⟨Q', hQ'⟩ := exists_isRealBrownianFamily
  exact ⟨⟨Q, hQ, fun _ h ↦ isBrownianFamily_unique h hQ⟩,
    fun _ h ↦ (isTranslationFamily_of_isBrownianFamily h).isMarkovFamily,
    ⟨Q', hQ', fun _ h ↦ isRealBrownianFamily_unique h hQ'⟩,
    fun _ h ↦ (isTranslationFamily_of_isRealBrownianFamily h).isMarkovFamily⟩

/-! ### Forms for the two Brownian families -/

/-- The law of the position at a time `h > 0` under the Brownian law `P_x` in `ℝ^d` is absolutely
continuous. -/
theorem map_eval_absolutelyContinuous_volume {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (x : EuclideanSpace ℝ (Fin d)) {h : ℝ≥0} (hh : 0 < h) : (Q x).map (fun ω ↦ ω.1 h) ≪ volume := by
  have h1 := (map_absolutelyContinuous_volume_of_isBrownianVec (hQ x) hh).map (measurable_add_const x)
  rw [map_add_right_eq_self volume x, Measure.map_map (measurable_add_const x) ((measurable_continuousPath_eval h).sub_const x)] at h1
  have e : ((· + x) ∘ fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h - x) = fun ω ↦ ω.1 h :=
    funext fun ω ↦ sub_add_cancel _ _
  rwa [e] at h1

/-- The law of the position at a time `h > 0` under the Brownian law `P_x` in `ℝ` is absolutely
continuous. -/
theorem map_eval_absolutelyContinuous_volume_real {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (x : ℝ) {h : ℝ≥0}
    (hh : 0 < h) : (Q x).map (fun ω ↦ ω.1 h) ≪ volume := by
  have h0 : (Q x).map (fun ω ↦ ω.1 h - x) ≪ volume := by
    rw [((hQ x).hasLaw_eval h).map_eq]
    exact gaussianReal_absolutelyContinuous 0 hh.ne'
  have h1 := h0.map (measurable_add_const x)
  rw [map_add_right_eq_self volume x, Measure.map_map (measurable_add_const x) ((measurable_continuousPath_eval h).sub_const x)] at h1
  have e : ((· + x) ∘ fun ω : ContinuousPath ℝ ↦ ω.1 h - x) = fun ω ↦ ω.1 h := funext fun ω ↦ sub_add_cancel _ _
  rwa [e] at h1

/-- Lebesgue measure is invariant under the Brownian family in `ℝ^d`:
`∫ E_x (ξ ∘ θ_s) dx = ∫ E_x ξ dx` for a measurable `ξ ≥ 0`. -/
theorem lintegral_lintegral_shift_volume {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) (s : ℝ≥0) {ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hξ : Measurable ξ) :
    ∫⁻ x, ∫⁻ ω, ξ (ω.shift s) ∂Q x = ∫⁻ x, ∫⁻ ω, ξ ω ∂Q x :=
  (isTranslationFamily_of_isBrownianFamily hQ).lintegral_lintegral_shift volume s hξ

/-- Lebesgue measure is invariant under the Brownian family in `ℝ`:
`∫ E_x (ξ ∘ θ_s) dx = ∫ E_x ξ dx` for a measurable `ξ ≥ 0`. -/
theorem lintegral_lintegral_shift_volume_real {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (s : ℝ≥0)
    {ξ : ContinuousPath ℝ → ℝ≥0∞} (hξ : Measurable ξ) : ∫⁻ x, ∫⁻ ω, ξ (ω.shift s) ∂Q x = ∫⁻ x, ∫⁻ ω, ξ ω ∂Q x :=
  (isTranslationFamily_of_isRealBrownianFamily hQ).lintegral_lintegral_shift volume s hξ

end Brownian

end Kallenberg.Internal.LocalTime
