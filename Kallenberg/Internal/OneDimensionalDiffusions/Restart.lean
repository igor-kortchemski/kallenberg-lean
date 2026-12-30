/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.Markov.StrongMarkov
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Auxiliary results: Conditional restart on path space

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`.

The strong Markov property of a diffusion is put in integral form on the space of continuous paths,
for events of the σ-field at an optional time on which this time is finite. Conversely, the integral
form gives back the conditional form of the definition. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The path shifted by an optional time, with the time `0` where it is infinite, is measurable. -/
private lemma measurable_shift_time {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
  TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)

/-- The event in the definition of the strong Markov property, for any function that names the
finite values of the time. -/
private lemma event_eq {τ : ContinuousPath EReal → WithTop ℝ≥0} {σ : ContinuousPath EReal → ℝ≥0}
    (hσ : ∀ w, τ w ≠ ⊤ → τ w = σ w) (A : Set (ℝ≥0 → EReal)) :
    {w : ContinuousPath EReal | shiftPath (σ w) (fun t ↦ w.1 t) ∈ A ∧ τ w ≠ ⊤} =
      (fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0)) ⁻¹' (Subtype.val ⁻¹' A) ∩ {w | τ w ≠ ⊤} := by
  ext w
  refine and_congr_left fun hw ↦ ?_
  rw [Set.mem_preimage, hσ w hw, WithTop.untopD_coe]
  rfl

/-- The integral of the real mass of a set under a Markov kernel is the real part of the integral in
`[0, ∞]`. -/
private lemma setIntegral_real [IsMarkovKernel P] {μ : Measure (ContinuousPath EReal)}
    {V : ContinuousPath EReal → EReal} (hV : Measurable V) {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A)
    (F : Set (ContinuousPath EReal)) :
    ∫ w in F, (P (V w)).real A ∂μ = (∫⁻ w in F, P (V w) A ∂μ).toReal :=
  integral_toReal ((P.measurable_coe hA).comp hV).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)

/-- The strong Markov property of a diffusion in integral form, for the events of the path space. -/
private lemma measure_inter_eq (h : IsDiffusion I P) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[hτ.ambientSpace] F) (hf : ∀ w ∈ F, τ w ≠ ⊤) {A : Set (ContinuousPath EReal)} (hA : MeasurableSet A) :
    P x ((fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' A ∩ F) = ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) A ∂P x := by
  have := h.isMarkovKernel
  have hle : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (ContinuousPath EReal)) := fun _ hB ↦ hB.1
  have hV : Measurable fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0) := (TimeValues.past hτ).mono hle le_rfl
  have hT : MeasurableSet {w | τ w ≠ ⊤} := hτ.measurable' (measurableSet_singleton ⊤).compl
  have hθ := measurable_shift_time hτ
  have hσ : ∀ w, τ w ≠ ⊤ → τ w = ((τ w).untopD 0 : ℝ≥0) := fun w hw ↦ by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
    rw [← hr, WithTop.untopD_coe]
  obtain ⟨B, hB, rfl⟩ := hA
  have hA' : MeasurableSet (Subtype.val ⁻¹' B : Set (ContinuousPath EReal)) := measurable_subtype_coe hB
  have h1 := h.hasStrongMarkovAt x τ hτ (fun w ↦ (τ w).untopD 0) hB hσ
  rw [event_eq hσ B] at h1
  have hE := (hθ hA').inter hT
  have h2 := setIntegral_condExp (μ := P x) hle ((integrable_const (1 : ℝ)).indicator hE) hm
  have h3 : ∫ w in F, (P (w.1 ((τ w).untopD 0))).real (Subtype.val ⁻¹' B) ∂P x =
      (P x).real ((fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' (Subtype.val ⁻¹' B) ∩ F) := by
    refine Eq.trans (setIntegral_congr_ae (hle F hm) ?_) (h2.trans ?_)
    · filter_upwards [h1] with w hw hwF
      rw [hw (hf w hwF), Measure.real, Measure.real, Kernel.map_apply' _ measurable_subtype_coe _ hB]
    · rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
      congr 1
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hw ↦ ⟨hw.2.1, hw.1⟩, fun hw ↦ ⟨hw.2, hw.1, hf w hw.2⟩⟩
  rw [setIntegral_real hV hA'] at h3
  refine ((ENNReal.toReal_eq_toReal_iff' ?_ (measure_ne_top _ _)).1 h3).symm
  refine ne_top_of_le_ne_top (measure_ne_top (P x) F) ?_
  calc ∫⁻ w in F, P (w.1 ((τ w).untopD 0)) (Subtype.val ⁻¹' B) ∂P x ≤ ∫⁻ _ in F, 1 ∂P x :=
        lintegral_mono fun _ ↦ prob_le_one
    _ = P x F := by simp

/-- The restart formula for a diffusion: on an event `F` of the σ-field at an optional time `τ`,
with `τ` finite on `F`, the integral of a function of the path shifted by `τ` is that of its mean
under the law started at the state at the time `τ`. -/
theorem Restart.restart (h : IsDiffusion I P) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[hτ.ambientSpace] F) (hf : ∀ w ∈ F, τ w ≠ ⊤) {g : ContinuousPath EReal → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w in F, g (w.shift ((τ w).untopD 0)) ∂P x = ∫⁻ w in F, ∫⁻ v, g v ∂P (w.1 ((τ w).untopD 0)) ∂P x := by
  have hV : Measurable fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0) :=
    (TimeValues.past hτ).mono (fun _ hB ↦ hB.1) le_rfl
  have hθ := measurable_shift_time hτ
  have hPV : Measurable fun w : ContinuousPath EReal ↦ P (w.1 ((τ w).untopD 0)) := P.measurable.comp hV
  have key : ((P x).restrict F).map (fun w ↦ w.shift ((τ w).untopD 0)) =
      ((P x).restrict F).bind fun w ↦ P (w.1 ((τ w).untopD 0)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hθ hA, Measure.restrict_apply (hθ hA), Measure.bind_apply hA hPV.aemeasurable]
    exact measure_inter_eq h x hτ hm hf hA
  rw [← lintegral_map hg hθ, key, Measure.lintegral_bind hPV.aemeasurable hg.aemeasurable]

/-- A diffusion is a Markov family on the space of continuous paths in the extended line, for the
right-continuous filtration and the shifts. -/
theorem Restart.family (h : IsDiffusion I P) :
    IsMarkovFamily (fun t (w : ContinuousPath EReal) ↦ w.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift P where
  isMarkovKernel := h.isMarkovKernel
  adapted t := by
    refine Measurable.mono ?_ (Filtration.le_rightCont (𝓕 := Filtration.induced
      (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) TimeValues.measurable_continuousPath_eval_EReal) t) le_rfl
    exact measurable_iff_comap_le.2 (le_iSup₂_of_le t le_rfl le_rfl)
  measurable_shift t := TimeValues.shift.comp measurable_prodMk_left
  shift_shift s t w := Subtype.ext (funext fun u ↦ congrArg w.1 (add_assoc u s t))
  eval_shift _ _ _ := rfl
  ae_eval_zero := h.ae_eval_zero
  condProb_shift x t B hB := by
    obtain ⟨hτ, he⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.pathRightCont (S := EReal) Continuous) t
    obtain ⟨A, hA, rfl⟩ := hB
    have h1 := (Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff t).1 (h.hasStrongMarkovAt x _ hτ) A hA
    rw [he] at h1
    refine h1.trans (ae_of_all _ fun w ↦ ?_)
    simp only [Measure.real, Kernel.map_apply' _ measurable_subtype_coe _ hA]

/-- A family of laws on the space of continuous paths in the extended line which satisfies the
restart formula at every optional time, with the conditions on the initial values, on the closure of
the interval and on the absorbing states, is a diffusion. -/
theorem Restart.converse (h : I.OrdConnected) (hk : IsMarkovKernel P) (hs : ∀ x, ∀ᵐ w ∂P x, w.1 0 = x)
    (hc : ∀ x ∈ I, ∀ᵐ w ∂P (x : EReal), ∀ t, w.1 t ∈ closure ((↑) '' I : Set EReal))
    (ho : ∀ x ∉ ((↑) '' I : Set EReal), IsAbsorbingPoint P x)
    (hr : ∀ (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
      {F : Set (ContinuousPath EReal)} (_hm : MeasurableSet[hτ.ambientSpace] F) (_hf : ∀ w ∈ F, τ w ≠ ⊤)
      {g : ContinuousPath EReal → ℝ≥0∞} (_hg : Measurable g),
      ∫⁻ w in F, g (w.shift ((τ w).untopD 0)) ∂P x = ∫⁻ w in F, ∫⁻ v, g v ∂P (w.1 ((τ w).untopD 0)) ∂P x) :
    IsDiffusion I P where
  ordConnected := h
  isMarkovKernel := hk
  ae_eval_zero := hs
  ae_mem_closure := hc
  ae_eq_of_notMem := ho
  hasStrongMarkovAt x τ hτ σ B hB hσ := by
    have hle : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace (ContinuousPath EReal)) := fun _ hB ↦ hB.1
    have hVa := TimeValues.past hτ
    have hV : Measurable fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0) := hVa.mono hle le_rfl
    have hTa : MeasurableSet[hτ.ambientSpace] {w | τ w ≠ ⊤} :=
      Kallenberg.Internal.Martingale.measurable_ambientSpace hτ (measurableSet_singleton ⊤).compl
    have hT := hle _ hTa
    have hθ := measurable_shift_time hτ
    have hA : MeasurableSet (Subtype.val ⁻¹' B : Set (ContinuousPath EReal)) := measurable_subtype_coe hB
    have hE := (hθ hA).inter hT
    have hga : Measurable[hτ.ambientSpace] ({w | τ w ≠ ⊤}.indicator
        fun w : ContinuousPath EReal ↦ (P (w.1 ((τ w).untopD 0))).real (Subtype.val ⁻¹' B)) :=
      (((P.measurable_coe hA).comp hVa).ennreal_toReal).indicator hTa
    have hgi : Integrable ({w | τ w ≠ ⊤}.indicator
        fun w : ContinuousPath EReal ↦ (P (w.1 ((τ w).untopD 0))).real (Subtype.val ⁻¹' B)) (P x) := by
      refine Integrable.indicator (Integrable.of_bound
        ((P.measurable_coe hA).comp hV).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun w ↦ ?_)) hT
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    have key := ae_eq_condExp_of_forall_setIntegral_eq (μ := P x) hle ((integrable_const (1 : ℝ)).indicator hE)
      (fun _ _ _ ↦ hgi.integrableOn) (fun G hG _ ↦ ?_) hga.stronglyMeasurable.aestronglyMeasurable
    · rw [event_eq hσ B]
      filter_upwards [key] with w hw hwT
      rw [← hw, Set.indicator_of_mem (show w ∈ {w | τ w ≠ ⊤} from hwT), hσ w hwT, WithTop.untopD_coe, Measure.real, Measure.real,
        Kernel.map_apply' _ measurable_subtype_coe _ hB]
    · have h1 := hr x hτ (hG.inter hTa) (fun w hw ↦ hw.2) (measurable_const.indicator hA : Measurable
        ((Subtype.val ⁻¹' B : Set (ContinuousPath EReal)).indicator fun _ ↦ (1 : ℝ≥0∞)))
      simp only [lintegral_indicator_const hA, one_mul] at h1
      have h2 : ∫⁻ w in G ∩ {w | τ w ≠ ⊤}, (Subtype.val ⁻¹' B : Set (ContinuousPath EReal)).indicator (fun _ ↦ (1 : ℝ≥0∞))
          (w.shift ((τ w).untopD 0)) ∂P x =
          P x ((fun w ↦ w.shift ((τ w).untopD 0)) ⁻¹' (Subtype.val ⁻¹' B) ∩ (G ∩ {w | τ w ≠ ⊤})) := by
        rw [← Measure.restrict_apply (hθ hA), ← lintegral_indicator_one (hθ hA)]
        rfl
      rw [setIntegral_indicator hT, setIntegral_real hV hA, ← h1, h2, setIntegral_indicator hE, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
      congr 2
      ext w
      simp only [Set.mem_inter_iff]
      tauto

end Internal.OneDimensionalDiffusions
end Kallenberg
