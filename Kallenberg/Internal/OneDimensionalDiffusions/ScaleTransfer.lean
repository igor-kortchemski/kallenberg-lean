/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleExtension
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.Restart
-- `import all` for the private `measurable_shift_time`
import all Kallenberg.Internal.OneDimensionalDiffusions.Restart
import Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues

/-! # Auxiliary results: Transport of diffusion laws by scale

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Passage`.

A continuous strictly increasing function `p` on the interval `I` extends to a homeomorphism `q`
between the closures of `I` and of `p '' I` in the extended line. The laws of a diffusion in `I` are
carried by the paths in the closure of `I`; their images under `w ↦ q ∘ w` are the laws of a
diffusion in `p '' I`, and the hitting times correspond path by path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-! ### Images of paths under a continuous map -/

/-- The image of a continuous path in the extended line under a continuous map. -/
private def pushPath (q : EReal → EReal) (hq : Continuous q) (w : ContinuousPath EReal) : ContinuousPath EReal :=
  ⟨fun t ↦ q (w.1 t), hq.comp w.2⟩

private lemma measurable_pushPath {q : EReal → EReal} (hq : Continuous q) : Measurable (pushPath q hq) :=
  Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ hq.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal t))

/-- The set of the continuous paths that stay in a closed set is measurable. -/
private lemma measurableSet_forall_mem {D : Set EReal} (hD : IsClosed D) : MeasurableSet {w : ContinuousPath EReal | ∀ t, w.1 t ∈ D} := by
  have h : {w : ContinuousPath EReal | ∀ t, w.1 t ∈ D} = ⋂ n, {w | w.1 (TopologicalSpace.denseSeq ℝ≥0 n) ∈ D} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun hw n ↦ hw _, fun hw t ↦ (TopologicalSpace.denseRange_denseSeq ℝ≥0).induction_on t (hD.preimage w.2) hw⟩
  rw [h]
  exact MeasurableSet.iInter fun n ↦ TimeValues.measurable_continuousPath_eval_EReal _ hD.measurableSet

/-- The image of paths under a continuous map is measurable for the σ-fields of the right-continuous
filtration at each time. -/
private lemma measurableSet_preimage_pushPath {q : EReal → EReal} (hq : Continuous q) (t : ℝ≥0) {A : Set (ContinuousPath EReal)}
    (hA : MeasurableSet[Filtration.pathRightCont Continuous t] A) :
    MeasurableSet[Filtration.pathRightCont Continuous t] (pushPath q hq ⁻¹' A) := by
  rw [Filtration.pathRightCont, Filtration.rightCont_eq] at hA ⊢
  simp only [MeasurableSpace.measurableSet_iInf] at hA ⊢
  intro u hu
  let G := Filtration.induced (fun (t : ℝ≥0) (w : ContinuousPath EReal) ↦ w.1 t) TimeValues.measurable_continuousPath_eval_EReal
  have h : Measurable[G u, G u] (pushPath q hq) := by
    refine measurable_iff_comap_le.2 ?_
    change MeasurableSpace.comap _ (⨆ s ≤ u, MeasurableSpace.comap (fun w : ContinuousPath EReal ↦ w.1 s) inferInstance) ≤ _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun s hs ↦ ?_
    have h1 : Measurable[G u] fun w : ContinuousPath EReal ↦ w.1 s := measurable_iff_comap_le.2 (le_iSup₂_of_le s hs le_rfl)
    exact (hq.measurable.comp h1).comap_le
  exact h (hA u hu)

/-- An optional time of the image path is an optional time of the path. -/
private lemma isStoppingTime_comp_pushPath {q : EReal → EReal} (hq : Continuous q) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    IsStoppingTime (Filtration.pathRightCont Continuous) fun w ↦ τ (pushPath q hq w) :=
  fun t ↦ measurableSet_preimage_pushPath hq t (hτ t)

/-- If `q` is injective on a set that contains the path and the state `y`, the image path hits `q y`
when the path hits `y`. -/
theorem ScaleTransfer.firstHitTime_comp {S T : Type*} {q : S → T} {K : Set S} (hq : Set.InjOn q K) {x : ℝ≥0 → S} (hx : ∀ t, x t ∈ K) {y : S}
    (hy : y ∈ K) : firstHitTime (q y) (fun t ↦ q (x t)) = firstHitTime y x := by
  unfold firstHitTime
  congr 2
  ext t
  exact ⟨fun h ↦ hq (hx t) hy h, fun h ↦ congrArg q h⟩

/-! ### The image kernel -/

/-- The laws of the image paths, for the starting points in a set `K`; elsewhere the path is
constant. -/
private noncomputable def pushKernel (P : Kernel EReal (ContinuousPath EReal)) (q r : EReal → EReal) (hq : Continuous q) (hr : Continuous r)
    (K : Set EReal) (hK : MeasurableSet K) : Kernel EReal (ContinuousPath EReal) :=
  open scoped Classical in
  Kernel.piecewise hK ((P.comap r hr.measurable).map (pushPath q hq))
    (Kernel.deterministic (fun y ↦ (⟨fun _ ↦ y, continuous_const⟩ : ContinuousPath EReal))
      (Measurable.subtype_mk (measurable_pi_iff.2 fun _ ↦ measurable_id)))

section PushKernel

variable {q r : EReal → EReal} {hq : Continuous q} {hr : Continuous r} {K : Set EReal} {hK : MeasurableSet K}

private lemma pushKernel_of_mem {y : EReal} (hy : y ∈ K) : pushKernel P q r hq hr K hK y = (P (r y)).map (pushPath q hq) := by
  classical
  rw [pushKernel, Kernel.piecewise_apply, ite_eq_left hy, Kernel.map_apply _ (measurable_pushPath hq), Kernel.comap_apply]

private lemma pushKernel_of_notMem {y : EReal} (hy : y ∉ K) :
    pushKernel P q r hq hr K hK y = Measure.dirac (⟨fun _ ↦ y, continuous_const⟩ : ContinuousPath EReal) := by
  classical
  rw [pushKernel, Kernel.piecewise_apply, ite_eq_right hy, Kernel.deterministic_apply]

private lemma isMarkovKernel_pushKernel [IsMarkovKernel P] : IsMarkovKernel (pushKernel P q r hq hr K hK) := by
  have := Kernel.IsMarkovKernel.map (P.comap r hr.measurable) (measurable_pushPath hq)
  unfold pushKernel
  infer_instance

end PushKernel

/-- The paths of a diffusion in `I` started in the closure of `I` stay in this closure. -/
private lemma ae_mem_closure_of_mem_closure (hP : IsDiffusion I P) {x : EReal} (hx : x ∈ closure ((↑) '' I : Set EReal)) :
    ∀ᵐ w ∂P x, ∀ t, w.1 t ∈ closure ((↑) '' I : Set EReal) := by
  by_cases h : x ∈ ((↑) '' I : Set EReal)
  · obtain ⟨z, hz, rfl⟩ := h
    exact hP.ae_mem_closure z hz
  · filter_upwards [hP.ae_eq_of_notMem x h] with w hw t
    rw [hw t]
    exact hx

/-- The state at an optional time is measurable. -/
private lemma measurable_state {τ : ContinuousPath EReal → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    Measurable fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0) :=
  (TimeValues.past hτ).mono (fun _ hB ↦ hB.1) le_rfl

/-- The image kernel of a diffusion under a homeomorphism of the closures of two intervals is a
diffusion. -/
private lemma isDiffusion_pushKernel (hP : IsDiffusion I P) {J : Set ℝ} (hJ : J.OrdConnected) {q r : EReal → EReal} (hq : Continuous q)
    (hr : Continuous r) (h1 : Set.MapsTo q (closure ((↑) '' I : Set EReal)) (closure ((↑) '' J : Set EReal)))
    (h2 : Set.LeftInvOn r q (closure ((↑) '' I : Set EReal))) (h3 : Set.LeftInvOn q r (closure ((↑) '' J : Set EReal)))
    (h4 : Set.MapsTo r (closure ((↑) '' J : Set EReal)) (closure ((↑) '' I : Set EReal)))
    (h5 : ∀ y, r y ∈ ((↑) '' I : Set EReal) → q (r y) ∈ ((↑) '' J : Set EReal)) :
    IsDiffusion J (pushKernel P q r hq hr (closure ((↑) '' J : Set EReal)) isClosed_closure.measurableSet) := by
  have := hP.isMarkovKernel
  have hΦ := measurable_pushPath hq
  have hae : ∀ {y : EReal}, y ∈ closure ((↑) '' J : Set EReal) → ∀ {p : ContinuousPath EReal → Prop}, MeasurableSet {w | p w} →
      (∀ᵐ w ∂P (r y), p (pushPath q hq w)) →
      ∀ᵐ w ∂pushKernel P q r hq hr (closure ((↑) '' J : Set EReal)) isClosed_closure.measurableSet y, p w := by
    intro y hy p hp h
    rw [pushKernel_of_mem hy]
    exact (ae_map_iff hΦ.aemeasurable hp).2 h
  refine Restart.converse hJ isMarkovKernel_pushKernel (fun y ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_) fun y τ hτ F hF hf g hg ↦ ?_
  · by_cases hy : y ∈ closure ((↑) '' J : Set EReal)
    · refine hae hy (TimeValues.measurable_continuousPath_eval_EReal 0 (measurableSet_singleton y)) ?_
      filter_upwards [hP.ae_eval_zero (r y)] with w hw
      change q (w.1 0) = y
      rw [hw, h3 hy]
    · rw [pushKernel_of_notMem hy]
      exact (ae_dirac_iff (TimeValues.measurable_continuousPath_eval_EReal 0 (measurableSet_singleton y))).2 rfl
  · have hy' : (y : EReal) ∈ closure ((↑) '' J : Set EReal) := subset_closure ⟨y, hy, rfl⟩
    have hm : MeasurableSet {w : ContinuousPath EReal | ∀ t, w.1 t ∈ closure ((↑) '' J : Set EReal)} :=
      measurableSet_forall_mem isClosed_closure
    refine hae hy' hm ?_
    filter_upwards [ae_mem_closure_of_mem_closure hP (h4 hy')] with w hw t using h1 (hw t)
  · have hm : MeasurableSet {w : ContinuousPath EReal | ∀ t, w.1 t = y} := measurableSet_forall_mem isClosed_singleton
    by_cases hy' : y ∈ closure ((↑) '' J : Set EReal)
    · refine hae hy' hm ?_
      have : r y ∉ ((↑) '' I : Set EReal) := fun h ↦ hy (h3 hy' ▸ h5 y h)
      filter_upwards [hP.ae_eq_of_notMem _ this] with w hw t
      change q (w.1 t) = y
      rw [hw t, h3 hy']
    · rw [IsAbsorbingPoint, pushKernel_of_notMem hy']
      exact (ae_dirac_iff hm).2 fun _ ↦ rfl
  · have hFm : MeasurableSet F := hF.1
    have hG : Measurable fun w : ContinuousPath EReal ↦ g (w.shift ((τ w).untopD 0)) := hg.comp (measurable_shift_time hτ)
    have hH : Measurable fun w : ContinuousPath EReal ↦ ∫⁻ v, g v ∂pushKernel P q r hq hr (closure ((↑) '' J : Set EReal))
        isClosed_closure.measurableSet (w.1 ((τ w).untopD 0)) := hg.lintegral_kernel.comp (measurable_state hτ)
    by_cases hy : y ∈ closure ((↑) '' J : Set EReal)
    · rw [pushKernel_of_mem hy, setLIntegral_map hFm hG hΦ, setLIntegral_map hFm hH hΦ]
      have hτ' := isStoppingTime_comp_pushPath hq hτ
      have hF' : MeasurableSet[hτ'.ambientSpace] (pushPath q hq ⁻¹' F) :=
        ⟨hΦ hFm, fun t ↦ measurableSet_preimage_pushPath hq t (hF.2 t)⟩
      refine (Restart.restart hP (r y) hτ' hF' (fun w hw ↦ hf _ hw) (hg.comp hΦ)).trans ?_
      refine setLIntegral_congr_fun_ae (hΦ hFm) ?_
      filter_upwards [ae_mem_closure_of_mem_closure hP (h4 hy)] with w hw _
      have hz := hw ((τ (pushPath q hq w)).untopD 0)
      change _ = ∫⁻ v, g v ∂pushKernel P q r hq hr _ _ (q (w.1 ((τ (pushPath q hq w)).untopD 0)))
      rw [pushKernel_of_mem (h1 hz), h2 hz, lintegral_map hg hΦ]
      rfl
    · classical
      rw [pushKernel_of_notMem hy, setLIntegral_dirac' hG hFm, setLIntegral_dirac' hH hFm]
      refine if_congr Iff.rfl ?_ rfl
      change _ = ∫⁻ v, g v ∂pushKernel P q r hq hr _ _ y
      rw [pushKernel_of_notMem hy, lintegral_dirac' _ hg]
      rfl

/-- Transport of a regular diffusion `P` in `I` by a continuous strictly increasing function `p` on
`I`. The function `p` extends to a continuous map `q` of the extended line, with a continuous left
inverse `r` on the closure of `I`, and the images of the paths under `q` form a regular diffusion
`Q` in `p '' I`. If `p` is a scale function of `P`, then `Q` is on a natural scale; if `P` is
recurrent, then so is `Q`. -/
theorem ScaleTransfer.transport (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hc : ContinuousOn p I) (hm : StrictMonoOn p I) :
    ∃ (q r : EReal → EReal) (Q : Kernel EReal (ContinuousPath EReal)), Continuous q ∧ Continuous r ∧ (∀ x ∈ I, q x = p x) ∧
      Set.LeftInvOn r q (closure ((↑) '' I : Set EReal)) ∧ IsRegularDiffusion (p '' I) Q ∧
      (∀ x ∈ I, (Q (p x : EReal)).map Subtype.val = (P (x : EReal)).map fun w t ↦ q (w.1 t)) ∧
      (IsScaleFunction I P p → IsOnNaturalScale (p '' I) Q) ∧ (IsRecurrentDiffusion I P → IsRecurrentDiffusion (p '' I) Q) := by
  obtain ⟨hJ, hint, q, r, hq, hr, hqp, h1, h2, h3, h4⟩ := ScaleExtension.extend hP.ordConnected hP.nonempty_interior hc hm
  have hΦ := measurable_pushPath hq
  have hcl : ∀ x ∈ I, (x : EReal) ∈ closure ((↑) '' I : Set EReal) := fun x hx ↦ subset_closure ⟨x, hx, rfl⟩
  have hD := isDiffusion_pushKernel hP.toIsDiffusion hJ hq hr h1 h2 h3 h4
    (by rintro y ⟨x, hx, hxy⟩; rw [← hxy, hqp x hx]; exact ⟨p x, ⟨x, hx, rfl⟩, rfl⟩)
  set Q := pushKernel P q r hq hr (closure ((↑) '' (p '' I) : Set EReal)) isClosed_closure.measurableSet with hQdef
  have hQ : ∀ x ∈ I, Q (p x : EReal) = (P (x : EReal)).map (pushPath q hq) := fun x hx ↦ by
    have hpx : (p x : EReal) ∈ closure ((↑) '' (p '' I) : Set EReal) := subset_closure ⟨p x, ⟨x, hx, rfl⟩, rfl⟩
    rw [hQdef, pushKernel_of_mem hpx, ← hqp x hx, h2 (hcl x hx)]
  -- the hitting times correspond path by path
  have hhit : ∀ x ∈ I, ∀ᵐ w ∂P (x : EReal), ∀ y ∈ I, firstHitTime (p y : EReal) (pushPath q hq w).1 = firstHitTime (y : EReal) w.1 := by
    intro x hx
    filter_upwards [hP.ae_mem_closure x hx] with w hw y hy
    rw [← hqp y hy]
    exact ScaleTransfer.firstHitTime_comp h2.injOn hw (hcl y hy)
  have hfin : ∀ y : EReal, MeasurableSet {w : ContinuousPath EReal | firstHitTime y w.1 < ⊤} := fun y ↦
    (HitEvents.hit y).measurable' measurableSet_Iio
  have hR : IsRegularDiffusion (p '' I) Q := by
    refine { hD with nonempty_interior := hint ▸ hP.nonempty_interior.image p, measure_firstHitTime_ne_zero := ?_ }
    rw [hint]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hxI := interior_subset hx
    rw [hQ x hxI, Measure.map_apply hΦ (hfin _)]
    refine ne_of_eq_of_ne (measure_congr ?_) (hP.measure_firstHitTime_ne_zero x hx y hy)
    filter_upwards [hhit x hxI] with w hw
    exact propext (by change firstHitTime (p y : EReal) (pushPath q hq w).1 < ⊤ ↔ _; rw [hw y hy])
  refine ⟨q, r, Q, hq, hr, hqp, h2, hR, fun x hx ↦ ?_, fun hp ↦ ?_, fun hrec ↦ ?_⟩
  · rw [hQ x hx, Measure.map_map measurable_subtype_coe hΦ]
    rfl
  · refine (isScaleFunction_iff_forall_measure_firstHitTime_lt hR monotoneOn_id).2 ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab z hz
    obtain ⟨x, hx, rfl⟩ := hJ.out ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ hz
    have hab' := (hm.lt_iff_lt ha hb).1 hab
    have hx' : x ∈ Set.Icc a b := ⟨(hm.le_iff_le ha hx).1 hz.1, (hm.le_iff_le hx hb).1 hz.2⟩
    rw [id, id, id, ← ScaleCriterion.measureReal_eq_of_isScaleFunction hP hp ha hb hab' hx', hQ x hx, measureReal_def, measureReal_def,
      Measure.map_apply hΦ (CrossingLaw.measurableSet_firstHitTime_lt _ _)]
    congr 1
    refine measure_congr ?_
    filter_upwards [hhit x hx] with w hw
    exact propext (by
      change firstHitTime (p b : EReal) (pushPath q hq w).1 < firstHitTime (p a : EReal) (pushPath q hq w).1 ↔ _
      rw [hw a ha, hw b hb])
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hQ x hx]
    refine (ae_map_iff hΦ.aemeasurable (hfin _)).2 ?_
    filter_upwards [hhit x hx, hrec x hx y hy] with w hw hw'
    rwa [hw y hy]

/-- [kallenberg2021], after Theorem 33.7: if `p` is a scale function of a regular diffusion `X`,
then `p(X)` is a regular diffusion in `p(I)` on a natural scale. The function `p` is extended by
continuity to the closure of `I` in the extended line, as a function `q`. -/
theorem exists_isRegularDiffusion_map_of_isScaleFunction (hP : IsRegularDiffusion I P) {p : ℝ → ℝ} (hp : IsScaleFunction I P p) :
    ∃ (q : EReal → EReal) (Q : Kernel EReal (ContinuousPath EReal)), Continuous q ∧ (∀ x ∈ I, q x = p x) ∧ IsRegularDiffusion (p '' I) Q ∧
      IsOnNaturalScale (p '' I) Q ∧ ∀ x ∈ I, (Q (p x : EReal)).map Subtype.val = (P (x : EReal)).map fun ω t ↦ q (ω.1 t) := by
  obtain ⟨q, _, Q, hq, _, hqp, _, hR, hmap, hN, _⟩ := ScaleTransfer.transport hP hp.continuousOn hp.strictMonoOn
  exact ⟨q, Q, hq, hqp, hR, hN hp, hmap⟩

end Kallenberg.Internal.OneDimensionalDiffusions
