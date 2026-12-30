/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.Brownian.StrongMarkov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.LIntegral

/-! # Auxiliary results: Time reversal of Brownian motion under Lebesgue measure

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExitTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.LocalTime

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- The reversal of a continuous path `ω` at time `c`, followed by the standard extension after `c`:
`s ↦ ω(c - s) + ω(max s c) - ω(c)`. -/
def reversePath (c : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s ↦ ω.1 (c - s) + ω.1 (max s c) - ω.1 c, by
    have hsub : Continuous fun s : ℝ≥0 ↦ c - s := by fun_prop
    have hmax : Continuous fun s : ℝ≥0 ↦ max s c := by fun_prop
    exact ((ω.2.comp hsub).add (ω.2.comp hmax)).sub continuous_const⟩

/-- The centered reversal of a continuous path `ω` at time `c`:
`s ↦ ω(c - s) + ω(max s c) - 2 ω(c)`. -/
private def reverseCenteredPath (c : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun s ↦ ω.1 (c - s) + ω.1 (max s c) - (2 : ℝ) • ω.1 c, by
    have hsub : Continuous fun s : ℝ≥0 ↦ c - s := by fun_prop
    have hmax : Continuous fun s : ℝ≥0 ↦ max s c := by fun_prop
    exact ((ω.2.comp hsub).add (ω.2.comp hmax)).sub continuous_const⟩

/-- For `s ≤ c`, the reversed path is `ω(c - s)`. -/
theorem reversePath_apply_of_le (c : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) {s : ℝ≥0}
    (hs : s ≤ c) : (reversePath c ω).1 s = ω.1 (c - s) := by
  simp only [reversePath, max_eq_right hs]
  exact add_sub_cancel_right _ _

/-- For `s ≥ c`, the reversed path is `ω(0) + ω(s) - ω(c)`. -/
theorem reversePath_apply_of_ge (c : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) {s : ℝ≥0}
    (hs : c ≤ s) : (reversePath c ω).1 s = ω.1 0 + ω.1 s - ω.1 c := by
  simp only [reversePath, max_eq_left hs, tsub_eq_zero_of_le hs]

/-- The reversed path is measurable as a map on the space of continuous paths. -/
theorem measurable_reversePath (c : ℝ≥0) :
    Measurable (reversePath c : ContinuousPath (EuclideanSpace ℝ (Fin d)) →
      ContinuousPath (EuclideanSpace ℝ (Fin d))) := by
  refine measurable_continuousPath_of_eval (f := reversePath c) fun s ↦ ?_
  exact ((measurable_continuousPath_eval (c - s)).add
    (measurable_continuousPath_eval (max s c))).sub (measurable_continuousPath_eval c)

/-- The centered reversed path is measurable as a map on the space of continuous paths. -/
private lemma measurable_reverseCenteredPath (c : ℝ≥0) :
    Measurable (reverseCenteredPath c : ContinuousPath (EuclideanSpace ℝ (Fin d)) →
      ContinuousPath (EuclideanSpace ℝ (Fin d))) := by
  refine measurable_continuousPath_of_eval (f := reverseCenteredPath c) fun s ↦ ?_
  exact ((measurable_continuousPath_eval (c - s)).add
    (measurable_continuousPath_eval (max s c))).sub
    ((measurable_continuousPath_eval c).const_smul (2 : ℝ))

/-- Reversal of a translated path: `reversePath c (x + ω) = (x + ω(c)) + W(ω)`, where `W` is the
centered reversal. -/
private lemma reversePath_translatePath (c : ℝ≥0) (x : EuclideanSpace ℝ (Fin d))
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    reversePath c (translatePath x ω) = translatePath (x + ω.1 c) (reverseCenteredPath c ω) := by
  refine Subtype.ext (funext fun s ↦ ?_)
  simp only [reversePath, reverseCenteredPath, translatePath]
  rw [two_smul]
  abel

/-- Under `Q 0`, the centered reversal of the coordinate process is again a Brownian motion in
`ℝ^d`. -/
private lemma isBrownianVec_reverseCenteredPath (hQ : IsBrownianFamily Q) (c : ℝ≥0) :
    IsBrownianVec (fun s ω ↦ (reverseCenteredPath c ω).1 s) (Q 0) := by
  have : IsProbabilityMeasure (Q 0) := (hQ 0).iIndepFun.isProbabilityMeasure
  have hB0 : IsBrownianVec (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (Q 0) := by
    simpa using hQ 0
  constructor
  · intro i
    have hBi : IsBrownianReal
        (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t i) (Q 0) := by
      simpa using hB0.isBrownianReal i
    have hrev := Kallenberg.Internal.Brownian.isBrownianReal_reverse hBi c
    simpa [reverseCenteredPath] using hrev
  · have hmap : Measurable fun f : ℝ≥0 → ℝ ↦
        fun s : ℝ≥0 ↦ f (c - s) + f (max s c) - 2 * f c := by
      refine measurable_pi_iff.2 fun s ↦ ?_
      exact ((measurable_pi_apply (c - s)).add (measurable_pi_apply (max s c))).sub
        ((measurable_pi_apply c).const_mul 2)
    have hcomp := hB0.iIndepFun.comp (fun _ (f : ℝ≥0 → ℝ) ↦
      fun s : ℝ≥0 ↦ f (c - s) + f (max s c) - 2 * f c) fun _ ↦ hmap
    simpa [Function.comp_def, reverseCenteredPath] using hcomp

/-- The centered reversal has the same law as the identity under `Q 0`. -/
private lemma map_reverseCenteredPath_eq (hQ : IsBrownianFamily Q) (c : ℝ≥0) :
    (Q 0).map (reverseCenteredPath c) = Q 0 := by
  have : IsProbabilityMeasure (Q 0) := (hQ 0).iIndepFun.isProbabilityMeasure
  have hB0 : IsBrownianVec (fun (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (Q 0) := by
    simpa using hQ 0
  have hmeas := measurable_reverseCenteredPath (d := d) c
  have hW := isBrownianVec_reverseCenteredPath (Q := Q) hQ c
  have hlaw := Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec
    (fun t ↦ measurable_continuousPath_eval (E := EuclideanSpace ℝ (Fin d)) t) hB0
    (fun t ↦ (measurable_continuousPath_eval (E := EuclideanSpace ℝ (Fin d)) t).comp hmeas) hW
  refine map_continuousPath_val_injective ?_
  dsimp only
  rw [Measure.map_map measurable_subtype_coe hmeas]
  simpa only [Function.comp_def] using hlaw

/-- A rational point of `[0, t]` close to any point of `[0, t]`. -/
lemma exists_rat_mem_Icc_near {t x : ℝ} (h0 : 0 ≤ x) (hxt : x ≤ t) {δ : ℝ}
    (hδ : 0 < δ) : ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t ∧ |(q : ℝ) - x| < δ := by
  by_cases ht : t = 0
  · subst t
    have hx : x = 0 := le_antisymm hxt h0
    refine ⟨0, by simp, by simp, ?_⟩
    simp [hx, hδ]
  · have htpos : 0 < t := lt_of_le_of_ne (h0.trans hxt) (Ne.symm ht)
    let η : ℝ := min δ (t / 2)
    have hη0 : 0 < η := lt_min hδ (half_pos htpos)
    have hηδ : η ≤ δ := min_le_left _ _
    have hlow_lt_high : max 0 (x - η) < min t (x + η) := by
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
      · linarith
      · linarith
      · linarith
      · linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlow_lt_high
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqx1 : x - η < q := (le_max_right 0 (x - η)).trans_lt hq1
    have hqt : q < t := hq2.trans_le (min_le_left _ _)
    have hqx2 : q < x + η := hq2.trans_le (min_le_right _ _)
    refine ⟨q, hq0.le, hqt.le, ?_⟩
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- The event that a continuous path stays in a closed set until time `t` is measurable. -/
lemma measurableSet_stayIn {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsClosed F)
    (t : ℝ≥0) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F} := by
  let QI := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)}
  let τ : QI → ℝ≥0 := fun q ↦ ⟨q.1, q.2.1⟩
  have hτ_le : ∀ q : QI, τ q ≤ t := by
    intro q
    exact NNReal.coe_le_coe.1 q.2.2
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := ⋂ q : QI, {ω | ω.1 (τ q) ∈ F}
  have hS : MeasurableSet S := by
    refine MeasurableSet.iInter fun q ↦ ?_
    exact (measurable_continuousPath_eval (τ q)) hF.measurableSet
  change MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F}
  rw [show {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) |
      ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F} = S by
    ext ω
    constructor
    · intro hω
      simp only [S, Set.mem_iInter]
      intro q
      exact hω (τ q) (hτ_le q)
    · intro hω s hs
      have hω' : ∀ q : QI, ω.1 (τ q) ∈ F := by
        simpa only [S, Set.mem_iInter, Set.mem_ofPred_eq] using hω
      rw [← hF.closure_eq]
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcont : ContinuousAt (fun r : ℝ≥0 ↦ ω.1 r) s := ω.2.continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
      obtain ⟨q, hq0, hqt, hqdist⟩ :=
        exists_rat_mem_Icc_near (t := (t : ℝ)) (x := (s : ℝ)) s.coe_nonneg
          (NNReal.coe_le_coe.2 hs) hδ
      let qsub : QI := ⟨q, hq0, hqt⟩
      have hdist : dist (τ qsub) s < δ := by
        rw [NNReal.dist_eq]
        change |(q : ℝ) - (s : ℝ)| < δ
        exact hqdist
      exact ⟨ω.1 (τ qsub), hω' qsub,
        by rw [dist_comm]; exact hball hdist⟩]
  exact hS

/-- Step for [kallenberg2021], Lemma 34.28: under `∫ P_x dx`, the law of the continuous path
`t ↦ X_t` is invariant under the time reversal `reversePath c` up to the extension after `c`. -/
theorem map_bind_volume_reversePath_eq (hQ : IsBrownianFamily Q) (c : ℝ≥0) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (reversePath c) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q := by
  have hT : IsTranslationFamily Q := isTranslationFamily_of_isBrownianFamily hQ
  have : IsMarkovKernel Q := hT.isMarkovKernel
  refine Measure.ext_of_lintegral _ fun ξ hξ ↦ ?_
  have hrev : Measurable (reversePath c : ContinuousPath (EuclideanSpace ℝ (Fin d)) →
      ContinuousPath (EuclideanSpace ℝ (Fin d))) := measurable_reversePath c
  have hrevξ : Measurable fun ω ↦ ξ (reversePath c ω) := hξ.comp hrev
  have hξT : Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ξ (translatePath p.1 p.2) := hξ.comp measurable_translatePath_uncurry
  have hjoint₁ : Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ξ (reversePath c (translatePath p.1 p.2)) :=
    hξ.comp (hrev.comp measurable_translatePath_uncurry)
  have hjoint₂ : Measurable fun p : ContinuousPath (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ξ (translatePath p.2 p.1) := hξT.comp measurable_swap
  have hWmeas : Measurable (reverseCenteredPath c : ContinuousPath (EuclideanSpace ℝ (Fin d)) →
      ContinuousPath (EuclideanSpace ℝ (Fin d))) := measurable_reverseCenteredPath c
  have hWlaw : (Q 0).map (reverseCenteredPath c) = Q 0 := map_reverseCenteredPath_eq hQ c
  have hH : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ∫⁻ x, ξ (translatePath x ω) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hξT.lintegral_prod_left
  rw [lintegral_map hξ hrev]
  calc
    ∫⁻ ω, ξ (reversePath c ω) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q)
        = ∫⁻ x, ∫⁻ ω, ξ (reversePath c ω) ∂Q x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
          Measure.lintegral_bind Q.aemeasurable hrevξ.aemeasurable
    _ = ∫⁻ x, ∫⁻ ω, ξ (reversePath c (translatePath x ω)) ∂Q 0
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
          apply lintegral_congr
          intro x
          exact hT.lintegral_eq x hrevξ
    _ = ∫⁻ ω, ∫⁻ x, ξ (reversePath c (translatePath x ω)) ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))
          ∂Q 0 :=
          lintegral_lintegral_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ν := Q 0)
            hjoint₁.aemeasurable
    _ = ∫⁻ ω, ∫⁻ x, ξ (translatePath (x + ω.1 c) (reverseCenteredPath c ω))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) ∂Q 0 := by
          apply lintegral_congr
          intro ω
          apply lintegral_congr
          intro x
          rw [reversePath_translatePath]
    _ = ∫⁻ ω, ∫⁻ x, ξ (translatePath x (reverseCenteredPath c ω))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) ∂Q 0 := by
          apply lintegral_congr
          intro ω
          exact lintegral_add_right_eq_self
            (fun y : EuclideanSpace ℝ (Fin d) ↦ ξ (translatePath y (reverseCenteredPath c ω))) (ω.1 c)
    _ = ∫⁻ ω, ∫⁻ x, ξ (translatePath x ω)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) ∂Q 0 := by
          change ∫⁻ ω, (fun ω ↦ ∫⁻ x, ξ (translatePath x ω)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) (reverseCenteredPath c ω) ∂Q 0 = _
          calc
            ∫⁻ ω, (fun ω ↦ ∫⁻ x, ξ (translatePath x ω)
                ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) (reverseCenteredPath c ω) ∂Q 0
                = ∫⁻ η, (fun ω ↦ ∫⁻ x, ξ (translatePath x ω)
                    ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) η
                    ∂(Q 0).map (reverseCenteredPath c) :=
                  (lintegral_map hH hWmeas).symm
            _ = ∫⁻ η, (fun ω ↦ ∫⁻ x, ξ (translatePath x ω)
                    ∂(volume : Measure (EuclideanSpace ℝ (Fin d)))) η ∂Q 0 := by rw [hWlaw]
            _ = _ := rfl
    _ = ∫⁻ x, ∫⁻ ω, ξ (translatePath x ω) ∂Q 0
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) :=
          lintegral_lintegral_swap (μ := Q 0) (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
            hjoint₂.aemeasurable
    _ = ∫⁻ x, ∫⁻ ω, ξ ω ∂Q x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
          apply lintegral_congr
          intro x
          exact (hT.lintegral_eq x hξ).symm
    _ = ∫⁻ ω, ξ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) :=
          (Measure.lintegral_bind Q.aemeasurable hξ.aemeasurable).symm

/-- Step for [kallenberg2021], Theorem 34.27: a property that holds almost everywhere under
`∫ P_x dx` is preserved by time reversal. No measurability of the property is required. -/
theorem ae_reversePath (hQ : IsBrownianFamily Q) (c : ℝ≥0)
    {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Prop}
    (hp : ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q), p ω) :
    ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q), p (reversePath c ω) := by
  have hmap := map_bind_volume_reversePath_eq (Q := Q) hQ c
  have hp' : ∀ᵐ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (reversePath c), p ω := by
    rwa [hmap]
  exact ae_of_ae_map (μ := ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q))
    (measurable_reversePath c).aemeasurable hp'

/-- Step for [kallenberg2021], Theorem 34.7 (i): the integral of `f(ω_0) g(ω_t)` over the paths that
stay in a closed set `F` until time `t` is symmetric in `f` and `g`. -/
theorem lintegral_eval_zero_mul_eval_stayIn_eq (hQ : IsBrownianFamily Q)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) (t : ℝ≥0) :
    ∫⁻ ω in {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F},
        f (ω.1 0) * g (ω.1 t) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) =
      ∫⁻ ω in {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F},
        g (ω.1 0) * f (ω.1 t) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) := by
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | ∀ s : ℝ≥0, s ≤ t → ω.1 s ∈ F}
  let F₁ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ A.indicator (fun ω ↦ f (ω.1 0) * g (ω.1 t)) ω
  let F₂ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun ω ↦ A.indicator (fun ω ↦ g (ω.1 0) * f (ω.1 t)) ω
  have hA : MeasurableSet A := measurableSet_stayIn hF t
  have hF₁ : Measurable F₁ :=
    ((hf.comp (measurable_continuousPath_eval 0)).mul
      (hg.comp (measurable_continuousPath_eval t))).indicator hA
  have hA_rev : ∀ ω, reversePath t ω ∈ A ↔ ω ∈ A := by
    intro ω
    constructor
    · intro hω u hu
      have h' := hω (t - u) tsub_le_self
      rw [reversePath_apply_of_le t ω tsub_le_self, tsub_tsub_cancel_of_le hu] at h'
      exact h'
    · intro hω s hs
      rw [reversePath_apply_of_le t ω hs]
      exact hω (t - s) tsub_le_self
  have hpoint : ∀ ω, F₁ (reversePath t ω) = F₂ ω := by
    intro ω
    dsimp only [F₁, F₂, Set.indicator]
    by_cases hmem : ω ∈ A
    · have hmemrev : reversePath t ω ∈ A := (hA_rev ω).2 hmem
      simp only [hmemrev, hmem, ite_true]
      rw [reversePath_apply_of_le t ω zero_le,
        reversePath_apply_of_ge t ω le_rfl]
      simp only [tsub_zero, add_sub_cancel_right]
      rw [mul_comm]
    · have hmemrev : reversePath t ω ∉ A := fun h ↦ hmem ((hA_rev ω).1 h)
      simp only [hmemrev, hmem, ite_false]
  rw [← lintegral_indicator hA (fun ω ↦ f (ω.1 0) * g (ω.1 t)),
    ← lintegral_indicator hA (fun ω ↦ g (ω.1 0) * f (ω.1 t))]
  change ∫⁻ ω, F₁ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) =
    ∫⁻ ω, F₂ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q)
  calc
    ∫⁻ ω, F₁ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q)
        = ∫⁻ ω, F₁ ω ∂(((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (reversePath t)) := by
          rw [map_bind_volume_reversePath_eq (Q := Q) hQ t]
    _ = ∫⁻ ω, F₁ (reversePath t ω) ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) :=
          lintegral_map hF₁ (measurable_reversePath t)
    _ = ∫⁻ ω, F₂ ω ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q) :=
          lintegral_congr hpoint

/-- [kallenberg2021], Lemma 34.28 (Doob): under the measure `∫ P_x dx`, the continuous path
`t ↦ X_t` and its time reversal `t ↦ X_{c - t}` on `[0, c]` have the same law. -/
theorem map_bind_volume_eval_sub_eq (hQ : IsBrownianFamily Q) (c : ℝ≥0) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map (fun ω (t : Set.Iic c) ↦ ω.1 t) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map
        fun ω (t : Set.Iic c) ↦ ω.1 (c - t) := by
  let r : ContinuousPath (EuclideanSpace ℝ (Fin d)) → (Set.Iic c → EuclideanSpace ℝ (Fin d)) :=
    fun ω t ↦ ω.1 t
  let s : ContinuousPath (EuclideanSpace ℝ (Fin d)) → (Set.Iic c → EuclideanSpace ℝ (Fin d)) :=
    fun ω t ↦ ω.1 (c - t)
  change ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map r =
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q).map s
  have hr : Measurable r := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact measurable_continuousPath_eval (t : ℝ≥0)
  have hs : s = r ∘ reversePath c := by
    funext ω t
    exact (reversePath_apply_of_le c ω t.2).symm
  rw [hs, ← Measure.map_map hr (measurable_reversePath c)]
  rw [map_bind_volume_reversePath_eq hQ c]

end Kallenberg.Internal.PotentialTheory
