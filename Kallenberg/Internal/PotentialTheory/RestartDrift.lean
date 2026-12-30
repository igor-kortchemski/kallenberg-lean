/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ShiftTests
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Kallenberg.Internal.PotentialTheory.ExteriorDensity
public import Kallenberg.Internal.PotentialTheory.ContinuousDrift
public import Kallenberg.Internal.PotentialTheory.BoundedStops
public import Kallenberg.Internal.PotentialTheory.DomainValues
public import Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
-- `import all` for the private `ae_eval_zero_mem_bind`, `map_eval_bind_absolutelyContinuous_volume`, `map_restrict_shift_eq_bind`
import all Kallenberg.Internal.PotentialTheory.ExcessivePathContinuity
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws

/-! # Auxiliary results: Compensation on the shifted path

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`.

The compensator of `-f(X)` on `[0, ζ_D)` under an initial law `m` equivalent to Lebesgue measure on
`D` remains a compensator after a shift by `h > 0` under every initial law, on the event that the
shifted path stays in `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- Negating the real part of a finite `ℝ≥0∞`-valued function preserves continuity on a set. -/
private lemma continuousOn_neg_toReal_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ≥0∞} {s : Set α}
    (hf : ContinuousOn f s) (hfin : ∀ t ∈ s, f t ≠ ∞) :
    ContinuousOn (fun t ↦ -(f t).toReal) s :=
  fun t ht ↦ ((ENNReal.continuousAt_toReal (hfin t ht)).comp_continuousWithinAt (hf t ht)).neg

/-- If a finite measure is supported on `D`, then `-valueInDomain D f` is almost surely continuous
before the exit time under the Brownian family. -/
private lemma ae_continuousOn_neg_valueInDomain_of_supported {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] (hν : ν Dᶜ = 0) :
    ∀ᵐ ω ∂ν.bind Q, ContinuousOn (fun t ↦ -valueInDomain D f t ω)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
  by_cases h0 : ν = 0
  · simp [h0]
  have ha : ν Set.univ ≠ 0 := by
    intro h
    exact h0 (Measure.measure_univ_eq_zero.1 h)
  have ha_top : ν Set.univ ≠ ∞ := measure_ne_top ν Set.univ
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := (ν Set.univ)⁻¹ • ν
  let ρprob : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel ha ha_top
  have hρD : ρ Dᶜ = 0 := by
    simp [ρ, hν]
  have hscale : ν.bind Q = ν Set.univ • ρ.bind Q := by
    simp only [ρ]
    rw [Measure.bind_smul _ _ Q.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel ha ha_top, one_smul]
  rw [hscale]
  refine Measure.ae_smul_measure ?_ (ν Set.univ)
  have hcont : ∀ᵐ ω ∂ρ.bind Q, ContinuousOn (fun t ↦ f (ω.1 t))
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    (ae_continuousOn_comp_of_isExcessiveOn hQ hD hf).2 ρ hρD
  have hstart : ∀ᵐ ω ∂ρ.bind Q, ω.1 0 ∈ D := ae_eval_zero_mem_bind hQ hD hρD
  filter_upwards [hcont, hstart] with ω hω hω0
  have hfin' : ∀ t ∈ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 t) ≠ ∞ := by
    intro t ht
    exact hfin (ω.1 t) ((lt_domainExitTime_iff hD hω0 t).1 ht t le_rfl)
  refine (continuousOn_neg_toReal_comp hω hfin').congr fun t ht ↦ ?_
  have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0 t).1 ht t le_rfl
  simp only [valueInDomain, Set.indicator_of_mem hmem]

/-- If a measure is absolutely continuous with respect to Lebesgue measure restricted to the
complement of `D`, then the exit time of `D` is almost surely zero under its Brownian mixture. -/
private lemma ae_domainExitTime_eq_zero_bind_of_absolutelyContinuous {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν ≪ volume.restrict Dᶜ) :
    ∀ᵐ ω ∂ν.bind Q, domainExitTime D ω = 0 := by
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | domainExitTime D ω ≠ 0}
  have hA : MeasurableSet A := (measurable_domainExitTime hD) (measurableSet_singleton 0).compl
  rw [ae_iff, Measure.bind_apply hA Q.aemeasurable,
    lintegral_eq_zero_iff (Q.measurable_coe hA)]
  filter_upwards [hν.ae_le (ExteriorDensity.immediate hQ hD)] with x hx
  change (Q x) A = 0
  exact ae_iff.1 hx

/-- The live continuity of the shifted process `-f(X)`: for an excessive function `f` finite on an
open set `D`, an initial law `μ` and a shift `h > 0`, the process
`t ↦ -valueInDomain D f t (ContinuousPath.shift h ω)` is almost surely continuous on
`[0, ζ_D ∘ θ_h)`. -/
theorem RestartDrift.shiftedContinuous {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {h : ℝ≥0} (hh : 0 < h) :
    ∀ᵐ ω ∂μ.bind Q, ContinuousOn (fun t ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D (ContinuousPath.shift h ω)} := by
  have hMarkov : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hPprob : IsProbabilityMeasure (μ.bind Q) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (μ.bind Q).map (fun ω ↦ ω.1 h)
  have hνprob : IsProbabilityMeasure ν := by infer_instance
  have hθ : Measurable (ContinuousPath.shift h :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hmap : (μ.bind Q).map (ContinuousPath.shift h) = ν.bind Q := by
    have H := map_restrict_shift_eq_bind hQ μ h (F := Set.univ) MeasurableSet.univ
    simpa [ν] using H
  have hac : ν ≪ volume := map_eval_bind_absolutelyContinuous_volume hQ μ hh
  have hDmeas : MeasurableSet D := hD.measurableSet
  have hsplit : ν.bind Q = (ν.restrict D).bind Q + (ν.restrict Dᶜ).bind Q := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := ν) hDmeas]
    ext s hs
    rw [Measure.bind_apply hs Q.aemeasurable, Measure.add_apply,
      Measure.bind_apply hs Q.aemeasurable, Measure.bind_apply hs Q.aemeasurable,
      lintegral_add_measure]
  refine ae_of_ae_map (μ := μ.bind Q) (f := ContinuousPath.shift h) hθ.aemeasurable
    (p := fun η ↦ ContinuousOn (fun t ↦ -valueInDomain D f t η)
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D η}) ?_
  rw [hmap, hsplit]
  refine ae_add_measure_iff.2 ⟨?_, ?_⟩
  · refine ae_continuousOn_neg_valueInDomain_of_supported hQ hD hf hfin (ν := ν.restrict D) ?_
    simp [Measure.restrict_apply, hDmeas]
  · have hac' : ν.restrict Dᶜ ≪ volume.restrict Dᶜ := by
      refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
      rw [Measure.restrict_apply hA] at hvol
      rw [Measure.restrict_apply hA]
      exact hac hvol
    have hzero := ae_domainExitTime_eq_zero_bind_of_absolutelyContinuous hQ hD hac'
    refine hzero.mono fun ω hω ↦ ?_
    rw [hω]
    have hempty : {t : ℝ≥0 | (t : WithTop ℝ≥0) < (0 : WithTop ℝ≥0)} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact WithTop.coe_nonneg.2 zero_le
    rw [hempty]
    exact continuousOn_empty _

/-- [kallenberg2021], Lemma 34.30: let `f` be excessive and finite on an open set `D`, `m` a
probability measure equivalent to Lebesgue measure on `D`, and `A` a compensator of `-f(X)` on
`[0, ζ_D)` under `P_m`. Then for every initial law `μ` and every `h > 0`, the process `A ∘ θ_h` is a
compensator of `-f(X ∘ θ_h)` on `[0, ζ_D ∘ θ_h)` under `P_μ`, for the filtration `t ↦ 𝓕_{t + h}`.
Here `ζ_D ∘ θ_h` is the exit time of the shifted path, not killed: on `{ζ_D ≤ h}` it need not be
`0`. The law `μ` need not live on `D`. -/
theorem isCompensatorBefore_shift {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (hfin : ∀ x ∈ D, f x ≠ ∞)
    {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m] (hm : m ≪ volume.restrict D)
    (hm' : volume.restrict D ≪ m) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsCompensatorBefore (Filtration.pathRightCont Continuous) (m.bind Q) (domainExitTime D)
      (fun t ω ↦ -valueInDomain D f t ω) A)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h) :
    IsCompensatorBefore ((Filtration.pathRightCont Continuous).reindex (fun t ↦ t + h) (monotone_id.add_const h))
      (μ.bind Q) (fun ω ↦ domainExitTime D (ContinuousPath.shift h ω))
      (fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω))
      fun t ω ↦ A t (ContinuousPath.shift h ω) := by
  classical
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let 𝓕h := 𝓕.reindex (fun t ↦ t + h) (monotone_id.add_const h)
  let P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := m.bind Q
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μ.bind Q
  let G : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 h ∈ D}
  let ζ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := domainExitTime D
  let ζh : ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 := fun ω ↦ domainExitTime D (ContinuousPath.shift h ω)
  let Y₀ : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun t ω ↦ -valueInDomain D f t ω
  let Yh : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun t ω ↦ -valueInDomain D f t (ContinuousPath.shift h ω)
  let Ah : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun t ω ↦ A t (ContinuousPath.shift h ω)
  have hMarkov : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hP₀prob : IsProbabilityMeasure P₀ := by
    constructor
    rw [show P₀ = m.bind Q from rfl, Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp
  have hPprob : IsProbabilityMeasure P := by
    constructor
    rw [show P = μ.bind Q from rfl, Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp
  have hrc𝓕 : 𝓕.IsRightContinuous := by
    change (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).IsRightContinuous
    unfold Filtration.pathRightCont
    infer_instance
  have hrc𝓕h : 𝓕h.IsRightContinuous := ShiftFields.isRightContinuous_shiftedPathFiltration h
  have hθ : Measurable (ContinuousPath.shift h :
      ContinuousPath (EuclideanSpace ℝ (Fin d)) → ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hGh : MeasurableSet[𝓕 h] G :=
    Kallenberg.Internal.LocalTime.adapted_pathRightCont h hD.measurableSet
  have hGm : MeasurableSet G := 𝓕.le h G hGh
  -- The shifted law on `G` is a Brownian mixture with initial law dominated by `m`.
  have htrans {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Prop}
      (hp : ∀ᵐ ω ∂P₀, p ω) : ∀ᵐ ω ∂P, ω ∈ G → p (ContinuousPath.shift h ω) := by
    obtain ⟨ρ, hρ, hρQ⟩ := ShiftFields.exists_absolutelyContinuous_shift_restrict_eq_bind hQ hD hm' μ hh (B := G) hGh (fun ω hω ↦ hω)
    have hρQ' : (P.restrict G).map (ContinuousPath.shift h) = ρ.bind Q := by
      simpa [P] using hρQ
    have hmap : ∀ᵐ η ∂(P.restrict G).map (ContinuousPath.shift h), p η := by
      rw [hρQ']
      exact (Measure.AbsolutelyContinuous.comp_right hρ Q).ae_le hp
    exact ae_imp_of_ae_restrict (ae_of_ae_map (μ := P.restrict G) (f := ContinuousPath.shift h)
      hθ.aemeasurable hmap)
  -- Off `G`, the shifted exit time is almost surely `0`.
  have hζh_zero_off : ∀ᵐ ω ∂P, ω ∉ G → ζh ω = 0 := by
    have hGch : MeasurableSet[𝓕 h] Gᶜ := hGh.compl
    have hmap := map_restrict_shift_eq_bind hQ μ h (F := Gᶜ) hGch
    let νc : Measure (EuclideanSpace ℝ (Fin d)) := (P.restrict Gᶜ).map (fun ω ↦ ω.1 h)
    have hνc_eq : (P.restrict Gᶜ).map (ContinuousPath.shift h) = νc.bind Q := by
      simpa [P, νc] using hmap
    have hνc_ac : νc ≪ volume.restrict Dᶜ := by
      have hrestrict : νc = (P.map (fun ω ↦ ω.1 h)).restrict Dᶜ := by
        dsimp only [νc, P]
        have hpre : Gᶜ = (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h) ⁻¹' Dᶜ := by
          ext ω
          simp [G]
        rw [hpre]
        exact (Measure.restrict_map (Kallenberg.Internal.LocalTime.measurable_continuousPath_eval h)
          hD.measurableSet.compl).symm
      have hmap_ac : (μ.bind Q).map (fun ω ↦ ω.1 h) ≪ volume :=
        map_eval_bind_absolutelyContinuous_volume hQ μ hh
      rw [hrestrict]
      refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
      rw [Measure.restrict_apply hA] at hvol ⊢
      exact hmap_ac hvol
    have hzero_bind : ∀ᵐ ω ∂νc.bind Q, domainExitTime D ω = 0 :=
      ae_domainExitTime_eq_zero_bind_of_absolutelyContinuous hQ hD hνc_ac
    have hzero_restrict : ∀ᵐ ω ∂P.restrict Gᶜ, ζh ω = 0 := by
      have hmap_zero : ∀ᵐ η ∂(P.restrict Gᶜ).map (ContinuousPath.shift h), domainExitTime D η = 0 := by
        rw [hνc_eq]
        exact hzero_bind
      exact ae_of_ae_map (μ := P.restrict Gᶜ) (f := ContinuousPath.shift h) hθ.aemeasurable hmap_zero
    filter_upwards [ae_imp_of_ae_restrict hzero_restrict] with ω hω hnotG
    exact hω (Set.mem_compl_iff G ω |>.2 hnotG)
  -- Properties of `A` and the witness `N` under `P₀`.
  have hmD : m Dᶜ = 0 := by
    have hvol : volume.restrict D Dᶜ = 0 := by
      rw [Measure.restrict_apply hD.measurableSet.compl]
      simp
    exact hm hvol
  have hc₀ : ∀ᵐ ω ∂P₀, ContinuousOn (fun t ↦ Y₀ t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} :=
    ae_continuousOn_neg_valueInDomain_of_supported hQ hD hf hfin hmD
  have hY₀_adapted : Adapted 𝓕 Y₀ := (adapted_valueInDomain_and_eq hD hf.measurable).1.neg
  have hA_if := (isCompensatorBefore_iff_of_ae_continuousOn (𝓕 := 𝓕) (P := P₀) (ζ := ζ)
    (Y := Y₀) (A := A) hY₀_adapted hc₀).1 hA
  have hAprops₀ : ∀ᵐ ω ∂P₀, (0 < ζ ω → A 0 ω = 0) ∧
      MonotoneOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} ∧
      ContinuousOn (fun t ↦ A t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζ ω} := hA_if.1
  have hM₀ : IsContinuousLocalMartingaleBefore 𝓕 P₀ ζ (fun t ω ↦ Y₀ t ω - A t ω) := hA_if.2
  obtain ⟨N, σ, hσ, hprops, hMN⟩ :=
    (isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale (𝓕 := 𝓕) (P := P₀) (ζ := ζ)
      (M := fun t ω ↦ Y₀ t ω - A t ω)).1 hM₀
  -- Gate the shifted announcing times and witness by `G`.
  let τ : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    fun n ω ↦ if ω ∈ G then σ n (ContinuousPath.shift h ω) else 0
  let Nh : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ↦ G.indicator (fun ω ↦ N t (ContinuousPath.shift h ω))
  -- The gated times announce the shifted exit time.
  have hτ_ann : IsAnnouncedBy 𝓕h P ζh τ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n s
      change MeasurableSet[𝓕 (s + h)] {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | τ n ω ≤ (s : WithTop ℝ≥0)}
      have hset : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | τ n ω ≤ (s : WithTop ℝ≥0)} =
          Gᶜ ∪ (G ∩ (ContinuousPath.shift h) ⁻¹' {η | σ n η ≤ (s : WithTop ℝ≥0)}) := by
        ext ω
        have h0 : (0 : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := WithTop.coe_nonneg.2 zero_le
        by_cases hω : ω ∈ G
        · simp [τ, hω]
        · simp [τ, hω]
          exact h0
      rw [hset]
      have hG_meas : MeasurableSet[𝓕 (s + h)] G := 𝓕.mono le_add_self _ hGh
      have hshift_meas : MeasurableSet[𝓕 (s + h)]
          ((ContinuousPath.shift h) ⁻¹' {η : ContinuousPath (EuclideanSpace ℝ (Fin d)) | σ n η ≤ (s : WithTop ℝ≥0)}) :=
        (ShiftFields.measurable_shift_pathRightCont h s) (hσ.isStoppingTime n s)
      exact hG_meas.compl.union (hG_meas.inter hshift_meas)
    · filter_upwards [htrans hσ.mono] with ω hω m n hmn
      change τ m ω ≤ τ n ω
      by_cases hG : ω ∈ G
      · have hτeq : ∀ k, τ k ω = σ k (ContinuousPath.shift h ω) := fun k ↦ by simp [τ, hG]
        rw [hτeq m, hτeq n]
        exact hω hG hmn
      · have hτeq : ∀ k, τ k ω = 0 := fun k ↦ by simp [τ, hG]
        rw [hτeq m, hτeq n]
    · filter_upwards [htrans hσ.tendsto, hζh_zero_off] with ω hω hzero
      by_cases hG : ω ∈ G
      · have hτeq : (fun n ↦ τ n ω) = fun n ↦ σ n (ContinuousPath.shift h ω) := by
          funext k
          simp [τ, hG]
        rw [hτeq]
        exact hω hG
      · have hτeq : (fun n ↦ τ n ω) = fun _ ↦ 0 := by
          funext k
          simp [τ, hG]
        rw [hzero hG, hτeq]
        exact tendsto_const_nhds
    · filter_upwards [htrans hσ.lt, hζh_zero_off] with ω hω hzero hpos n
      have hG : ω ∈ G := by
        by_contra hnotG
        rw [hzero hnotG] at hpos
        exact lt_irrefl _ hpos
      have hτeq : τ n ω = σ n (ContinuousPath.shift h ω) := by simp [τ, hG]
      rw [hτeq]
      exact hω hG hpos n
  -- The stopped gated process is the indicator of the shifted stopped witness.
  have hstop_eq (n : ℕ) (t : ℝ≥0) :
      stoppedProcess Nh (τ n) t = G.indicator (fun ω ↦ stoppedProcess N (σ n) t (ContinuousPath.shift h ω)) := by
    funext ω
    by_cases hω : ω ∈ G
    · have hτ : τ n ω = σ n (ContinuousPath.shift h ω) := by simp [τ, hω]
      have hNh : ∀ s : ℝ≥0, Nh s ω = N s (ContinuousPath.shift h ω) := fun s ↦ by simp [Nh, hω]
      simp only [stoppedProcess, hτ, hNh, Set.indicator_of_mem hω]
    · simp [stoppedProcess, Nh, τ, hω]
  have hcent_eq (n : ℕ) (t : ℝ≥0) :
      (fun ω ↦ stoppedProcess Nh (τ n) t ω - Nh 0 ω) =
        G.indicator (fun ω ↦ stoppedProcess N (σ n) t (ContinuousPath.shift h ω) - N 0 (ContinuousPath.shift h ω)) := by
    funext ω
    rw [hstop_eq n t]
    by_cases hω : ω ∈ G
    · simp only [Nh, Set.indicator_of_mem hω]
    · simp [Nh, hω]
  -- Strong adaptedness of the stopped gated witness.
  have hStrong (n : ℕ) : StronglyAdapted 𝓕h (stoppedProcess Nh (τ n)) := by
    intro t
    change StronglyMeasurable[𝓕 (t + h)] (stoppedProcess Nh (τ n) t)
    rw [hstop_eq n t]
    exact (((hprops n).1 t).comp_measurable (ShiftFields.measurable_shift_pathRightCont h t)).indicator
      (𝓕.mono le_add_self _ hGh)
  -- The centered stopped gated witness is a bounded continuous martingale.
  have hMart (n : ℕ) :
      Martingale (fun t ω ↦ stoppedProcess Nh (τ n) t ω - Nh 0 ω) 𝓕h P := by
    have hcont' : ∀ᵐ ω ∂P₀, Continuous fun t ↦ stoppedProcess N (σ n) t ω - N 0 ω :=
      (hprops n).2.2.1.mono fun ω hω ↦ hω.sub continuous_const
    have htr := ShiftTests.martingale_shift_indicator hQ hD hm' μ hh (hprops n).2.1 hcont' (hprops n).2.2.2
    have hfun : (fun t ω ↦ stoppedProcess Nh (τ n) t ω - Nh 0 ω) =
        (fun t ↦ G.indicator (fun ω ↦ stoppedProcess N (σ n) t (ContinuousPath.shift h ω) - N 0 (ContinuousPath.shift h ω))) := by
      funext t
      exact hcent_eq n t
    rw [hfun]
    simpa [P] using htr
  have hcontN (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess Nh (τ n) t ω := by
    filter_upwards [htrans (hprops n).2.2.1] with ω hω
    by_cases hG : ω ∈ G
    · have heq : (fun t ↦ stoppedProcess Nh (τ n) t ω) =
          fun t ↦ stoppedProcess N (σ n) t (ContinuousPath.shift h ω) := by
        funext t
        have h := congrFun (hstop_eq n t) ω
        simpa [hG] using h
      rw [heq]
      exact hω hG
    · have heq : (fun t ↦ stoppedProcess Nh (τ n) t ω) = fun _ ↦ 0 := by
        funext t
        have h := congrFun (hstop_eq n t) ω
        simpa [hG] using h
      rw [heq]
      exact continuous_const
  have hboundN (n : ℕ) :
      ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess Nh (τ n) t ω - Nh 0 ω| ≤ C := by
    obtain ⟨C, hC⟩ := (hprops n).2.2.2
    refine ⟨|C|, ?_⟩
    filter_upwards [htrans hC] with ω hω t
    by_cases hG : ω ∈ G
    · have hle := hω hG t
      have heq : stoppedProcess Nh (τ n) t ω - Nh 0 ω =
          stoppedProcess N (σ n) t (ContinuousPath.shift h ω) - N 0 (ContinuousPath.shift h ω) := by
        have h1 := congrFun (hstop_eq n t) ω
        have h2 : Nh 0 ω = N 0 (ContinuousPath.shift h ω) := by simp [Nh, hG]
        simp only [h1, Set.indicator_of_mem hG, h2]
      rw [heq]
      exact hle.trans (le_abs_self C)
    · have h1 := congrFun (hstop_eq n t) ω
      have h2 : Nh 0 ω = 0 := by simp [Nh, hG]
      have hzero : stoppedProcess Nh (τ n) t ω - Nh 0 ω = 0 := by
        rw [h1, h2]
        simp [hG]
      rw [hzero, abs_zero]
      exact abs_nonneg C
  -- The gated witness agrees with `Yh - Ah` on `[0, ζh)`.
  have hMNh : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζh ω → (Yh t ω - Ah t ω) = Nh t ω := by
    filter_upwards [htrans hMN, hζh_zero_off] with ω hω hzero t ht
    have hG : ω ∈ G := by
      by_contra hnotG
      rw [hzero hnotG] at ht
      exact (not_lt_of_ge (WithTop.coe_nonneg.2 zero_le)) ht
    have hagr := hω hG t ht
    simpa [Yh, Y₀, Ah, Nh, hG] using hagr
  -- Build the gated witness for the shifted process.
  have hprops_h : ∀ n, StronglyAdapted 𝓕h (stoppedProcess Nh (τ n)) ∧
      Martingale (fun t ω ↦ stoppedProcess Nh (τ n) t ω - Nh 0 ω) 𝓕h P ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess Nh (τ n) t ω) ∧
      ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |stoppedProcess Nh (τ n) t ω - Nh 0 ω| ≤ C :=
    fun n ↦ ⟨hStrong n, hMart n, hcontN n, hboundN n⟩
  have hMh : IsContinuousLocalMartingaleBefore 𝓕h P ζh (fun t ω ↦ Yh t ω - Ah t ω) :=
    (isContinuousLocalMartingaleBefore_iff_exists_bounded_martingale (𝓕 := 𝓕h) (P := P) (ζ := ζh)
      (M := fun t ω ↦ Yh t ω - Ah t ω)).2 ⟨Nh, τ, hτ_ann, hprops_h, hMNh⟩
  -- Adaptedness and live continuity of `Yh`.
  have hYh_adapted : Adapted 𝓕h Yh := by
    intro t
    exact (((adapted_valueInDomain_and_eq hD hf.measurable).1 t).comp
      (ShiftFields.measurable_shift_pathRightCont h t)).neg
  have hch : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Yh t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζh ω} :=
    RestartDrift.shiftedContinuous hQ hD hf hfin μ hh
  -- Live properties of `Ah` on `G`, vacuous off `G`.
  have hAh_props : ∀ᵐ ω ∂P, (0 < ζh ω → Ah 0 ω = 0) ∧
      MonotoneOn (fun t ↦ Ah t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζh ω} ∧
      ContinuousOn (fun t ↦ Ah t ω) {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζh ω} := by
    filter_upwards [htrans hAprops₀, hζh_zero_off] with ω hω hzero
    by_cases hG : ω ∈ G
    · have h := hω hG
      simpa [Ah, ζh] using h
    · have hζ : ζh ω = 0 := hzero hG
      have hempty : {t : ℝ≥0 | (t : WithTop ℝ≥0) < ζh ω} = ∅ := by
        rw [hζ]
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact WithTop.coe_nonneg.2 zero_le
      refine ⟨fun hpos ↦ absurd hpos (by rw [hζ]; exact lt_irrefl _), ?_, ?_⟩
      · rw [hempty]
        exact fun x hx => (Set.notMem_empty x hx).elim
      · rw [hempty]
        exact continuousOn_empty _
  -- Conclude by the characterization of compensators before a lifetime.
  exact (isCompensatorBefore_iff_of_ae_continuousOn (𝓕 := 𝓕h) (P := P) (ζ := ζh)
    (Y := Yh) (A := Ah) hYh_adapted hch).2 ⟨hAh_props, hMh⟩

end Kallenberg.Internal.PotentialTheory
