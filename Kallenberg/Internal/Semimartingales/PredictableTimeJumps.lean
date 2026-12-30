/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Compensator.JumpDecomposition

/-! # Jumps of a uniformly integrable martingale at predictable times

Optional sampling, with a terminal value, for a uniformly integrable martingale, and its
consequence: the jump at a finite predictable time `τ` has conditional mean `0` given the strict
past `𝓕_{τ-}`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Uniform integrability and optional sampling -/

/-- A family of functions dominated by one integrable function is uniformly integrable. -/
theorem uniformIntegrable_of_ae_abs_le {ι : Type*} {f : ι → Ω → ℝ} {B : Ω → ℝ}
    (hB : Integrable B P) (hB_nonneg : 0 ≤ᵐ[P] B)
    (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, |f i ω| ≤ B ω) :
    UniformIntegrable f 1 P := by
  have hMemB : MemLp B 1 P := memLp_one_iff_integrable.2 hB
  have hUIconst : UniformIntegrable (fun _ : ι => B) 1 P :=
    uniformIntegrable_const (le_refl (1 : ℝ≥0∞)) (by simp) hMemB
  have hUnif : UnifIntegrable f 1 P := by
    refine hUIconst.1.ae_mono (fun i => hf i) ?_
    intro i
    filter_upwards [hbound i, hB_nonneg] with ω hle hB0
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_of_nonneg hB0]
    exact ENNReal.ofReal_le_ofReal hle
  refine ⟨hUnif, ⟨(eLpNorm B 1 P).toNNReal, fun i => ?_⟩⟩
  have hB_ne : eLpNorm B 1 P ≠ ∞ := by
    rw [eLpNorm_one_eq_lintegral_enorm hB.1]
    exact ne_of_lt hB.2
  have hle : eLpNorm (f i) 1 P ≤ eLpNorm B 1 P := by
    refine eLpNorm_mono_ae (hf i) ?_
    filter_upwards [hbound i, hB_nonneg] with ω hle hB0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hB0]
    exact hle
  calc eLpNorm (f i) 1 P ≤ eLpNorm B 1 P := hle
    _ = ↑((eLpNorm B 1 P).toNNReal) := (ENNReal.coe_toNNReal hB_ne).symm

private lemma uniformIntegrable_posPart {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ (f i ω)⁺) 1 P := by
  have hle : ∀ i ω, ‖(f i ω)⁺‖ ≤ ‖f i ω‖ := by
    intro i ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : 0 ≤ f i ω
    · rw [posPart_eq_self.mpr hx, abs_of_nonneg hx]
    · rw [posPart_eq_zero.mpr (le_of_not_ge hx), abs_zero]
      positivity
  have hmeas : ∀ i, AEStronglyMeasurable (fun ω ↦ (f i ω)⁺) P := fun i =>
    continuous_posPart.comp_aestronglyMeasurable (hf.aestronglyMeasurable i)
  refine ⟨?_, ?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := unifIntegrable_iff.1 hf.1 ε hε
    refine ⟨δ, hδ, fun i s hs => ?_⟩
    exact (eLpNorm_mono_ae (hmeas i).restrict
      (Filter.Eventually.of_forall fun ω => hle i ω)).trans (h i s hs)
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun i => ?_⟩
    exact (eLpNorm_mono (hmeas i) (hle i)).trans (hC i)

private lemma uniformIntegrable_neg {ι : Type*} {f : ι → Ω → ℝ}
    (hf : UniformIntegrable f 1 P) :
    UniformIntegrable (fun i ω ↦ -f i ω) 1 P := by
  refine ⟨hf.1.neg, ?_⟩
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨C, fun i => ?_⟩
  change eLpNorm (-(f i)) 1 P ≤ (C : ℝ≥0∞)
  rw [eLpNorm_neg]
  exact hC i

private lemma exists_stoppedValueWithTop_eq_condExp_of_uniformIntegrable
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → ℝ}
    (hXmart : Martingale X 𝓕 P) (hXUI : UniformIntegrable X 1 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    ∃ ξ : Ω → ℝ, Integrable ξ P ∧
      ∀ (σ τ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
        Integrable (stoppedValueWithTop X ξ τ) P ∧
          stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) =ᵐ[P]
            P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := by
  classical
  have hUIpos : UniformIntegrable (fun t ω ↦ (X t ω)⁺) 1 P :=
    uniformIntegrable_posPart hXUI
  have hUIneg : UniformIntegrable (-X) 1 P := uniformIntegrable_neg hXUI
  have hUInegPos : UniformIntegrable (fun t ω ↦ ((-X) t ω)⁺) 1 P :=
    uniformIntegrable_posPart hUIneg
  have hrc_neg : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (-X) t ω :=
    hrc.mono fun ω hω => by simpa [Function.comp_def] using hω.continuous_comp continuous_neg
  have hT := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hXmart.submartingale hrc
  have hTneg := Kallenberg.submartingale_uniformIntegrable_posPart_tfae hXmart.neg.submartingale hrc_neg
  obtain ⟨ξ, hξint, hξtend, hξsample⟩ := (hT.out 1 2).mp hUIpos
  obtain ⟨η, hηint, hηtend, hηsample⟩ := (hTneg.out 1 2).mp hUInegPos
  have hηeq : η =ᵐ[P] fun ω ↦ -ξ ω := by
    filter_upwards [hξtend, hηtend] with ω h1 h2
    have h2' : Tendsto (fun t : ℝ≥0 ↦ -X t ω) atTop (𝓝 (η ω)) := by
      simpa using h2
    exact tendsto_nhds_unique h2' h1.neg
  have hneg_stopped : ∀ s : Ω → WithTop ℝ≥0,
      stoppedValueWithTop (-X) η s =ᵐ[P] fun ω ↦ -stoppedValueWithTop X ξ s ω := by
    intro s
    filter_upwards [hηeq] with ω hω
    cases hs : s ω with
    | top => simp [stoppedValueWithTop, hs, hω]
    | coe t =>
      simp only [stoppedValueWithTop, hs, WithTop.map_coe, WithTop.untopD_coe]
      rfl
  refine ⟨ξ, hξint, ?_⟩
  intro σ τ hσ hτ
  have hint : Integrable (stoppedValueWithTop X ξ τ) P := (hξsample σ τ hσ hτ).1
  have hle : stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ≤ᵐ[P]
      P[stoppedValueWithTop X ξ τ | hσ.ambientSpace] := (hξsample σ τ hσ hτ).2
  have hneg := (hηsample σ τ hσ hτ).2
  have hnegZ := hneg_stopped (fun ω ↦ min (σ ω) (τ ω))
  have hnegY := hneg_stopped τ
  let F := hσ.ambientSpace
  have hceq1 : P[stoppedValueWithTop (-X) η τ | F] =ᵐ[P]
      P[fun ω ↦ -stoppedValueWithTop X ξ τ ω | F] :=
    condExp_congr_ae (m := F) (μ := P) hnegY
  have hceq2 : P[(fun ω ↦ -stoppedValueWithTop X ξ τ ω) | F] =ᵐ[P]
      fun ω ↦ -P[stoppedValueWithTop X ξ τ | F] ω := by
    change P[-stoppedValueWithTop X ξ τ | F] =ᵐ[P]
      (-P[stoppedValueWithTop X ξ τ | F] : Ω → ℝ)
    exact condExp_neg (μ := P) (m := F) (stoppedValueWithTop X ξ τ)
  have hrev_le : (fun ω ↦ -stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) ω) ≤ᵐ[P]
      fun ω ↦ -P[stoppedValueWithTop X ξ τ | F] ω := by
    filter_upwards [hneg, hnegZ, hceq1, hceq2] with ω h1 h2 h3 h4
    rw [h2] at h1
    rw [h3, h4] at h1
    exact h1
  have hle_rev : P[stoppedValueWithTop X ξ τ | F] ≤ᵐ[P]
      stoppedValueWithTop X ξ (fun ω ↦ min (σ ω) (τ ω)) := by
    filter_upwards [hrev_le] with ω hω
    linarith
  refine ⟨hint, ?_⟩
  filter_upwards [hle, hle_rev] with ω h1 h2
  exact le_antisymm h1 h2

/-! ### Martingale jump conditional means -/

/-- The strict past of an optional time consists of events. -/
theorem strictPast_le_of_isStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    𝓕.strictPast τ ≤ m := by
  rw [Filtration.strictPast]
  refine sup_le ?_ ?_
  · intro A hA
    exact 𝓕.le (⊥ : ℝ≥0) A hA
  · refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨s, A, hA, rfl⟩
    have hA' : MeasurableSet[m] A := 𝓕.le s A hA
    have hlt : MeasurableSet[m] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hle' : MeasurableSet[m] {ω | τ ω ≤ (s : WithTop ℝ≥0)} := 𝓕.le s _ (hτ s)
      have hset : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hset]
      exact hle'.compl
    exact hA'.inter hlt

private lemma ambientSpace_mono_of_ae_le (h𝓕 : 𝓕.IsCompleteFor P)
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ)
    (hle : ∀ᵐ ω ∂P, σ ω ≤ τ ω) : hσ.ambientSpace ≤ hτ.ambientSpace := by
  intro A hA
  refine ⟨hA.1, fun t => ?_⟩
  have hset : A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      ((A ∩ {ω | σ ω ≤ τ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) ∪
        ((A ∩ {ω | τ ω < σ ω}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)}) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases hleω : σ ω ≤ τ ω
      · exact Or.inl ⟨⟨h.1, hleω⟩, h.2⟩
      · exact Or.inr ⟨⟨h.1, lt_of_not_ge hleω⟩, h.2⟩
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · have hAmb := Kallenberg.measurableSet_ambientSpace_inter_le hσ hτ
    have hAinter : MeasurableSet[hτ.ambientSpace] (A ∩ {ω | σ ω ≤ τ ω}) := hAmb.2.2 A hA
    exact hAinter.2 t
  · have hnull : P {ω | τ ω < σ ω} = 0 := by
      rw [ae_iff] at hle
      convert hle using 2
      ext ω
      simp only [Set.mem_ofPred_eq, not_le]
    refine h𝓕.measurableSet_of_null t _ (measure_mono_null ?_ hnull)
    intro ω hω
    exact hω.1.2

private lemma stoppedValueWithTop_of_lt_top {X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    {s : Ω → WithTop ℝ≥0} {ω : Ω} (h : s ω < ⊤) :
    stoppedValueWithTop X ξ s ω = X ((s ω).untopD 0) ω := by
  cases hs : s ω with
  | top => rw [hs] at h; exact absurd h (lt_irrefl _)
  | coe t => simp only [stoppedValueWithTop, hs, WithTop.map_coe, WithTop.untopD_coe]

/-- For a uniformly integrable càdlàg martingale `Y`, `E (ΔY_τ | 𝓕_{τ-}) = 0` at each finite
predictable time `τ`. -/
theorem condExp_pathJump_eq_zero_of_martingale
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {Y : ℝ≥0 → Ω → ℝ}
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hYUI : UniformIntegrable Y 1 P)
    (hYmart : Martingale Y 𝓕 P)
    {τ : Ω → ℝ≥0} (hτpred : IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0))) :
    P[fun ω ↦ pathJump (fun s ↦ Y s ω) (τ ω) |
      𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0 := by
  classical
  let τt : Ω → WithTop ℝ≥0 := fun ω => (τ ω : WithTop ℝ≥0)
  have hτstop : IsStoppingTime 𝓕 τt :=
    Kallenberg.Internal.Compensator.isStoppingTime_of_isPredictableTime h𝓕 hτpred
  have hstrict_le : 𝓕.strictPast τt ≤ m := strictPast_le_of_isStoppingTime hτstop
  let f : Ω → ℝ := fun ω => Y (τ ω) ω
  have hYrc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω :=
    hYcad.mono fun ω hω => hω.isRightContinuous
  obtain ⟨ξ, hξint, hsample⟩ :=
    exists_stoppedValueWithTop_eq_condExp_of_uniformIntegrable hYmart hYUI hYrc_ae
  obtain ⟨σ, hσann⟩ := hτpred
  let G : Filtration ℕ m :=
    { seq := fun n => (hσann.isStoppingTime n).ambientSpace
      mono' := fun i j hij A hA =>
        ambientSpace_mono_of_ae_le h𝓕 (hσann.isStoppingTime i) (hσann.isStoppingTime j)
          (by filter_upwards [hσann.mono] with ω hmono; exact hmono hij) A hA
      le' := fun n A hA => hA.1 }
  have hGsup : ⨆ n, G n = 𝓕.strictPast τt :=
    Kallenberg.Internal.Compensator.iSup_ambientSpace_eq_strictPast h𝓕 hσann
  have hσle_all : ∀ᵐ ω ∂P, ∀ n, σ n ω ≤ τt ω := by
    filter_upwards [hσann.mono, hσann.tendsto] with ω hmono htend
    intro n
    refine ge_of_tendsto htend ?_
    exact (Filter.eventually_ge_atTop n).mono fun k hk => hmono hk
  have hstopped_fun : stoppedValueWithTop Y ξ τt = f := by
    funext ω
    simp only [stoppedValueWithTop, τt, WithTop.map_coe, WithTop.untopD_coe, f]
  have hYτ_int : Integrable f P := by
    have h := (hsample τt τt hτstop hτstop).1
    rwa [hstopped_fun] at h
  have hsample_all : ∀ᵐ ω ∂P, ∀ n,
      stoppedValueWithTop Y ξ (σ n) ω =
        (P[fun ω => Y (τ ω) ω | (hσann.isStoppingTime n).ambientSpace]) ω := by
    rw [ae_all_iff]
    intro n
    have hopt := hsample (σ n) τt (hσann.isStoppingTime n) hτstop
    filter_upwards [hopt.2, hσle_all] with ω h1 hle
    have hmin_apply : stoppedValueWithTop Y ξ (fun ω => min (σ n ω) (τt ω)) ω =
        stoppedValueWithTop Y ξ (σ n) ω := by
      change WithTop.untopD (ξ ω) (WithTop.map (fun t => Y t ω) (min (σ n ω) (τt ω))) =
        WithTop.untopD (ξ ω) (WithTop.map (fun t => Y t ω) (σ n ω))
      rw [min_eq_left (hle n)]
    rw [hmin_apply, hstopped_fun] at h1
    exact h1
  have hRHS_lim : ∀ᵐ ω ∂P, Tendsto
      (fun n => (P[f | (hσann.isStoppingTime n).ambientSpace]) ω) atTop
      (𝓝 ((P[f | 𝓕.strictPast τt]) ω)) := by
    have hconv := (Kallenberg.tendsto_condExp_atTop G hYτ_int).1
    filter_upwards [hconv] with ω hω
    simpa [G, hGsup] using hω
  have hLHS_lim_all : ∀ᵐ ω ∂P, Tendsto
      (fun n => stoppedValueWithTop Y ξ (σ n) ω) atTop
      (𝓝 (leftLimProcess Y (τ ω) ω)) := by
    filter_upwards [hYcad, hσann.tendsto, hσann.lt, hσle_all] with ω hcadω htend hlt hle
    by_cases hpos : 0 < τ ω
    · have hne : (𝓝[<] (τ ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      have hpos_top : (0 : WithTop ℝ≥0) < τt ω := WithTop.coe_lt_coe.mpr hpos
      have hσt : Tendsto (fun n => σ n ω) atTop (𝓝[<] τt ω) :=
        tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall (hlt hpos_top)⟩
      have hσt_nhds : Tendsto (fun n => σ n ω) atTop (𝓝 (τt ω)) :=
        hσt.mono_right nhdsWithin_le_nhds
      have hτ_ne_top : τt ω ≠ ⊤ := by
        rw [show τt ω = ((τ ω : ℝ≥0) : WithTop ℝ≥0) from rfl]
        exact WithTop.coe_ne_top
      have hcomp := (WithTop.tendsto_untopD (0 : ℝ≥0) hτ_ne_top).comp hσt_nhds
      have hcomp' : Tendsto (fun n => (σ n ω).untopD 0) atTop (𝓝 (τ ω)) := by
        have hc := hcomp
        simp only [Function.comp_def, τt, WithTop.untopD_coe] at hc
        exact hc
      have hcomp_lt : Tendsto (fun n => (σ n ω).untopD 0) atTop (𝓝[<] (τ ω)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hcomp', Eventually.of_forall fun n => ?_⟩
        have hσlt : σ n ω < τt ω := hlt hpos_top n
        have hσlt_top : σ n ω < ⊤ := lt_trans hσlt (WithTop.coe_lt_top (τ ω))
        have hσne_top : σ n ω ≠ ⊤ := ne_of_lt hσlt_top
        have hcoe : σ n ω = (((σ n ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
          cases hv : σ n ω with
          | top => exact absurd hv hσne_top
          | coe t => rfl
        change (σ n ω).untopD 0 < τ ω
        rw [← WithTop.coe_lt_coe, ← hcoe]
        simpa [τt] using hσlt
      have hlimY := (hcadω.tendsto_nhdsLT_leftLim (τ ω)).comp hcomp_lt
      have hstopped_eq : ∀ n, stoppedValueWithTop Y ξ (σ n) ω = Y ((σ n ω).untopD 0) ω := by
        intro n
        have hfin : σ n ω < ⊤ := by
          have hleτ : σ n ω ≤ τt ω := hle n
          exact lt_of_le_of_lt hleτ (WithTop.lt_top_iff_ne_top.mpr hτ_ne_top)
        exact stoppedValueWithTop_of_lt_top hfin
      exact hlimY.congr fun n => (hstopped_eq n).symm
    · have hτ0 : τ ω = 0 := le_antisymm (le_of_not_gt hpos) zero_le
      have hτt0 : τt ω = 0 := by
        change ((τ ω : ℝ≥0) : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0)
        rw [hτ0]
      have hσ0 : ∀ n, σ n ω = 0 := by
        intro n
        have hleτ := hle n
        rw [hτt0] at hleτ
        exact le_antisymm hleτ zero_le
      have hleft : leftLimProcess Y (τ ω) ω = Y 0 ω := by
        rw [hτ0]
        exact (tendsto_leftLimProcess_and_eq_add_pathJump (X := Y) (ω := ω) hcadω).2.1
      rw [hleft]
      have hconst : (fun n => stoppedValueWithTop Y ξ (σ n) ω) = fun _ => Y 0 ω := by
        funext n
        have hσfin : σ n ω < ⊤ := by rw [hσ0 n]; exact WithTop.coe_lt_top 0
        rw [stoppedValueWithTop_of_lt_top hσfin, hσ0 n]
        simp
      rw [hconst]
      exact tendsto_const_nhds
  let L : Ω → ℝ := fun ω => leftLimProcess Y (τ ω) ω
  have hL_eq : L =ᵐ[P] P[f | 𝓕.strictPast τt] := by
    filter_upwards [hsample_all, hRHS_lim, hLHS_lim_all] with ω hsampleω hRHS hLHS
    have hseq : Tendsto (fun n => stoppedValueWithTop Y ξ (σ n) ω) atTop
        (𝓝 ((P[f | 𝓕.strictPast τt]) ω)) := by
      refine hRHS.congr' (Eventually.of_forall fun n => ?_)
      exact (hsampleω n).symm
    exact (tendsto_nhds_unique hseq hLHS).symm
  have hC_int : Integrable (P[f | 𝓕.strictPast τt]) P := integrable_condExp
  have hL_int : Integrable L P := hC_int.congr hL_eq.symm
  have hdelta : (fun ω => pathJump (fun s => Y s ω) (τ ω)) =ᵐ[P] (f - L) := by
    refine Eventually.of_forall fun ω => ?_
    rfl
  have hCself : P[P[f | 𝓕.strictPast τt] | 𝓕.strictPast τt] =ᵐ[P] P[f | 𝓕.strictPast τt] := by
    have h := condExp_of_stronglyMeasurable hstrict_le stronglyMeasurable_condExp hC_int
    filter_upwards with ω
    exact congrFun h ω
  have hcond_sub := condExp_sub hYτ_int hL_int (𝓕.strictPast τt)
  have hL_cond : P[L | 𝓕.strictPast τt] =ᵐ[P]
      P[P[f | 𝓕.strictPast τt] | 𝓕.strictPast τt] :=
    condExp_congr_ae hL_eq
  have hzero : P[f - L | 𝓕.strictPast τt] =ᵐ[P] 0 := by
    filter_upwards [hcond_sub, hL_cond, hCself] with ω h1 h2 h3
    have h1' : (P[f - L | 𝓕.strictPast τt]) ω =
        (P[f | 𝓕.strictPast τt]) ω - (P[L | 𝓕.strictPast τt]) ω := by
      simpa [Pi.sub_apply] using h1
    rw [h1', h2, h3]
    simp
  exact (condExp_congr_ae hdelta).trans hzero

end Kallenberg.Internal.Semimartingales
