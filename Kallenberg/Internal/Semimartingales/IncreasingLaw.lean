/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.TangentialConstruction
public import Kallenberg.Semimartingales.TangentialMaxima
public import Kallenberg.Internal.Semimartingales.ShapeTransfer
public import Kallenberg.Internal.Semimartingales.TangentCopy
public import Kallenberg.Internal.Semimartingales.MaximalMoments
public import Kallenberg.Internal.Semimartingales.ModerateGrowth
public import Kallenberg.Internal.Semimartingales.TripleVersions
import Kallenberg.Internal.StochasticCalculus.RunningSupremum
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Increasing maxima on different spaces

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.WeakTangency`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales

private lemma euclideanOne_eq_toLp_coord0 (v : EuclideanSpace ℝ (Fin 1)) :
    v = !₂[v 0] := by
  ext i
  fin_cases i
  simp

private lemma sub_toLp_coord0 (a b : ℝ) :
    ((!₂[a] : EuclideanSpace ℝ (Fin 1)) - (!₂[b] : EuclideanSpace ℝ (Fin 1))) = !₂[a - b] := by
  ext i
  fin_cases i
  simp

private lemma coord0_toLp (a : ℝ) :
    (!₂[a] : EuclideanSpace ℝ (Fin 1)) 0 = a := by
  simp

private lemma monotone_monotoneExtension (φ : ℝ≥0 → ℝ≥0) :
    Monotone (NNReal.monotoneExtension φ) := by
  intro x y hxy
  refine iSup₂_le fun r hr ↦ ?_
  exact le_iSup₂_of_le r (hr.trans hxy) le_rfl

private lemma measurable_monotoneExtension (φ : ℝ≥0 → ℝ≥0) :
    Measurable (NNReal.monotoneExtension φ) :=
  (monotone_monotoneExtension φ).measurable

private lemma enorm_initial_le_totalSup {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    ‖Z 0 ω‖ₑ ≤ totalSup Z ω := by
  unfold totalSup
  exact le_iSup (fun t ↦ ‖Z t ω‖ₑ) 0

private lemma totalSup_le_two_mul_max_totalSup_sub {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    totalSup Z ω ≤ 2 * max (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω) ‖Z 0 ω‖ₑ := by
  unfold totalSup
  refine iSup_le fun t ↦ ?_
  calc
    ‖Z t ω‖ₑ = ‖(Z t ω - Z 0 ω) + Z 0 ω‖ₑ := by ring_nf
    _ ≤ ‖Z t ω - Z 0 ω‖ₑ + ‖Z 0 ω‖ₑ := enorm_add_le _ _
    _ ≤ (⨆ t, ‖Z t ω - Z 0 ω‖ₑ) + ‖Z 0 ω‖ₑ := by
      gcongr
      exact le_iSup (fun t ↦ ‖Z t ω - Z 0 ω‖ₑ) t
    _ ≤ max (⨆ t, ‖Z t ω - Z 0 ω‖ₑ) ‖Z 0 ω‖ₑ +
          max (⨆ t, ‖Z t ω - Z 0 ω‖ₑ) ‖Z 0 ω‖ₑ := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = 2 * max (⨆ t, ‖Z t ω - Z 0 ω‖ₑ) ‖Z 0 ω‖ₑ := by
      rw [two_mul]

private lemma totalSup_sub_le_two_mul_totalSup {Ω E : Type*} [NormedAddCommGroup E] (Z : ℝ≥0 → Ω → E) (ω : Ω) :
    totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω ≤ 2 * totalSup Z ω := by
  unfold totalSup
  refine iSup_le fun t ↦ ?_
  calc
    ‖Z t ω - Z 0 ω‖ₑ ≤ ‖Z t ω‖ₑ + ‖Z 0 ω‖ₑ := enorm_sub_le
    _ ≤ (⨆ t, ‖Z t ω‖ₑ) + (⨆ t, ‖Z t ω‖ₑ) := by
      gcongr
      · exact le_iSup (fun t ↦ ‖Z t ω‖ₑ) t
      · exact le_iSup (fun t ↦ ‖Z t ω‖ₑ) 0
    _ = 2 * (⨆ t, ‖Z t ω‖ₑ) := by rw [two_mul]

private lemma monotoneExtension_two_mul_le {c : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hφ : NNReal.HasModerateGrowth φ c)
    {h : ℝ≥0 → ℝ≥0} (h2 : ∀ x : ℝ≥0, φ (2 * x) ≤ h 2 * φ x) (x : ℝ≥0∞) :
    NNReal.monotoneExtension φ (2 * x) ≤
      ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ x := by
  classical
  have hφmono : Monotone φ := hφ.monotone
  rcases eq_or_ne x ⊤ with rfl | hx
  · have h1 : (1 : ℝ≥0∞) ≤ ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast le_max_left (1 : ℝ≥0) (h 2)
    calc
      NNReal.monotoneExtension φ (2 * ⊤) = NNReal.monotoneExtension φ ⊤ := by simp
      _ ≤ ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) * NNReal.monotoneExtension φ ⊤ :=
        le_mul_of_one_le_left' h1
  · have hxfin : x = (x.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
    rw [hxfin]
    have h2x : (2 : ℝ≥0∞) * (x.toNNReal : ℝ≥0∞) = ((2 * x.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      rfl
    rw [h2x, (Kallenberg.monotoneExtension_coe_and_totalSup.{0, 0} hφmono).1 (2 * x.toNNReal),
      (Kallenberg.monotoneExtension_coe_and_totalSup.{0, 0} hφmono).1 x.toNNReal]
    have hle : φ (2 * x.toNNReal) ≤ max 1 (h 2) * φ x.toNNReal := by
      calc
        φ (2 * x.toNNReal) ≤ h 2 * φ x.toNNReal := h2 x.toNNReal
        _ ≤ max 1 (h 2) * φ x.toNNReal := by
          gcongr
          exact le_max_right 1 (h 2)
    exact_mod_cast hle

private lemma adapted_and_cadlag_of_isLocalCharacteristics
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hf : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    Adapted 𝓕 X ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
  obtain ⟨M, hM, -⟩ := hX.exists_isContinuousMartingalePart
  have hsm : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ X t ω i) :=
    fun i ↦ (hM i).isSemimartingale
  have h := Kallenberg.Internal.Semimartingales.JumpWindows.windows hf hsm
  exact ⟨h.1, h.2.1⟩

private lemma adapted_and_cadlag_real_of_isLocalCharacteristics
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} {C : ℝ≥0 → Ω → Fin 1 → Fin 1 → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hf : 𝓕.IsCompleteFor P) (hX : IsLocalCharacteristics 𝓕 P (fun t ω ↦ !₂[Z t ω]) ν C A) :
    Adapted 𝓕 Z ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω := by
  have hvec := adapted_and_cadlag_of_isLocalCharacteristics hf hX
  have hcoord : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  refine ⟨?_, ?_⟩
  · intro t
    have h := hcoord.comp (hvec.1 t)
    convert h using 1
    funext ω
    exact coord0_toLp (Z t ω)
  · refine hvec.2.mono fun ω h ↦ ?_
    have hc := h.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    convert hc using 1
    funext t
    exact (coord0_toLp (Z t ω)).symm

private lemma aemeasurable_monotoneExtension_totalSup
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ} (φ : ℝ≥0 → ℝ≥0)
    (hZad : Adapted 𝓕 Z) (hZcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) :
    AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Z ω)) P := by
  have hZm : ∀ t, AEMeasurable (Z t) P :=
    fun t ↦ ((hZad t).mono (𝓕.le t) le_rfl).aemeasurable
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω :=
    hZcad.mono fun ω h ↦ h.isRightContinuous
  have hTot : AEMeasurable (fun ω ↦ totalSup Z ω) P :=
    Kallenberg.Internal.StochasticCalculus.aemeasurable_totalSup Z hZm hrc
  exact (measurable_monotoneExtension φ).comp_aemeasurable hTot

private lemma characteristicTriple_comp {Ω Ω' : Type*} {d : ℕ}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (π : Ω' → Ω) :
    characteristicTriple (ν ∘ π) (fun t ↦ C t ∘ π) (fun t ↦ A t ∘ π) =
      characteristicTriple ν C A ∘ π := by
  funext ω
  rfl

private lemma measurable_path_coord0 :
    Measurable (fun (Z : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) (t : ℝ≥0) ↦ Z t 0) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable).comp (measurable_pi_apply t)

private lemma measurable_path_iSup_rat_enorm :
    Measurable (fun (v : ℝ≥0 → ℝ) ↦ ⨆ q : ℚ≥0, ‖v (q : ℝ≥0)‖ₑ) := by
  refine Measurable.iSup fun q : ℚ≥0 ↦ ?_
  exact (measurable_pi_apply (q : ℝ≥0)).enorm

private lemma monotoneExtension_totalSup_le {c : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hφ : NNReal.HasModerateGrowth φ c)
    {h : ℝ≥0 → ℝ≥0} (hb : ∀ r x : ℝ≥0, φ (r * x) ≤ h r * φ x)
    {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    NNReal.monotoneExtension φ (totalSup Z ω) ≤
      ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) *
        (NNReal.monotoneExtension φ (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω) +
          NNReal.monotoneExtension φ ‖Z 0 ω‖ₑ) := by
  have hmono : Monotone (NNReal.monotoneExtension φ) := monotone_monotoneExtension φ
  calc
    NNReal.monotoneExtension φ (totalSup Z ω)
        ≤ NNReal.monotoneExtension φ
            (2 * max (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω) ‖Z 0 ω‖ₑ) :=
          hmono (totalSup_le_two_mul_max_totalSup_sub Z ω)
    _ ≤ ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) *
          NNReal.monotoneExtension φ (max (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω) ‖Z 0 ω‖ₑ) :=
        monotoneExtension_two_mul_le hφ (fun x ↦ hb 2 x) _
    _ = ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) *
          max (NNReal.monotoneExtension φ (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω))
            (NNReal.monotoneExtension φ ‖Z 0 ω‖ₑ) := by
        rw [hmono.map_max]
    _ ≤ ((max 1 (h 2) : ℝ≥0) : ℝ≥0∞) *
          (NNReal.monotoneExtension φ (totalSup (fun t ω ↦ Z t ω - Z 0 ω) ω) +
            NNReal.monotoneExtension φ ‖Z 0 ω‖ₑ) := by
        gcongr
        exact max_le (le_add_right le_rfl) (le_add_left le_rfl)

private lemma exists_extension_with_comparison
    {φ : ℝ≥0 → ℝ≥0}
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {K : ℝ≥0}
    (hK : ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
      𝓕.IsCompleteFor P → ∀ X Y : ℝ≥0 → Ω → ℝ,
        IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) (fun t ω ↦ !₂[Y t ω]) → X 0 =ᵐ[P] Y 0 →
        (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) → (∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) →
        ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤
            (K : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ∧
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ≤
            (K : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P)
    {X : ℝ≥0 → Ω → ℝ}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} {C : ℝ≥0 → Ω → Fin 1 → Fin 1 → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)}
    (hXlc : IsLocalCharacteristics 𝓕 P (fun t ω ↦ !₂[X t ω]) ν C A)
    (hXmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) :
    ∃ (Ω₁ : Type u) (m₁ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (𝓖₁ 𝓗₁ : Filtration ℝ≥0 m₁)
      (π₁ : Ω₁ → Ω) (Z₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P₁ ∧
      IsStandardExtensionBy 𝓕 P 𝓖₁ P₁ π₁ ∧
      𝓗₁.IsRightContinuous ∧
      𝓗₁.IsCompleteFor P₁ ∧
      (∀ᵐ ω ∂P₁, Z₁ 0 ω = 0) ∧
      MeasurableSpace.comap (characteristicTriple ν C A ∘ π₁) inferInstance ≤ 𝓗₁ 0 ∧
      IsLocalCharacteristics 𝓗₁ P₁ Z₁ (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁) ∧
      (∀ᵐ ω ∂P₁, IsCadlag fun t ↦ Z₁ t ω 0) ∧
      (∀ᵐ ω ∂P₁, Monotone fun t ↦ Z₁ t ω 0) ∧
      (∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun t ω ↦ X t (π₁ ω) - X 0 (π₁ ω)) ω) ∂P₁ ≤
          (K : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun t ω ↦ Z₁ t ω 0) ω) ∂P₁ ∧
       ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun t ω ↦ Z₁ t ω 0) ω) ∂P₁ ≤
          (K : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun t ω ↦ X t (π₁ ω) - X 0 (π₁ ω)) ω) ∂P₁) := by
  classical
  obtain ⟨Ω₁, m₁, P₁, 𝓖₁, 𝓗₁, π₁, Z₁, hP₁, e₁, hX₁lc_G, hZ₁lc_G, hZ₁0, -, -,
    hH₁r, hH₁c, hle, hH₁0, hZ₁lc_H⟩ :=
    exists_isLocalCharacteristics_hasCondIndepIncrements h𝓕 hXlc
  have hinstP₁ : IsProbabilityMeasure P₁ := hP₁
  have hinstG₁ : 𝓖₁.IsRightContinuous := e₁.isRightContinuous
  have hinstH₁ : 𝓗₁.IsRightContinuous := hH₁r
  let U₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ X t (π₁ ω) - X 0 (π₁ ω)
  let V₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ Z₁ t ω 0
  have hU₁lc_G : IsLocalCharacteristics 𝓖₁ P₁ (fun t ω ↦ !₂[U₁ t ω])
      (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁) := by
    have h := ShapeTransfer.center (𝓕 := 𝓖₁) (P := P₁) e₁.isCompleteFor hX₁lc_G
    rw [show (fun t ω ↦ !₂[U₁ t ω]) =
      (fun t ω ↦ (!₂[X t (π₁ ω)] : EuclideanSpace ℝ (Fin 1)) - !₂[X 0 (π₁ ω)]) by
        funext t ω
        exact (sub_toLp_coord0 (X t (π₁ ω)) (X 0 (π₁ ω))).symm]
    exact h
  have hZ₁lc_G' : IsLocalCharacteristics 𝓖₁ P₁ (fun t ω ↦ !₂[V₁ t ω])
      (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁) := by
    rw [show (fun t ω ↦ !₂[V₁ t ω]) = Z₁ by
      funext t ω
      exact (euclideanOne_eq_toLp_coord0 (Z₁ t ω)).symm]
    exact hZ₁lc_G
  have hTang₁ : IsTangential 𝓖₁ P₁ (fun t ω ↦ !₂[U₁ t ω]) (fun t ω ↦ !₂[V₁ t ω]) :=
    ⟨ν ∘ π₁, fun t ↦ C t ∘ π₁, fun t ↦ A t ∘ π₁, hU₁lc_G, hZ₁lc_G'⟩
  have hXπ₁mono : ∀ᵐ ω ∂P₁, Monotone fun t ↦ X t (π₁ ω) :=
    e₁.measurePreserving.quasiMeasurePreserving.ae hXmono
  have hU₁mono : ∀ᵐ ω ∂P₁, Monotone fun t ↦ U₁ t ω := by
    filter_upwards [hXπ₁mono] with ω hω
    intro s t hst
    dsimp [U₁]
    linarith [hω hst]
  have hV₁mono : ∀ᵐ ω ∂P₁, Monotone fun t ↦ V₁ t ω :=
    ShapeTransfer.mono e₁.isCompleteFor hTang₁ hU₁mono
  have hUV10 : U₁ 0 =ᵐ[P₁] V₁ 0 := by
    filter_upwards [hZ₁0] with ω hω
    dsimp [U₁, V₁]
    rw [hω]
    simp
  have hBound := hK e₁.isCompleteFor U₁ V₁ hTang₁ hUV10 hU₁mono hV₁mono
  have hZ₁_ad_cad := adapted_and_cadlag_of_isLocalCharacteristics hH₁c hZ₁lc_H
  have hV₁cad : ∀ᵐ ω ∂P₁, IsCadlag fun t ↦ V₁ t ω := by
    refine hZ₁_ad_cad.2.mono fun ω h ↦ ?_
    have hc := h.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    convert hc using 1
    funext t
    rfl
  refine ⟨Ω₁, m₁, P₁, 𝓖₁, 𝓗₁, π₁, Z₁, hP₁, e₁, hH₁r, hH₁c, hZ₁0, hH₁0,
    hZ₁lc_H, hV₁cad, hV₁mono, ?_⟩
  simpa [U₁, V₁] using hBound

/-- [kallenberg2021], Corollary 16.24, for increasing processes: Theorem 16.22 remains true for
weakly tangential processes `X` and `Y`, on two filtered probability spaces, if `X_0` and `Y_0` have
the same law. No joint law of the initial value and of the characteristics is needed. -/
theorem exists_lintegral_totalSup_le_of_isWeaklyTangential_of_monotone (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
        {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous],
        𝓕.IsCompleteFor P → 𝓖.IsCompleteFor P' → ∀ (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ),
          IsWeaklyTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) 𝓖 P' (fun t ω ↦ !₂[Y t ω]) → IdentDistrib (X 0) (Y 0) P P' →
            (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) → (∀ᵐ ω ∂P', Monotone fun t ↦ Y t ω) →
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ∧
                ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  obtain ⟨Ku, hKu⟩ := Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isTangential_of_monotone.{u} c
  obtain ⟨Kv, hKv⟩ := Kallenberg.Internal.Semimartingales.exists_lintegral_totalSup_le_of_isTangential_of_monotone.{v} c
  obtain ⟨h, _, hhbound⟩ := Kallenberg.Internal.Semimartingales.exists_forall_hasModerateGrowth_map_mul_le c
  let L : ℝ≥0 := max 1 (Ku * Kv)
  let H : ℝ≥0 := max 1 (h 2)
  let K : ℝ≥0 := H * (L * H + 1)
  refine ⟨K, ?_⟩
  intro φ hφ Ω m P instP 𝓕 instFrc Ω' m' P' instP' 𝓖 instGrc h𝓕 h𝓖 X Y hXY hId0 hXmono hYmono
  obtain ⟨ν, C, A, ν', C', A', hXlc, hYlc, hIdχ⟩ := hXY
  obtain ⟨Ω₁, m₁, P₁, 𝓖₁, 𝓗₁, π₁, Z₁, hP₁, e₁, hH₁r, hH₁c, hZ₁0, hH₁0, hZ₁lc_H,
    hV₁cad, hV₁mono, hBound₁⟩ :=
    exists_extension_with_comparison (φ := φ) (K := Ku) (hK := hKu φ hφ) h𝓕 hXlc hXmono
  obtain ⟨Ω₂, m₂, P₂, 𝓖₂, 𝓗₂, π₂, Z₂, hP₂, e₂, hH₂r, hH₂c, hZ₂0, hH₂0, hZ₂lc_H,
    hV₂cad, hV₂mono, hBound₂⟩ :=
    exists_extension_with_comparison (φ := φ) (K := Kv) (hK := hKv φ hφ) h𝓖 hYlc hYmono
  let Xc : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - X 0 ω
  let Yc : ℝ≥0 → Ω' → ℝ := fun t ω ↦ Y t ω - Y 0 ω
  let U₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ X t (π₁ ω) - X 0 (π₁ ω)
  let U₂ : ℝ≥0 → Ω₂ → ℝ := fun t ω ↦ Y t (π₂ ω) - Y 0 (π₂ ω)
  let V₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω ↦ Z₁ t ω 0
  let V₂ : ℝ≥0 → Ω₂ → ℝ := fun t ω ↦ Z₂ t ω 0
  have hBound₁' : (∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁ ≤
        (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁ ∧
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁ ≤
        (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁) := by
    simpa [U₁, V₁] using hBound₁
  have hBound₂' : (∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂ ≤
        (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂ ∧
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂ ≤
        (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂) := by
    simpa [U₂, V₂] using hBound₂
  have hV₁cad' : ∀ᵐ ω ∂P₁, IsCadlag fun t ↦ V₁ t ω := by
    simpa [V₁] using hV₁cad
  have hV₂cad' : ∀ᵐ ω ∂P₂, IsCadlag fun t ↦ V₂ t ω := by
    simpa [V₂] using hV₂cad
  have hXadcad := adapted_and_cadlag_real_of_isLocalCharacteristics h𝓕 hXlc
  have hYadcad := adapted_and_cadlag_real_of_isLocalCharacteristics h𝓖 hYlc
  have hXc_ad : Adapted 𝓕 Xc := by
    intro t
    exact (hXadcad.1 t).sub ((hXadcad.1 0).mono (𝓕.mono zero_le) le_rfl)
  have hXc_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Xc t ω :=
    hXadcad.2.mono fun ω hω ↦ hω.fun_sub (IsCadlag.const (c := X 0 ω))
  have hYc_ad : Adapted 𝓖 Yc := by
    intro t
    exact (hYadcad.1 t).sub ((hYadcad.1 0).mono (𝓖.mono zero_le) le_rfl)
  have hYc_cad : ∀ᵐ ω ∂P', IsCadlag fun t ↦ Yc t ω :=
    hYadcad.2.mono fun ω hω ↦ hω.fun_sub (IsCadlag.const (c := Y 0 ω))
  have hχ₁m : Measurable (characteristicTriple ν C A) := TripleVersions.measurable hXlc
  have hχ₂m : Measurable (characteristicTriple ν' C' A') := TripleVersions.measurable hYlc
  have hPulledId : IdentDistrib
      (characteristicTriple (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁))
      (characteristicTriple (ν' ∘ π₂) (fun t ↦ C' t ∘ π₂) (fun t ↦ A' t ∘ π₂)) P₁ P₂ := by
    have hm₁ : Measurable (characteristicTriple (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁)) := by
      rw [characteristicTriple_comp (π := π₁)]
      exact hχ₁m.comp e₁.measurePreserving.measurable
    have hm₂ : Measurable (characteristicTriple (ν' ∘ π₂) (fun t ↦ C' t ∘ π₂) (fun t ↦ A' t ∘ π₂)) := by
      rw [characteristicTriple_comp (π := π₂)]
      exact hχ₂m.comp e₂.measurePreserving.measurable
    refine ⟨hm₁.aemeasurable, hm₂.aemeasurable, ?_⟩
    rw [characteristicTriple_comp (π := π₁), characteristicTriple_comp (π := π₂),
      ← Measure.map_map hχ₁m e₁.measurePreserving.measurable,
      ← Measure.map_map hχ₂m e₂.measurePreserving.measurable,
      e₁.measurePreserving.map_eq, e₂.measurePreserving.map_eq, hIdχ.map_eq]
  have hi₁ : Measurable[𝓗₁ 0]
      (characteristicTriple (ν ∘ π₁) (fun t ↦ C t ∘ π₁) (fun t ↦ A t ∘ π₁)) := by
    rw [characteristicTriple_comp (π := π₁)]
    exact Measurable.of_comap_le hH₁0
  have hi₂ : Measurable[𝓗₂ 0]
      (characteristicTriple (ν' ∘ π₂) (fun t ↦ C' t ∘ π₂) (fun t ↦ A' t ∘ π₂)) := by
    rw [characteristicTriple_comp (π := π₂)]
    exact Measurable.of_comap_le hH₂0
  have instP₁ : IsProbabilityMeasure P₁ := hP₁
  have instP₂ : IsProbabilityMeasure P₂ := hP₂
  have instH₁ : 𝓗₁.IsRightContinuous := hH₁r
  have instH₂ : 𝓗₂.IsRightContinuous := hH₂r
  have hZid : IdentDistrib (fun ω t ↦ Z₁ t ω) (fun ω t ↦ Z₂ t ω) P₁ P₂ :=
    TangentCopy.unique hH₁c hH₂c hZ₁lc_H hZ₂lc_H hZ₁0 hZ₂0 hi₁ hi₂ hPulledId
  let u : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞ :=
    fun Z ↦ NNReal.monotoneExtension φ (⨆ q : ℚ≥0, ‖Z (q : ℝ≥0) 0‖ₑ)
  have hu : Measurable u :=
    (measurable_monotoneExtension φ).comp (measurable_path_iSup_rat_enorm.comp measurable_path_coord0)
  have hZcomp : IdentDistrib (u ∘ fun ω t ↦ Z₁ t ω) (u ∘ fun ω t ↦ Z₂ t ω) P₁ P₂ :=
    hZid.comp hu
  have hLawV : (∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂) := by
    have h1 : (fun ω ↦ NNReal.monotoneExtension φ (totalSup V₁ ω)) =ᵐ[P₁]
        (u ∘ fun ω t ↦ Z₁ t ω) := by
      filter_upwards [hV₁cad'] with ω hω
      have htot := Kallenberg.Internal.StochasticCalculus.totalSup_eq_iSup_rat V₁ ω hω.isRightContinuous
      simp [u, V₁, htot]
    have h2 : (fun ω ↦ NNReal.monotoneExtension φ (totalSup V₂ ω)) =ᵐ[P₂]
        (u ∘ fun ω t ↦ Z₂ t ω) := by
      filter_upwards [hV₂cad'] with ω hω
      have htot := Kallenberg.Internal.StochasticCalculus.totalSup_eq_iSup_rat V₂ ω hω.isRightContinuous
      simp [u, V₂, htot]
    calc
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁
          = ∫⁻ ω, u (fun t ↦ Z₁ t ω) ∂P₁ := lintegral_congr_ae h1
      _ = ∫⁻ ω, u (fun t ↦ Z₂ t ω) ∂P₂ := hZcomp.lintegral_eq
      _ = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂ := lintegral_congr_ae h2.symm
  have hφXc : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Xc ω)) P :=
    aemeasurable_monotoneExtension_totalSup φ hXc_ad hXc_cad
  have hφYc : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Yc ω)) P' :=
    aemeasurable_monotoneExtension_totalSup φ hYc_ad hYc_cad
  have hφX : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup X ω)) P :=
    aemeasurable_monotoneExtension_totalSup φ hXadcad.1 hXadcad.2
  have hφY : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Y ω)) P' :=
    aemeasurable_monotoneExtension_totalSup φ hYadcad.1 hYadcad.2
  have hUX : (∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P) := by
    have hfun : (fun ω ↦ NNReal.monotoneExtension φ (totalSup U₁ ω)) =
        (fun ω ↦ NNReal.monotoneExtension φ (totalSup Xc (π₁ ω))) := by
      funext ω
      rfl
    rw [hfun, ← e₁.measurePreserving.map_eq]
    exact (lintegral_map'
      (show AEMeasurable (fun ω => NNReal.monotoneExtension φ (totalSup Xc ω))
          (Measure.map π₁ P₁) by
        simpa [e₁.measurePreserving.map_eq] using hφXc)
      e₁.measurePreserving.measurable.aemeasurable).symm
  have hUY : (∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P') := by
    have hfun : (fun ω ↦ NNReal.monotoneExtension φ (totalSup U₂ ω)) =
        (fun ω ↦ NNReal.monotoneExtension φ (totalSup Yc (π₂ ω))) := by
      funext ω
      rfl
    rw [hfun, ← e₂.measurePreserving.map_eq]
    exact (lintegral_map'
      (show AEMeasurable (fun ω => NNReal.monotoneExtension φ (totalSup Yc ω))
          (Measure.map π₂ P₂) by
        simpa [e₂.measurePreserving.map_eq] using hφYc)
      e₂.measurePreserving.measurable.aemeasurable).symm
  let SX : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
  let SY : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P'
  let RX : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P
  let RY : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P'
  let IX : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ ‖X 0 ω‖ₑ ∂P
  let IY : ℝ≥0∞ := ∫⁻ ω, NNReal.monotoneExtension φ ‖Y 0 ω‖ₑ ∂P'
  have hcenterX : SX ≤ (L : ℝ≥0∞) * SY := by
    calc
      SX = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁ := by rw [hUX]
      _ ≤ (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁ := hBound₁'.1
      _ = (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂ := by rw [hLawV]
      _ ≤ (Ku : ℝ≥0∞) * ((Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂) := by
        gcongr
        exact hBound₂'.2
      _ = ((Ku * Kv : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂ := by
        push_cast
        ring
      _ = ((Ku * Kv : ℝ≥0) : ℝ≥0∞) * SY := by rw [hUY]
      _ ≤ (L : ℝ≥0∞) * SY := by
        gcongr
        exact_mod_cast le_max_right 1 (Ku * Kv)
  have hcenterY : SY ≤ (L : ℝ≥0∞) * SX := by
    calc
      SY = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₂ ω) ∂P₂ := by rw [hUY]
      _ ≤ (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₂ ω) ∂P₂ := hBound₂'.1
      _ = (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup V₁ ω) ∂P₁ := by rw [← hLawV]
      _ ≤ (Kv : ℝ≥0∞) * ((Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁) := by
        gcongr
        exact hBound₁'.2
      _ = ((Ku * Kv : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup U₁ ω) ∂P₁ := by
        push_cast
        ring
      _ = ((Ku * Kv : ℝ≥0) : ℝ≥0∞) * SX := by rw [hUX]
      _ ≤ (L : ℝ≥0∞) * SX := by
        gcongr
        exact_mod_cast le_max_right 1 (Ku * Kv)
  have hIX_eq_IY : IX = IY := by
    let g : ℝ → ℝ≥0∞ := fun x ↦ NNReal.monotoneExtension φ ‖x‖ₑ
    have hg : Measurable g := (measurable_monotoneExtension φ).comp measurable_enorm
    have hcomp := hId0.comp hg
    simpa [IX, IY, g] using hcomp.lintegral_eq
  have hIX_le_RX : IX ≤ RX := by
    calc
      IX = ∫⁻ ω, NNReal.monotoneExtension φ ‖X 0 ω‖ₑ ∂P := rfl
      _ ≤ ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        exact (monotone_monotoneExtension φ) (enorm_initial_le_totalSup X ω)
      _ = RX := rfl
  have hIY_le_RY : IY ≤ RY := by
    calc
      IY = ∫⁻ ω, NNReal.monotoneExtension φ ‖Y 0 ω‖ₑ ∂P' := rfl
      _ ≤ ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
        refine lintegral_mono fun ω ↦ ?_
        exact (monotone_monotoneExtension φ) (enorm_initial_le_totalSup Y ω)
      _ = RY := rfl
  have hIX_le_RY : IX ≤ RY := by
    rw [hIX_eq_IY]
    exact hIY_le_RY
  have hSX_le_HRX : SX ≤ (H : ℝ≥0∞) * RX := by
    calc
      SX = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P := rfl
      _ ≤ ∫⁻ ω, (H : ℝ≥0∞) * NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have hsub := totalSup_sub_le_two_mul_totalSup X ω
        exact (monotone_monotoneExtension φ hsub).trans
          (monotoneExtension_two_mul_le hφ (fun x ↦ hhbound φ hφ 2 x) (totalSup X ω))
      _ = (H : ℝ≥0∞) * RX := lintegral_const_mul'' _ hφX
  have hSY_le_HRY : SY ≤ (H : ℝ≥0∞) * RY := by
    calc
      SY = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P' := rfl
      _ ≤ ∫⁻ ω, (H : ℝ≥0∞) * NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
        refine lintegral_mono fun ω ↦ ?_
        have hsub := totalSup_sub_le_two_mul_totalSup Y ω
        exact (monotone_monotoneExtension φ hsub).trans
          (monotoneExtension_two_mul_le hφ (fun x ↦ hhbound φ hφ 2 x) (totalSup Y ω))
      _ = (H : ℝ≥0∞) * RY := lintegral_const_mul'' _ hφY
  have hφIX : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ ‖X 0 ω‖ₑ) P :=
    ((measurable_monotoneExtension φ).comp measurable_enorm).comp_aemeasurable
      (((hXadcad.1 0).mono (𝓕.le 0) le_rfl).aemeasurable)
  have hφIY : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ ‖Y 0 ω‖ₑ) P' :=
    ((measurable_monotoneExtension φ).comp measurable_enorm).comp_aemeasurable
      (((hYadcad.1 0).mono (𝓖.le 0) le_rfl).aemeasurable)
  have hRX_bound : RX ≤ (H : ℝ≥0∞) * (SX + IX) := by
    calc
      RX = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := rfl
      _ ≤ ∫⁻ ω, (H : ℝ≥0∞) *
            (NNReal.monotoneExtension φ (totalSup Xc ω) +
              NNReal.monotoneExtension φ ‖X 0 ω‖ₑ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        exact monotoneExtension_totalSup_le hφ (fun r x ↦ hhbound φ hφ r x) X ω
      _ = (H : ℝ≥0∞) *
            ∫⁻ ω, (NNReal.monotoneExtension φ (totalSup Xc ω) +
              NNReal.monotoneExtension φ ‖X 0 ω‖ₑ) ∂P :=
        lintegral_const_mul'' _ (hφXc.add hφIX)
      _ = (H : ℝ≥0∞) * (SX + IX) := by
        rw [lintegral_add_left' hφXc]
  have hRY_bound : RY ≤ (H : ℝ≥0∞) * (SY + IY) := by
    calc
      RY = ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := rfl
      _ ≤ ∫⁻ ω, (H : ℝ≥0∞) *
            (NNReal.monotoneExtension φ (totalSup Yc ω) +
              NNReal.monotoneExtension φ ‖Y 0 ω‖ₑ) ∂P' := by
        refine lintegral_mono fun ω ↦ ?_
        exact monotoneExtension_totalSup_le hφ (fun r x ↦ hhbound φ hφ r x) Y ω
      _ = (H : ℝ≥0∞) *
            ∫⁻ ω, (NNReal.monotoneExtension φ (totalSup Yc ω) +
              NNReal.monotoneExtension φ ‖Y 0 ω‖ₑ) ∂P' :=
        lintegral_const_mul'' _ (hφYc.add hφIY)
      _ = (H : ℝ≥0∞) * (SY + IY) := by
        rw [lintegral_add_left' hφYc]
  have hRX_final : RX ≤ (K : ℝ≥0∞) * RY := by
    calc
      RX ≤ (H : ℝ≥0∞) * (SX + IX) := hRX_bound
      _ ≤ (H : ℝ≥0∞) * ((L : ℝ≥0∞) * SY + RY) := by
        gcongr
      _ ≤ (H : ℝ≥0∞) * ((L : ℝ≥0∞) * ((H : ℝ≥0∞) * RY) + RY) := by
        gcongr
      _ = (H : ℝ≥0∞) * (((L : ℝ≥0∞) * (H : ℝ≥0∞) + 1) * RY) := by ring
      _ = (K : ℝ≥0∞) * RY := by
        dsimp [K]
        ring
  have hRY_final : RY ≤ (K : ℝ≥0∞) * RX := by
    have hIY_le_RX : IY ≤ RX := by
      rw [← hIX_eq_IY]
      exact hIX_le_RX
    calc
      RY ≤ (H : ℝ≥0∞) * (SY + IY) := hRY_bound
      _ ≤ (H : ℝ≥0∞) * ((L : ℝ≥0∞) * SX + RX) := by
        gcongr
      _ ≤ (H : ℝ≥0∞) * ((L : ℝ≥0∞) * ((H : ℝ≥0∞) * RX) + RX) := by
        gcongr
      _ = (H : ℝ≥0∞) * (((L : ℝ≥0∞) * (H : ℝ≥0∞) + 1) * RX) := by ring
      _ = (K : ℝ≥0∞) * RX := by
        dsimp [K]
        ring
  exact ⟨hRX_final, hRY_final⟩

end Kallenberg.Internal.Semimartingales
