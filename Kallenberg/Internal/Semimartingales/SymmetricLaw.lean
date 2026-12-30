/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.TangentialConstruction
public import Kallenberg.Semimartingales.TangentialMaxima
public import Kallenberg.Internal.Semimartingales.MaximalMoments
-- `import all` for the private `monotone_monotoneExtension`, `adapted_and_cadlag_of_isLocalCharacteristics`, `totalSup_sub_le_two_mul_totalSup`
import all Kallenberg.Internal.Semimartingales.IncreasingLaw
-- `import all` for the private `aemeasurable_totalSup_of_adapted_cadlag`
import all Kallenberg.Internal.Semimartingales.MaximalMoments
import Kallenberg.Internal.Semimartingales.ShapeTransfer
import Kallenberg.Internal.Semimartingales.ModerateGrowth
import Kallenberg.Internal.Semimartingales.TangentCopy
import Kallenberg.Internal.Semimartingales.TripleVersions
import Kallenberg.Internal.Semimartingales.JumpWindows
import Kallenberg.Internal.StochasticCalculus.RunningSupremum

/-! # Auxiliary results: Symmetric maxima on different spaces

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.WeakTangency`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales

/-! ### Elementary properties of `monotoneExtension` -/

/-- The supremum of the norms of a single path, in `[0, ∞]`. -/
private noncomputable def pathSup {E : Type*} [NormedAddCommGroup E] (Z : ℝ≥0 → E) : ℝ≥0∞ :=
  ⨆ t, ‖Z t‖ₑ

/-- Scaling bound for `NNReal.monotoneExtension φ`, extended to `[0, ∞]`. -/
private lemma monotoneExtension_mul_le {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    {h : ℝ≥0 → ℝ≥0} (hh : ∀ r x : ℝ≥0, φ (r * x) ≤ h r * φ x)
    {r : ℝ≥0} (hr : 0 < r) (x : ℝ≥0∞) :
    NNReal.monotoneExtension φ ((r : ℝ≥0∞) * x) ≤
      (h r : ℝ≥0∞) * NNReal.monotoneExtension φ x := by
  by_cases hx : x = ⊤
  · subst hx
    have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
    rw [ENNReal.mul_top hr0]
    unfold NNReal.monotoneExtension
    refine iSup_le fun s => iSup_le fun _ => ?_
    have hsr : s = r * (s / r) := by field_simp
    have hle : φ s ≤ h r * φ (s / r) := by
      have h := hh r (s / r)
      rwa [← hsr] at h
    have hle' : (φ (s / r) : ℝ≥0∞) ≤ NNReal.monotoneExtension φ ⊤ :=
      le_iSup₂_of_le (s / r) le_top le_rfl
    calc
      (φ s : ℝ≥0∞) ≤ (h r * φ (s / r) : ℝ≥0) := by exact_mod_cast hle
      _ = (h r : ℝ≥0∞) * (φ (s / r) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ (h r : ℝ≥0∞) * NNReal.monotoneExtension φ ⊤ := by gcongr
  · have hx' : x = (x.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hx).symm
    rw [hx']
    have hmul : (r : ℝ≥0∞) * (x.toNNReal : ℝ≥0∞) = ((r * x.toNNReal : ℝ≥0) : ℝ≥0∞) := by
      push_cast
      rfl
    rw [hmul]
    have h1 := (Kallenberg.Internal.Semimartingales.monotoneExtension_coe_and_totalSup.{0, 0} hφ).1 (r * x.toNNReal)
    have h2 := (Kallenberg.Internal.Semimartingales.monotoneExtension_coe_and_totalSup.{0, 0} hφ).1 x.toNNReal
    rw [h1, h2]
    have := hh r x.toNNReal
    exact_mod_cast this

/-- Triangle bound for `NNReal.monotoneExtension φ` on a sum in `[0, ∞]`. -/
private lemma monotoneExtension_add_le {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    {h : ℝ≥0 → ℝ≥0} (hh : ∀ r x : ℝ≥0, φ (r * x) ≤ h r * φ x)
    {H : ℝ≥0} (hH : h 2 ≤ H) (a b : ℝ≥0∞) :
    NNReal.monotoneExtension φ (a + b) ≤
      (H : ℝ≥0∞) * (NNReal.monotoneExtension φ a + NNReal.monotoneExtension φ b) := by
  have hφbar : Monotone (NNReal.monotoneExtension φ) := monotone_monotoneExtension φ
  have hab : a + b ≤ (2 : ℝ≥0∞) * max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    calc
      a + b ≤ max a b + max a b := add_le_add h1 h2
      _ = (2 : ℝ≥0∞) * max a b := by rw [two_mul]
  calc
    NNReal.monotoneExtension φ (a + b)
        ≤ NNReal.monotoneExtension φ ((2 : ℝ≥0∞) * max a b) := hφbar hab
    _ ≤ (h 2 : ℝ≥0∞) * NNReal.monotoneExtension φ (max a b) :=
          monotoneExtension_mul_le hφ hh (by norm_num) (max a b)
    _ = (h 2 : ℝ≥0∞) * max (NNReal.monotoneExtension φ a) (NNReal.monotoneExtension φ b) := by
          rw [hφbar.map_max]
    _ ≤ (h 2 : ℝ≥0∞) * (NNReal.monotoneExtension φ a + NNReal.monotoneExtension φ b) := by
          gcongr
          exact max_le (le_add_right le_rfl) (le_add_left le_rfl)
    _ ≤ (H : ℝ≥0∞) * (NNReal.monotoneExtension φ a + NNReal.monotoneExtension φ b) := by
          gcongr

/-- The supremum of the norms of a path is bounded by that of its centring plus its initial value.
-/
private lemma pathSup_le_pathSup_sub_zero_add {E : Type*} [NormedAddCommGroup E] (Z : ℝ≥0 → E) :
    pathSup Z ≤ pathSup (fun t ↦ Z t - Z 0) + ‖Z 0‖ₑ := by
  unfold pathSup
  refine iSup_le fun t => ?_
  have h1 : ‖Z t‖ₑ ≤ ‖Z t - Z 0‖ₑ + ‖Z 0‖ₑ := by
    have h := enorm_add_le (Z t - Z 0) (Z 0)
    have heq : (Z t - Z 0) + Z 0 = Z t := by abel
    rwa [heq] at h
  have h2 : ‖Z t - Z 0‖ₑ ≤ ⨆ s, ‖Z s - Z 0‖ₑ :=
    le_iSup (fun s => ‖Z s - Z 0‖ₑ) t
  calc
    ‖Z t‖ₑ ≤ ‖Z t - Z 0‖ₑ + ‖Z 0‖ₑ := h1
    _ ≤ (⨆ s, ‖Z s - Z 0‖ₑ) + ‖Z 0‖ₑ := by gcongr

/-- Scaling of `NNReal.monotoneExtension φ` applied to the supremum of a centred path. -/
private lemma monotoneExtension_pathSup_sub_zero_le {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    {h : ℝ≥0 → ℝ≥0} (hh : ∀ r x : ℝ≥0, φ (r * x) ≤ h r * φ x)
    {H : ℝ≥0} (hH : h 2 ≤ H) (Z : ℝ≥0 → E) :
    NNReal.monotoneExtension φ (pathSup (fun t ↦ Z t - Z 0)) ≤
      (H : ℝ≥0∞) * NNReal.monotoneExtension φ (pathSup Z) := by
  calc
    NNReal.monotoneExtension φ (pathSup (fun t ↦ Z t - Z 0))
        ≤ NNReal.monotoneExtension φ ((2 : ℝ≥0∞) * pathSup Z) :=
          monotone_monotoneExtension φ (by
            simpa [pathSup, totalSup] using
              (totalSup_sub_le_two_mul_totalSup (Ω := Unit) (fun t (_ : Unit) => Z t) ()))
    _ ≤ (h 2 : ℝ≥0∞) * NNReal.monotoneExtension φ (pathSup Z) :=
          monotoneExtension_mul_le hφ hh (by norm_num) (pathSup Z)
    _ ≤ (H : ℝ≥0∞) * NNReal.monotoneExtension φ (pathSup Z) := by gcongr

/-- Triangle inequality for `NNReal.monotoneExtension φ` applied to the supremum of a path. -/
private lemma monotoneExtension_pathSup_le_add {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ≥0 → ℝ≥0} (hφ : Monotone φ)
    {h : ℝ≥0 → ℝ≥0} (hh : ∀ r x : ℝ≥0, φ (r * x) ≤ h r * φ x)
    {H : ℝ≥0} (hH : h 2 ≤ H) (Z : ℝ≥0 → E) :
    NNReal.monotoneExtension φ (pathSup Z) ≤
      (H : ℝ≥0∞) * (NNReal.monotoneExtension φ (pathSup (fun t ↦ Z t - Z 0))
        + NNReal.monotoneExtension φ (‖Z 0‖ₑ)) := by
  calc
    NNReal.monotoneExtension φ (pathSup Z)
        ≤ NNReal.monotoneExtension φ (pathSup (fun t ↦ Z t - Z 0) + ‖Z 0‖ₑ) :=
          monotone_monotoneExtension φ (pathSup_le_pathSup_sub_zero_add Z)
    _ ≤ (H : ℝ≥0∞) * (NNReal.monotoneExtension φ (pathSup (fun t ↦ Z t - Z 0))
          + NNReal.monotoneExtension φ (‖Z 0‖ₑ)) :=
          monotoneExtension_add_le hφ hh hH _ _

/-! ### Rational suprema and measurability -/

/-- The supremum of the norms of a path along rational times, in `[0, ∞]`. -/
private noncomputable def ratSup {E : Type*} [NormedAddCommGroup E] (Z : ℝ≥0 → E) : ℝ≥0∞ :=
  ⨆ q : ℚ≥0, ‖Z (q : ℝ≥0)‖ₑ

/-- The functional `φ̄` applied to the rational norm supremum of a path. -/
private noncomputable def ratFun (φ : ℝ≥0 → ℝ≥0) {E : Type*} [NormedAddCommGroup E]
    (Z : ℝ≥0 → E) : ℝ≥0∞ :=
  NNReal.monotoneExtension φ (ratSup Z)

/-- The rational norm supremum is measurable on the path space. -/
private lemma measurable_ratSup {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] : Measurable (ratSup (E := E)) := by
  unfold ratSup
  refine Measurable.iSup fun q : ℚ≥0 => ?_
  exact measurable_enorm.comp (measurable_pi_apply (q : ℝ≥0))

/-- The functional `φ̄` restricted to rational norm suprema is measurable on the path space. -/
private lemma measurable_ratFun {φ : ℝ≥0 → ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] : Measurable (ratFun φ (E := E)) :=
  (monotone_monotoneExtension φ).measurable.comp measurable_ratSup

/-- For a right-continuous path, the rational norm supremum equals the norm supremum. -/
private lemma ratSup_eq_pathSup {E : Type*} [NormedAddCommGroup E] (Z : ℝ≥0 → E)
    (hrc : IsRightContinuous fun t ↦ ‖Z t‖) : ratSup Z = pathSup Z := by
  have hrat := Kallenberg.Internal.StochasticCalculus.totalSup_eq_iSup_rat
    (fun t (_ : Unit) ↦ ‖Z t‖) () (by simpa using hrc)
  have h1 : totalSup (fun t (_ : Unit) ↦ ‖Z t‖) () = pathSup Z := by
    unfold totalSup pathSup
    exact iSup_congr fun t => by simp
  rw [h1] at hrat
  unfold ratSup
  rw [hrat]
  exact iSup_congr fun q => by simp

/-- Almost everywhere, the rational functional equals `φ̄` evaluated at the total supremum. -/
private lemma ratFun_path_ae_eq_monotoneExtension_totalSup
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω} {Z : ℝ≥0 → Ω → E}
    (hZcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) {φ : ℝ≥0 → ℝ≥0} :
    (fun ω ↦ ratFun φ (fun t ↦ Z t ω)) =ᵐ[P]
      fun ω ↦ NNReal.monotoneExtension φ (totalSup Z ω) := by
  filter_upwards [hZcad] with ω hω
  have hrc : IsRightContinuous fun t ↦ ‖Z t ω‖ := hω.isRightContinuous.continuous_comp continuous_norm
  have h := ratSup_eq_pathSup (fun t ↦ Z t ω) hrc
  have htot : totalSup Z ω = pathSup (fun t ↦ Z t ω) := rfl
  unfold ratFun
  rw [h, ← htot]

/-- Applying `φ̄` to the total supremum of a semi-martingale is almost surely measurable. -/
private lemma aemeasurable_monotoneExtension_totalSup
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {φ : ℝ≥0 → ℝ≥0} (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalCharacteristics 𝓕 P Z ν C A) :
    AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Z ω)) P := by
  obtain ⟨hZad, hZcad⟩ := adapted_and_cadlag_of_isLocalCharacteristics h𝓕 hZ
  have hU : AEMeasurable (totalSup Z) P :=
    MaximalMoments.aemeasurable_totalSup_of_adapted_cadlag hZad hZcad
  exact (monotone_monotoneExtension φ).measurable.comp_aemeasurable hU

/-- The map `x ↦ φ̄(‖x‖)` is measurable. -/
private lemma measurable_monotoneExtension_enorm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (φ : ℝ≥0 → ℝ≥0) :
    Measurable fun x : E ↦ NNReal.monotoneExtension φ (‖x‖ₑ) :=
  (monotone_monotoneExtension φ).measurable.comp measurable_enorm

/-! ### One-sided comparison -/

/-- One-sided comparison of the maximal-moment integrals under weak tangency, with explicit
constants for the two ambient universes. -/
private lemma lintegral_totalSup_le_of_isWeaklyTangential_aux
    {c : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (hφ : NNReal.HasModerateGrowth φ c)
    {h : ℝ≥0 → ℝ≥0}
    (hhbound : ∀ ψ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth ψ c → ∀ r x : ℝ≥0, ψ (r * x) ≤ h r * ψ x)
    {Ku Kv L H : ℝ≥0} (hL2 : Ku * Kv ≤ L) (hH2 : h 2 ≤ H)
    (hKu : ∀ ψ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth ψ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ (d : ℕ)
        (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsTangential 𝓕 P X Y → X 0 =ᵐ[P] Y 0 →
          IsLocallySymmetric 𝓕 P X →
            ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup X ω) ∂P ≤
              (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup Y ω) ∂P ∧
            ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup Y ω) ∂P ≤
              (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup X ω) ∂P)
    (hKv : ∀ ψ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth ψ c →
      ∀ {Ω : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P → ∀ (d : ℕ)
        (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsTangential 𝓕 P X Y → X 0 =ᵐ[P] Y 0 →
          IsLocallySymmetric 𝓕 P X →
            ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup X ω) ∂P ≤
              (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup Y ω) ∂P ∧
            ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup Y ω) ∂P ≤
              (Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension ψ (totalSup X ω) ∂P)
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (h𝓖 : 𝓖.IsCompleteFor P') (d : ℕ)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
    (hw : IsWeaklyTangential 𝓕 P X 𝓖 P' Y) (hX0Y0 : IdentDistrib (X 0) (Y 0) P P')
    (hXloc : IsLocallySymmetric 𝓕 P X) :
    ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤
      (H * (L * H + 1) : ℝ≥0) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
  classical
  have hYloc : IsLocallySymmetric 𝓖 P' Y := ShapeTransfer.symm h𝓕 h𝓖 hw hXloc
  obtain ⟨νX, CX, hLX0, hsymX⟩ := hXloc
  obtain ⟨νY, CY, hLY0, hsymY⟩ := hYloc
  have hIdTriple : IdentDistrib (characteristicTriple νX CX (fun _ _ ↦ 0))
      (characteristicTriple νY CY (fun _ _ ↦ 0)) P P' :=
    (IsLocalCharacteristics_isWeaklyTangential_iff h𝓕 hLX0 h𝓖 hLY0).mp hw
  -- Extensions carrying conditionally independent-increment copies of `X` and `Y`
  obtain ⟨Ω₁, m₁, P₁, 𝓖₁, 𝓗₁, π₁, W₁, hP₁, e₁, hXp₁G, hW₁G, hW₁0, _, _, hH₁rc, hH₁c, _, hχH₁, hW₁H⟩ :=
    exists_isLocalCharacteristics_hasCondIndepIncrements h𝓕 hLX0
  obtain ⟨Ω₂, m₂, P₂, 𝓖₂, 𝓗₂, π₂, W₂, hP₂, e₂, hYp₂G, hW₂G, hW₂0, _, _, hH₂rc, hH₂c, _, hχH₂, hW₂H⟩ :=
    exists_isLocalCharacteristics_hasCondIndepIncrements h𝓖 hLY0
  let instP₁ : IsProbabilityMeasure P₁ := hP₁
  let instP₂ : IsProbabilityMeasure P₂ := hP₂
  let instGr₁ : 𝓖₁.IsRightContinuous := e₁.isRightContinuous
  let instGr₂ : 𝓖₂.IsRightContinuous := e₂.isRightContinuous
  let instHr₁ : 𝓗₁.IsRightContinuous := hH₁rc
  let instHr₂ : 𝓗₂.IsRightContinuous := hH₂rc
  -- Centred processes on the original spaces
  let Xc : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X t ω - X 0 ω
  let Yc : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Y t ω - Y 0 ω
  have hXc : IsLocalCharacteristics 𝓕 P Xc νX CX (fun _ _ ↦ 0) :=
    ShapeTransfer.center h𝓕 hLX0
  have hYc : IsLocalCharacteristics 𝓖 P' Yc νY CY (fun _ _ ↦ 0) :=
    ShapeTransfer.center h𝓖 hLY0
  -- Centred pulled originals on the extensions
  let Xc₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Xc t (π₁ ω)
  let Yc₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Yc t (π₂ ω)
  have hXc₁G : IsLocalCharacteristics 𝓖₁ P₁ Xc₁
      (fun ω ↦ νX (π₁ ω)) (fun t ω ↦ CX t (π₁ ω)) (fun _ _ ↦ 0) :=
    ShapeTransfer.center e₁.isCompleteFor hXp₁G
  have hYc₂G : IsLocalCharacteristics 𝓖₂ P₂ Yc₂
      (fun ω ↦ νY (π₂ ω)) (fun t ω ↦ CY t (π₂ ω)) (fun _ _ ↦ 0) :=
    ShapeTransfer.center e₂.isCompleteFor hYp₂G
  have hXsym₁ : ∀ᵐ ω ∂P₁,
      ((fun ω ↦ νX (π₁ ω)) ω).map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, -p.2.val)) =
        ((fun ω ↦ νX (π₁ ω)) ω).map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.val)) := by
    have h := e₁.measurePreserving.quasiMeasurePreserving.ae_eq_comp hsymX
    simpa [Filter.EventuallyEq, Function.comp_def] using h
  have hYsym₂ : ∀ᵐ ω ∂P₂,
      ((fun ω ↦ νY (π₂ ω)) ω).map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, -p.2.val)) =
        ((fun ω ↦ νY (π₂ ω)) ω).map (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1, p.2.val)) := by
    have h := e₂.measurePreserving.quasiMeasurePreserving.ae_eq_comp hsymY
    simpa [Filter.EventuallyEq, Function.comp_def] using h
  have hXc₁Loc : IsLocallySymmetric 𝓖₁ P₁ Xc₁ :=
    ⟨fun ω ↦ νX (π₁ ω), fun t ω ↦ CX t (π₁ ω), hXc₁G, hXsym₁⟩
  have hYc₂Loc : IsLocallySymmetric 𝓖₂ P₂ Yc₂ :=
    ⟨fun ω ↦ νY (π₂ ω), fun t ω ↦ CY t (π₂ ω), hYc₂G, hYsym₂⟩
  -- Tangentiality of centred originals with their companions
  have hTang₁ : IsTangential 𝓖₁ P₁ Xc₁ W₁ :=
    ⟨fun ω ↦ νX (π₁ ω), fun t ω ↦ CX t (π₁ ω), fun _ _ ↦ 0, hXc₁G, hW₁G⟩
  have hInit₁ : Xc₁ 0 =ᵐ[P₁] W₁ 0 := by
    have h0 : Xc₁ 0 =ᵐ[P₁] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      have hzero : ∀ ω : Ω₁, Xc₁ 0 ω = (0 : EuclideanSpace ℝ (Fin d)) :=
        fun ω => sub_self (X 0 (π₁ ω))
      simpa [Filter.EventuallyEq] using Filter.Eventually.of_forall hzero
    have hW₁0' : W₁ 0 =ᵐ[P₁] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      simpa [Filter.EventuallyEq] using hW₁0
    exact h0.trans hW₁0'.symm
  have hTang₂ : IsTangential 𝓖₂ P₂ Yc₂ W₂ :=
    ⟨fun ω ↦ νY (π₂ ω), fun t ω ↦ CY t (π₂ ω), fun _ _ ↦ 0, hYc₂G, hW₂G⟩
  have hInit₂ : Yc₂ 0 =ᵐ[P₂] W₂ 0 := by
    have h0 : Yc₂ 0 =ᵐ[P₂] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      have hzero : ∀ ω : Ω₂, Yc₂ 0 ω = (0 : EuclideanSpace ℝ (Fin d)) :=
        fun ω => sub_self (Y 0 (π₂ ω))
      simpa [Filter.EventuallyEq] using Filter.Eventually.of_forall hzero
    have hW₂0' : W₂ 0 =ᵐ[P₂] fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
      simpa [Filter.EventuallyEq] using hW₂0
    exact h0.trans hW₂0'.symm
  obtain ⟨hK1a, _⟩ := hKu φ hφ e₁.isCompleteFor d Xc₁ W₁ hTang₁ hInit₁ hXc₁Loc
  obtain ⟨hK2a, _⟩ := hKv φ hφ e₂.isCompleteFor d Yc₂ W₂ hTang₂ hInit₂ hYc₂Loc
  -- Law of the two companions
  have hχXmeas : Measurable (characteristicTriple νX CX (fun _ _ ↦ 0)) :=
    TripleVersions.measurable hLX0
  have hχYmeas : Measurable (characteristicTriple νY CY (fun _ _ ↦ 0)) :=
    TripleVersions.measurable hLY0
  have hLaw₁ : IdentDistrib ((characteristicTriple νX CX (fun _ _ ↦ 0)) ∘ π₁)
      (characteristicTriple νX CX (fun _ _ ↦ 0)) P₁ P := by
    refine ⟨(hχXmeas.comp e₁.measurePreserving.measurable).aemeasurable, hχXmeas.aemeasurable, ?_⟩
    rw [← Measure.map_map hχXmeas e₁.measurePreserving.measurable, e₁.measurePreserving.map_eq]
  have hLaw₂ : IdentDistrib ((characteristicTriple νY CY (fun _ _ ↦ 0)) ∘ π₂)
      (characteristicTriple νY CY (fun _ _ ↦ 0)) P₂ P' := by
    refine ⟨(hχYmeas.comp e₂.measurePreserving.measurable).aemeasurable, hχYmeas.aemeasurable, ?_⟩
    rw [← Measure.map_map hχYmeas e₂.measurePreserving.measurable, e₂.measurePreserving.map_eq]
  have hIdW : IdentDistrib
      (characteristicTriple (fun ω ↦ νX (π₁ ω)) (fun t ω ↦ CX t (π₁ ω)) (fun _ _ ↦ 0))
      (characteristicTriple (fun ω ↦ νY (π₂ ω)) (fun t ω ↦ CY t (π₂ ω)) (fun _ _ ↦ 0)) P₁ P₂ := by
    have h := hLaw₁.trans (hIdTriple.trans hLaw₂.symm)
    have hf₁ : (fun x => (νX (π₁ x), fun t => CX t (π₁ x), fun _ => (0 : EuclideanSpace ℝ (Fin d)))) =
        characteristicTriple (fun ω ↦ νX (π₁ ω)) (fun t ω ↦ CX t (π₁ ω)) (fun _ _ ↦ 0) := by
      funext x
      rfl
    have hf₂ : (fun x => (νY (π₂ x), fun t => CY t (π₂ x), fun _ => (0 : EuclideanSpace ℝ (Fin d)))) =
        characteristicTriple (fun ω ↦ νY (π₂ ω)) (fun t ω ↦ CY t (π₂ ω)) (fun _ _ ↦ 0) := by
      funext x
      rfl
    rw [← hf₁, ← hf₂]
    exact h
  have hχW₁ : Measurable[𝓗₁ 0]
      (characteristicTriple (fun ω ↦ νX (π₁ ω)) (fun t ω ↦ CX t (π₁ ω)) (fun _ _ ↦ 0)) := by
    rw [measurable_iff_comap_le]
    exact hχH₁
  have hχW₂ : Measurable[𝓗₂ 0]
      (characteristicTriple (fun ω ↦ νY (π₂ ω)) (fun t ω ↦ CY t (π₂ ω)) (fun _ _ ↦ 0)) := by
    rw [measurable_iff_comap_le]
    exact hχH₂
  have hWlaw : IdentDistrib (fun ω t ↦ W₁ t ω) (fun ω t ↦ W₂ t ω) P₁ P₂ :=
    TangentCopy.unique hH₁c hH₂c hW₁H hW₂H hW₁0 hW₂0 hχW₁ hχW₂ hIdW
  -- Equality of the companion costs
  have hW₁cad : ∀ᵐ ω ∂P₁, IsCadlag fun t ↦ W₁ t ω :=
    (adapted_and_cadlag_of_isLocalCharacteristics hH₁c hW₁H).2
  have hW₂cad : ∀ᵐ ω ∂P₂, IsCadlag fun t ↦ W₂ t ω :=
    (adapted_and_cadlag_of_isLocalCharacteristics hH₂c hW₂H).2
  have hCeq_rat : ∫⁻ ω, ratFun φ (fun t ↦ W₁ t ω) ∂P₁ =
      ∫⁻ ω, ratFun φ (fun t ↦ W₂ t ω) ∂P₂ :=
    (hWlaw.comp (measurable_ratFun (φ := φ))).lintegral_eq
  have hCeq : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup W₁ ω) ∂P₁ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup W₂ ω) ∂P₂ := by
    have h1 := lintegral_congr_ae (ratFun_path_ae_eq_monotoneExtension_totalSup hW₁cad (φ := φ))
    have h2 := lintegral_congr_ae (ratFun_path_ae_eq_monotoneExtension_totalSup hW₂cad (φ := φ))
    rw [← h1, ← h2]
    exact hCeq_rat
  -- Projection transfer of the centred original costs
  have hXc_ae : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Xc ω)) P :=
    aemeasurable_monotoneExtension_totalSup h𝓕 hXc
  have hYc_ae : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Yc ω)) P' :=
    aemeasurable_monotoneExtension_totalSup h𝓖 hYc
  have hD1 : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc₁ ω) ∂P₁ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P := by
    have hfmap : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Xc ω))
        (Measure.map π₁ P₁) := by
      rw [e₁.measurePreserving.map_eq]
      exact hXc_ae
    have h := lintegral_map' (μ := P₁) (g := π₁)
      (f := fun ω ↦ NNReal.monotoneExtension φ (totalSup Xc ω))
      hfmap e₁.measurePreserving.measurable.aemeasurable
    rw [e₁.measurePreserving.map_eq] at h
    have hcomp : (fun ω : Ω₁ => NNReal.monotoneExtension φ (totalSup Xc₁ ω)) =
        fun ω : Ω₁ => NNReal.monotoneExtension φ (totalSup Xc (π₁ ω)) := by
      funext ω
      rfl
    rw [hcomp]
    exact h.symm
  have hD2 : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂ =
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P' := by
    have hfmap : AEMeasurable (fun ω ↦ NNReal.monotoneExtension φ (totalSup Yc ω))
        (Measure.map π₂ P₂) := by
      rw [e₂.measurePreserving.map_eq]
      exact hYc_ae
    have h := lintegral_map' (μ := P₂) (g := π₂)
      (f := fun ω ↦ NNReal.monotoneExtension φ (totalSup Yc ω))
      hfmap e₂.measurePreserving.measurable.aemeasurable
    rw [e₂.measurePreserving.map_eq] at h
    have hcomp : (fun ω : Ω₂ => NNReal.monotoneExtension φ (totalSup Yc₂ ω)) =
        fun ω : Ω₂ => NNReal.monotoneExtension φ (totalSup Yc (π₂ ω)) := by
      funext ω
      rfl
    rw [hcomp]
    exact h.symm
  -- Comparison of the centred original costs with factor `L`
  have hDX_le : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc₁ ω) ∂P₁ ≤
      (L : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂ := by
    calc
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc₁ ω) ∂P₁
          ≤ (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup W₁ ω) ∂P₁ := hK1a
      _ = (Ku : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup W₂ ω) ∂P₂ := by rw [hCeq]
      _ ≤ (Ku : ℝ≥0∞) * ((Kv : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂) := by
            gcongr
      _ = ((Ku * Kv : ℝ≥0) : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂ := by
            rw [← mul_assoc, ← ENNReal.coe_mul]
      _ ≤ (L : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂ := by
            gcongr
  have hDX_le' : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P ≤
      (L : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P' := by
    rw [← hD1, ← hD2]
    exact hDX_le
  -- Centred cost bounded by twice the original cost, on the `Y` side
  have hDY_le : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc₂ ω) ∂P₂ ≤
      (H : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
    rw [hD2]
    calc
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P'
          ≤ ∫⁻ ω, (H : ℝ≥0∞) * NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
            refine lintegral_mono fun ω => ?_
            have hpt := monotoneExtension_pathSup_sub_zero_le (φ := φ) hφ.monotone
              (hhbound φ hφ) hH2 (fun t ↦ Y t ω)
            simpa [Yc, totalSup, pathSup] using hpt
      _ = (H : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
            rw [lintegral_const_mul' (H : ℝ≥0∞) _ ENNReal.coe_ne_top]
  have hDY_le' : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P' ≤
      (H : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
    rw [← hD2]
    exact hDY_le
  -- Triangle inequality on the `X` side
  have hA_le : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤
      (H : ℝ≥0∞) * (∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
        + ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P) := by
    calc
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P
          ≤ ∫⁻ ω, (H : ℝ≥0∞) * (NNReal.monotoneExtension φ (totalSup Xc ω)
              + NNReal.monotoneExtension φ (‖X 0 ω‖ₑ)) ∂P := by
            refine lintegral_mono fun ω => ?_
            have hpt := monotoneExtension_pathSup_le_add (φ := φ) hφ.monotone
              (hhbound φ hφ) hH2 (fun t ↦ X t ω)
            simpa [Xc, totalSup, pathSup] using hpt
      _ = (H : ℝ≥0∞) * ∫⁻ ω, (NNReal.monotoneExtension φ (totalSup Xc ω)
              + NNReal.monotoneExtension φ (‖X 0 ω‖ₑ)) ∂P := by
            rw [lintegral_const_mul' (H : ℝ≥0∞) _ ENNReal.coe_ne_top]
      _ = (H : ℝ≥0∞) * (∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
              + ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P) := by
            rw [lintegral_add_left' hXc_ae]
  -- Initial values
  have hInitAEq : ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P =
      ∫⁻ ω, NNReal.monotoneExtension φ (‖Y 0 ω‖ₑ) ∂P' :=
    (hX0Y0.comp (measurable_monotoneExtension_enorm φ)).lintegral_eq
  have hInitA_le : ∫⁻ ω, NNReal.monotoneExtension φ (‖Y 0 ω‖ₑ) ∂P' ≤
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
    refine lintegral_mono fun ω => ?_
    exact monotone_monotoneExtension φ (le_iSup (fun t => ‖Y t ω‖ₑ) 0)
  -- Combine
  have hsum_le : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
        + ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P ≤
      (L : ℝ≥0∞) * ((H : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P')
        + ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
    calc
      ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
            + ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P
          ≤ (L : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Yc ω) ∂P'
              + ∫⁻ ω, NNReal.monotoneExtension φ (‖Y 0 ω‖ₑ) ∂P' := by
            rw [hInitAEq]
            gcongr
      _ ≤ (L : ℝ≥0∞) * ((H : ℝ≥0∞) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P')
              + ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
            gcongr
  have hcoeq : ((H * (L * H + 1) : ℝ≥0) : ℝ≥0∞) =
      (H : ℝ≥0∞) * ((L : ℝ≥0∞) * (H : ℝ≥0∞) + 1) := by
    push_cast
    ring
  calc
    ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P
        ≤ (H : ℝ≥0∞) * (∫⁻ ω, NNReal.monotoneExtension φ (totalSup Xc ω) ∂P
            + ∫⁻ ω, NNReal.monotoneExtension φ (‖X 0 ω‖ₑ) ∂P) := hA_le
    _ ≤ (H : ℝ≥0∞) * ((L : ℝ≥0∞) * ((H : ℝ≥0∞) *
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P')
            + ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P') := by
          exact mul_le_mul_of_nonneg_left hsum_le zero_le
    _ = ((H * (L * H + 1) : ℝ≥0) : ℝ≥0∞) *
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' := by
          rw [hcoeq]
          ring

/-- [kallenberg2021], Corollary 16.24, for locally symmetric processes, here in `ℝᵈ`: Theorem 16.22
remains true for weakly tangential processes `X` and `Y`, on two filtered probability spaces, if
`X_0` and `Y_0` have the same law. If `X` is locally symmetric, so is `Y`. -/
theorem exists_lintegral_totalSup_le_of_isWeaklyTangential_of_isLocallySymmetric (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
        {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'} [𝓖.IsRightContinuous],
        𝓕.IsCompleteFor P → 𝓖.IsCompleteFor P' →
          ∀ (d : ℕ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
            IsWeaklyTangential 𝓕 P X 𝓖 P' Y → IdentDistrib (X 0) (Y 0) P P' → IsLocallySymmetric 𝓕 P X →
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ∧
                ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  obtain ⟨Ku, hKu⟩ := exists_lintegral_totalSup_le_of_isTangential_of_isLocallySymmetric.{u} c
  obtain ⟨Kv, hKv⟩ := exists_lintegral_totalSup_le_of_isTangential_of_isLocallySymmetric.{v} c
  obtain ⟨h, _, hhbound⟩ := exists_forall_hasModerateGrowth_map_mul_le c
  let L : ℝ≥0 := max 1 (Ku * Kv)
  let H : ℝ≥0 := max 1 (h 2)
  refine ⟨H * (L * H + 1), ?_⟩
  intro φ hφ Ω m P instP 𝓕 instFrc Ω' m' P' instP' 𝓖 instFrc' h𝓕 h𝓖 d X Y hw hX0Y0 hXloc
  have hL2 : Ku * Kv ≤ L := le_max_right 1 (Ku * Kv)
  have hH2 : h 2 ≤ H := le_max_right 1 (h 2)
  have hYloc : IsLocallySymmetric 𝓖 P' Y := ShapeTransfer.symm h𝓕 h𝓖 hw hXloc
  have hw' : IsWeaklyTangential 𝓖 P' Y 𝓕 P X := by
    obtain ⟨ν, C, A, ν', C', A', hX, hY, hId⟩ := hw
    exact ⟨ν', C', A', ν, C, A, hY, hX, hId.symm⟩
  have h1 : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤
      (H * (L * H + 1) : ℝ≥0) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' :=
    lintegral_totalSup_le_of_isWeaklyTangential_aux.{u, v} hφ hhbound hL2 hH2 hKu hKv
      h𝓕 h𝓖 d X Y hw hX0Y0 hXloc
  have h2 : ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P' ≤
      (H * (L * H + 1) : ℝ≥0) * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P :=
    lintegral_totalSup_le_of_isWeaklyTangential_aux.{v, u} (Ku := Kv) (Kv := Ku)
      hφ hhbound (by simpa [mul_comm] using hL2) hH2 hKv hKu h𝓖 h𝓕 d Y X hw' hX0Y0.symm hYloc
  exact ⟨h1, h2⟩

end Kallenberg.Internal.Semimartingales
