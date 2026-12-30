/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.RestartPair
public import Kallenberg.Internal.Semimartingales.IncreasingTail
public import Kallenberg.Internal.Semimartingales.SymmetricTail
public import Kallenberg.Internal.Semimartingales.TailAbsorption
public import Kallenberg.Internal.Semimartingales.JumpTail
public import Kallenberg.Internal.Semimartingales.TripleVersions
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.Semimartingales.TraceMax
import Kallenberg.Internal.StochasticCalculus.RunningSupremum
-- `import all` for the private `ae_law`, `fin`, `law`, `measurableSet_fin`
import all Kallenberg.Internal.Semimartingales.RestartPair
-- `import all` for the private `lt_totalSup_iff`
import all Kallenberg.Internal.Semimartingales.TraceMax
-- `import all` for the private `totalSup_toEuclideanOne`, `vec_bang_two_eq_toEuclideanOne`
import all Kallenberg.Internal.Semimartingales.IncreasingTail
-- `import all` for the private `lt_pathSup_of_lt_pathSup_pathJump`, `pathSup`
import all Kallenberg.Internal.Semimartingales.SymmetricTail

/-! # Auxiliary results: Comparison for common initial values

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

namespace MaximalMoments

/-- The set on which an optional time is finite. -/
private abbrev exitSet {Ω : Type u} (τ : Ω → WithTop ℝ≥0) : Set Ω := {ω | τ ω < ⊤}

/-- The conditional law on the event that an optional time is finite. -/
private noncomputable abbrev exitLaw {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω)
    (τ : Ω → WithTop ℝ≥0) : Measure (exitSet τ) :=
  (P (exitSet τ))⁻¹ • P.comap (fun a : exitSet τ ↦ a.val)

/-- The trace of a filtration on the event that an optional time is finite. -/
private abbrev exitFiltration {Ω : Type u} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (exitSet τ)) :=
  𝓕.comap (fun a : exitSet τ ↦ a.val) measurable_subtype_coe

/-- The conditional law of a finite optional time is the normalized restriction to the event that it
is finite. -/
private lemma mul_exitLaw_preimage_eq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Set Ω} (hB : MeasurableSet B) (hBpos : P B ≠ 0)
    (T : Set Ω) :
    P B * (((P B)⁻¹ • P.comap (Subtype.val : B → Ω) : Measure B) (Subtype.val ⁻¹' T)) =
      P (B ∩ T) := by
  have htop : P B ≠ ⊤ := by
    have hle : P B ≤ 1 := by simpa using measure_mono (μ := P) (Set.subset_univ B)
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  rw [Measure.smul_apply, smul_eq_mul]
  have hS : (P.comap (Subtype.val : B → Ω) : Measure B) (Subtype.val ⁻¹' T) = P (B ∩ T) := by
    rw [comap_subtype_coe_apply hB]
    congr 1
    ext ω
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, ha⟩
    · rintro ⟨hωB, hωT⟩
      exact ⟨⟨ω, hωB⟩, hωT, rfl⟩
  rw [hS]
  calc P B * ((P B)⁻¹ * P (B ∩ T)) = (P B * (P B)⁻¹) * P (B ∩ T) := by rw [mul_assoc]
    _ = 1 * P (B ∩ T) := by rw [ENNReal.mul_inv_cancel hBpos htop]
    _ = P (B ∩ T) := one_mul _

/-- The total supremum of a process equals that of its real norm. -/
private lemma totalSup_norm_eq {Ω : Type*} {E : Type*} [NormedAddCommGroup E]
    (X : ℝ≥0 → Ω → E) (ω : Ω) :
    totalSup (fun t ω => ‖X t ω‖) ω = totalSup X ω := by
  unfold totalSup
  refine iSup_congr fun t => ?_
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  congr 1
  rw [← norm_toNNReal, ← norm_toNNReal]
  rw [show ‖‖X t ω‖‖ = ‖X t ω‖ from norm_norm (X t ω)]

/-- The total supremum of an adapted càdlàg process in Euclidean space is almost surely measurable.
-/
private lemma aemeasurable_totalSup_of_adapted_cadlag
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXad : Adapted 𝓕 X)
    (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    AEMeasurable (totalSup X) P := by
  have hM : ∀ t, AEMeasurable (fun ω => ‖X t ω‖) P :=
    fun t => (((hXad t).mono (𝓕.le t) le_rfl).aemeasurable).norm
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => ‖X t ω‖ := by
    filter_upwards [hXcad] with ω hω
    exact hω.isRightContinuous.continuous_comp continuous_norm
  have h := Kallenberg.Internal.StochasticCalculus.aemeasurable_totalSup (fun t ω => ‖X t ω‖) hM hrc
  have htot : totalSup (fun t ω => ‖X t ω‖) = totalSup X := by
    funext ω
    exact totalSup_norm_eq X ω
  rwa [htot] at h

/-- A tangential pair of Euclidean semi-martingales is adapted, with càdlàg paths. -/
private lemma adapted_and_cadlag_of_isTangential
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXY : IsTangential 𝓕 P X Y) :
    Adapted 𝓕 X ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧
      Adapted 𝓕 Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) := by
  obtain ⟨ν, C, A, hX, hY⟩ := hXY
  have get : ∀ {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      IsLocalCharacteristics 𝓕 P Z ν C A →
      Adapted 𝓕 Z ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω := by
    intro Z hZ
    have hZsm : IsVectorSemimartingale 𝓕 P (fun t ω i ↦ Z t ω i) := by
      obtain ⟨M, hM, -⟩ := hZ.exists_isContinuousMartingalePart
      exact fun i ↦ (hM i).isSemimartingale
    obtain ⟨hZad, hZcad, -, -⟩ := JumpWindows.windows h𝓕 hZsm
    exact ⟨hZad, hZcad⟩
  obtain ⟨hXad, hXcad⟩ := get hX
  obtain ⟨hYad, hYcad⟩ := get hY
  exact ⟨hXad, hXcad, hYad, hYcad⟩

/-- The restart of a real monotone path at a stopping time is monotone. -/
private lemma monotone_restart_real {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}
    {ω : Ω} (hX : Monotone fun t ↦ X t ω) :
    Monotone fun t ↦ X t ω - stoppedProcess X τ t ω := by
  intro s t hst
  change X s ω - stoppedProcess X τ s ω ≤ X t ω - stoppedProcess X τ t ω
  cases hτ : τ ω with
  | top =>
      rw [show stoppedProcess X τ s ω = X s ω from stoppedProcess_eq_of_le (by rw [hτ]; exact le_top),
          show stoppedProcess X τ t ω = X t ω from stoppedProcess_eq_of_le (by rw [hτ]; exact le_top)]
      simp
  | coe r =>
      have hs : stoppedProcess X τ s ω = X (min s r) ω := by
        simp only [stoppedProcess, hτ]
        rw [← WithTop.coe_min]
        rfl
      have ht : stoppedProcess X τ t ω = X (min t r) ω := by
        simp only [stoppedProcess, hτ]
        rw [← WithTop.coe_min]
        rfl
      rw [hs, ht]
      by_cases htr : t ≤ r
      · have hsr : s ≤ r := le_trans hst htr
        rw [min_eq_left hsr, min_eq_left htr]
        simp
      · have hrt : r < t := lt_of_not_ge htr
        by_cases hsr : s ≤ r
        · rw [min_eq_left hsr, min_eq_right (le_of_lt hrt)]
          have hmono : X r ω ≤ X t ω := hX (le_of_lt hrt)
          linarith
        · have hrs : r < s := lt_of_not_ge hsr
          rw [min_eq_right (le_of_lt hrs), min_eq_right (le_of_lt hrt)]
          have hmono : X s ω ≤ X t ω := hX hst
          linarith

/-- The common tail estimate for a pair of Euclidean semi-martingales: assuming the restarted
comparison on the event that the exit time is finite, the tail at `3 x` is bounded by the tail at
`x` and the tail of the second process at `b x / 2`, up to `4 b`. -/
private lemma tail_bound_of_exit
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0 : X 0 =ᵐ[P] Y 0)
    (b x : ℝ≥0) (hble : b ≤ 1) (hx : 0 < x)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ)
    (hτprop : ∀ᵐ ω ∂P,
      (τ ω < ⊤ ↔ (x : ℝ≥0∞) < totalSup X ω) ∧
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < τ ω → ‖X t ω‖₊ ≤ x) ∧
      ∀ t : ℝ≥0, τ ω = t → x ≤ ‖X t ω‖₊ ∧
        (0 < t → ‖Function.leftLim (fun s ↦ X s ω) t‖₊ ≤ x))
    (hrestart : P (exitSet τ) ≠ 0 →
      (exitLaw P τ) {a : exitSet τ | (x : ℝ≥0∞) <
          totalSup (fun t (a : exitSet τ) ↦ X t a.val - stoppedProcess X τ t a.val) a} ≤
        3 * (exitLaw P τ) {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
          totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a} +
          4 * (b : ℝ≥0∞)) :
    P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
      4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} +
        6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} := by
  obtain ⟨-, -, -, hYcad⟩ := adapted_and_cadlag_of_isTangential h𝓕 hXY
  have hxle : (x : ℝ≥0∞) ≤ ((3 * x : ℝ≥0) : ℝ≥0∞) := by
    have h : x ≤ 3 * x := by
      calc x = 1 * x := (one_mul x).symm
        _ ≤ 3 * x := by gcongr; norm_num
    exact_mod_cast h
  by_cases hB0 : P (exitSet τ) = 0
  · have hsubset : {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤ᵐ[P] exitSet τ := by
      filter_upwards [hτprop] with ω hτω h3
      exact hτω.1.mpr (lt_of_le_of_lt hxle h3)
    have hP0 : P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} = 0 := by
      apply le_antisymm ?_ zero_le
      exact (measure_mono_ae hsubset).trans (le_of_eq hB0)
    rw [hP0]
    exact zero_le
  · let B := exitSet τ
    let Q := exitLaw P τ
    let RX : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω => X t ω - stoppedProcess X τ t ω
    let RY : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
      fun t ω => Y t ω - stoppedProcess Y τ t ω
    let A1 : Set Ω := {ω | (x : ℝ≥0∞) < totalSup RX ω}
    let A2 : Set Ω := {ω | (x : ℝ≥0∞) <
      totalSup (fun t ω' ↦ pathJump (fun s ↦ X s ω') t) ω}
    let A2Y : Set Ω := {ω | (x : ℝ≥0∞) <
      totalSup (fun t ω' ↦ pathJump (fun s ↦ Y s ω') t) ω}
    let A3 : Set Ω := {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω}
    let AY : Set Ω := {ω | ((b * x : ℝ≥0) : ℝ≥0∞) < totalSup RY ω}
    have hBmeas : MeasurableSet B := RestartPair.measurableSet_fin hτ
    have hkey : {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤ᵐ[P]
        B ∩ (A1 ∪ A2 ∪ A3) := by
      filter_upwards [hτprop, hX0] with ω hτp hX0ω h3
      have hx3 : (x : ℝ≥0∞) < totalSup X ω := lt_of_le_of_lt hxle h3
      have hBω : τ ω < ⊤ := hτp.1.mpr hx3
      refine ⟨hBω, ?_⟩
      by_contra hnotin
      have hnotA1 : ¬ (x : ℝ≥0∞) < totalSup RX ω := by
        intro hA1ω
        exact hnotin (Or.inl (Or.inl hA1ω))
      have hnotA2 : ¬ (x : ℝ≥0∞) <
          totalSup (fun t ω' ↦ pathJump (fun s ↦ X s ω') t) ω := by
        intro hA2ω
        exact hnotin (Or.inl (Or.inr hA2ω))
      have hnotA3 : ¬ ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω := by
        intro hA3ω
        exact hnotin (Or.inr hA3ω)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hBω)
      obtain ⟨t, h3t⟩ := (TraceMax.lt_totalSup_iff X ω (3 * x)).mp h3
      have h3treal : (3 * (x : ℝ)) < ‖X t ω‖ := by
        exact_mod_cast h3t
      have hYle : totalSup Y ω ≤ ((b * x / 2 : ℝ≥0) : ℝ≥0∞) := le_of_not_gt hnotA3
      have hbx : ((b * x / 2 : ℝ≥0) : ℝ≥0∞) ≤ (x : ℝ≥0∞) := by
        have hb1 : b * x / 2 ≤ x := by
          calc b * x / 2 = (b * x) * ((2 : ℝ≥0))⁻¹ := rfl
            _ ≤ (1 * x) * ((2 : ℝ≥0))⁻¹ := by gcongr
            _ = x * ((2 : ℝ≥0))⁻¹ := by rw [one_mul]
            _ ≤ x * 1 := by gcongr; norm_num
            _ = x := mul_one x
        exact_mod_cast hb1
      have hjump : ∀ u : ℝ≥0, ‖pathJump (fun s ↦ X s ω) u‖ ≤ (x : ℝ) := by
        intro u
        have hJle : totalSup (fun t ω' ↦ pathJump (fun s ↦ X s ω') t) ω ≤ (x : ℝ≥0∞) :=
          le_of_not_gt hnotA2
        have hmem : ‖pathJump (fun s ↦ X s ω) u‖ₑ ≤
            totalSup (fun t ω' ↦ pathJump (fun s ↦ X s ω') t) ω :=
          le_iSup (fun t ↦ ‖pathJump (fun s ↦ X s ω) t‖ₑ) u
        have hfin : ‖pathJump (fun s ↦ X s ω) u‖ₑ ≤ (x : ℝ≥0∞) := le_trans hmem hJle
        rw [enorm_eq_nnnorm] at hfin
        exact_mod_cast hfin
      have hXr_le : ‖X r ω‖ ≤ 2 * (x : ℝ) := by
        by_cases hr0 : r = 0
        · subst hr0
          have h0 : ‖X 0 ω‖ ≤ (x : ℝ) := by
            have hinit : ‖X 0 ω‖ₑ ≤ totalSup Y ω := by
              rw [hX0ω]
              exact le_iSup (fun t ↦ ‖Y t ω‖ₑ) 0
            have hbound : ‖X 0 ω‖ₑ ≤ (x : ℝ≥0∞) := le_trans hinit (le_trans hYle hbx)
            rw [enorm_eq_nnnorm] at hbound
            exact_mod_cast hbound
          have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ x)
          linarith
        · have hrpos : 0 < r := pos_iff_ne_zero.mpr hr0
          have hleft' : ‖Function.leftLim (fun s ↦ X s ω) r‖ ≤ (x : ℝ) := by
            exact_mod_cast (hτp.2.2 r hr.symm).2 hrpos
          have hjump' : ‖pathJump (fun s ↦ X s ω) r‖ ≤ (x : ℝ) := hjump r
          have hdecomp : X r ω =
              pathJump (fun s ↦ X s ω) r + Function.leftLim (fun s ↦ X s ω) r := by
            simp [pathJump]
          calc ‖X r ω‖ = ‖pathJump (fun s ↦ X s ω) r +
                Function.leftLim (fun s ↦ X s ω) r‖ := by rw [hdecomp]
            _ ≤ ‖pathJump (fun s ↦ X s ω) r‖ +
                  ‖Function.leftLim (fun s ↦ X s ω) r‖ := norm_add_le _ _
            _ ≤ (x : ℝ) + (x : ℝ) := add_le_add hjump' hleft'
            _ = 2 * (x : ℝ) := by ring
      have hrt : r < t := by
        rcases lt_trichotomy r t with hlt | heq | hgt
        · exact hlt
        · exfalso
          have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
          have hXr' : ‖X r ω‖ ≤ 2 * (x : ℝ) := hXr_le
          rw [heq] at hXr'
          linarith
        · exfalso
          have hbefore := hτp.2.1 t (by rw [← hr]; exact WithTop.coe_lt_coe.mpr hgt)
          have htreal_le : ‖X t ω‖ ≤ (x : ℝ) := by exact_mod_cast hbefore
          have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
          linarith
      have hRXt : RX t ω = X t ω - X r ω := by
        have hmin : min (t : WithTop ℝ≥0) (τ ω) = (r : WithTop ℝ≥0) := by
          rw [← hr]
          exact min_eq_right (WithTop.coe_le_coe.mpr (le_of_lt hrt))
        simp only [RX, stoppedProcess, hmin]
        rfl
      have hRXnorm : (x : ℝ) < ‖RX t ω‖ := by
        rw [hRXt]
        have hrev : ‖X t ω‖ - ‖X r ω‖ ≤ ‖X t ω - X r ω‖ :=
          (le_abs_self _).trans (abs_norm_sub_norm_le (X t ω) (X r ω))
        have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
        linarith
      have hlt : (x : ℝ≥0∞) < totalSup RX ω := by
        have hlx : (x : ℝ≥0∞) < ‖RX t ω‖ₑ := by
          rw [enorm_eq_nnnorm]
          exact_mod_cast hRXnorm
        exact lt_of_lt_of_le hlx (le_iSup (fun u ↦ ‖RX u ω‖ₑ) t)
      exact hnotA1 hlt
    have hAY_sub : AY ⊆ A3 := by
      intro ω hω
      change ((b * x : ℝ≥0) : ℝ≥0∞) < totalSup RY ω at hω
      change ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω
      have hRY_le : totalSup RY ω ≤ 2 * totalSup Y ω := by
        unfold totalSup
        refine iSup_le fun t => ?_
        have h1 : ‖RY t ω‖ₑ ≤ ‖Y t ω‖ₑ + ‖stoppedProcess Y τ t ω‖ₑ := by
          dsimp only [RY]
          exact enorm_sub_le
        have h2 : ‖stoppedProcess Y τ t ω‖ₑ ≤ ⨆ s, ‖Y s ω‖ₑ := by
          dsimp only [stoppedProcess]
          exact le_iSup (fun s ↦ ‖Y s ω‖ₑ) _
        have h3 : ‖Y t ω‖ₑ ≤ ⨆ s, ‖Y s ω‖ₑ := le_iSup (fun s ↦ ‖Y s ω‖ₑ) t
        calc ‖RY t ω‖ₑ ≤ ‖Y t ω‖ₑ + ‖stoppedProcess Y τ t ω‖ₑ := h1
          _ ≤ (⨆ s, ‖Y s ω‖ₑ) + (⨆ s, ‖Y s ω‖ₑ) := add_le_add h3 h2
          _ = 2 * (⨆ s, ‖Y s ω‖ₑ) := by ring
      have h2 : ((b * x : ℝ≥0) : ℝ≥0∞) < 2 * totalSup Y ω := lt_of_lt_of_le hω hRY_le
      have hdiv : ((b * x : ℝ≥0) : ℝ≥0∞) / 2 = ((b * x / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
        norm_num
      have h2' : ((b * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω * 2 := by
        rw [mul_comm (2 : ℝ≥0∞) (totalSup Y ω)] at h2
        exact h2
      rw [← hdiv]
      exact ENNReal.div_lt_of_lt_mul h2'
    have hjumpIncl : A2Y ≤ᵐ[P] A3 := by
      filter_upwards [hYcad] with ω hYcadω hA2
      have hxle' : (x : ℝ≥0∞) <
          Kallenberg.Internal.Semimartingales.SymmetricTail.pathSup
            (fun t ↦ pathJump (fun s ↦ Y s ω) t) := by
        change ω ∈ {ω : Ω | (x : ℝ≥0∞) <
          totalSup (fun t ω' ↦ pathJump (fun s ↦ Y s ω') t) ω} at hA2
        exact hA2
      have hhalf : ((x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω := by
        have h2a : (2 : ℝ≥0∞) * ((x / 2 : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞) := by
          change ((2 : ℝ≥0) : ℝ≥0∞) * ((x / 2 : ℝ≥0) : ℝ≥0∞) = (x : ℝ≥0∞)
          rw [← ENNReal.coe_mul]
          congr 1
          ring
        have h := Kallenberg.Internal.Semimartingales.SymmetricTail.lt_pathSup_of_lt_pathSup_pathJump
          (y := fun t ↦ Y t ω) hYcadω (a := x / 2) ?_
        · exact h
        · rw [h2a]
          exact hxle'
      have hle : ((b * x / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((x / 2 : ℝ≥0) : ℝ≥0∞) := by
        have hb1 : b * x / 2 ≤ x / 2 := by
          calc b * x / 2 = (b * x) * ((2 : ℝ≥0))⁻¹ := rfl
            _ ≤ (1 * x) * ((2 : ℝ≥0))⁻¹ := by gcongr
            _ = x / 2 := by rw [one_mul]; rfl
        exact_mod_cast hb1
      exact lt_of_le_of_lt hle hhalf
    have hP_le : P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
        P (B ∩ A1) + P A2 + P A3 := by
      have h1 : P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
          P (B ∩ (A1 ∪ A2 ∪ A3)) := measure_mono_ae hkey
      refine h1.trans ?_
      have hU : B ∩ (A1 ∪ A2 ∪ A3) = (B ∩ A1) ∪ (B ∩ A2) ∪ (B ∩ A3) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_union]
        tauto
      rw [hU]
      have h2 : P (B ∩ A2) ≤ P A2 := measure_mono Set.inter_subset_right
      have h3 : P (B ∩ A3) ≤ P A3 := measure_mono Set.inter_subset_right
      calc P ((B ∩ A1) ∪ (B ∩ A2) ∪ (B ∩ A3))
          ≤ P ((B ∩ A1) ∪ (B ∩ A2)) + P (B ∩ A3) := measure_union_le _ _
        _ ≤ (P (B ∩ A1) + P (B ∩ A2)) + P (B ∩ A3) := by
            exact add_le_add (measure_union_le _ _) le_rfl
        _ = P (B ∩ A1) + P (B ∩ A2) + P (B ∩ A3) := by rw [add_assoc]
        _ ≤ P (B ∩ A1) + P A2 + P A3 := by
            exact add_le_add (add_le_add le_rfl h2) h3
    have hA1_le : P (B ∩ A1) ≤ 3 * P (B ∩ AY) + 4 * (b : ℝ≥0∞) * P B := by
      have hpreX : (Subtype.val ⁻¹' A1 : Set (exitSet τ)) =
          {a : exitSet τ | (x : ℝ≥0∞) <
            totalSup (fun t (a : exitSet τ) ↦ X t a.val - stoppedProcess X τ t a.val) a} := by
        ext a
        change ((x : ℝ≥0∞) < totalSup RX a.val) ↔
          ((x : ℝ≥0∞) < totalSup (fun t (a : exitSet τ) ↦
            X t a.val - stoppedProcess X τ t a.val) a)
        rfl
      have hpreY : (Subtype.val ⁻¹' AY : Set (exitSet τ)) =
          {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
            totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a} := by
        ext a
        change (((b * x : ℝ≥0) : ℝ≥0∞) < totalSup RY a.val) ↔
          (((b * x : ℝ≥0) : ℝ≥0∞) < totalSup (fun t (a : exitSet τ) ↦
            Y t a.val - stoppedProcess Y τ t a.val) a)
        rfl
      have hstepQ : Q {a : exitSet τ | (x : ℝ≥0∞) <
          totalSup (fun t (a : exitSet τ) ↦ X t a.val - stoppedProcess X τ t a.val) a} ≤
          3 * Q {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
            totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a} +
            4 * (b : ℝ≥0∞) := by
        exact hrestart hB0
      have hmulA1 : P B * Q (Subtype.val ⁻¹' A1) = P (B ∩ A1) := by
        change P B * (((P B)⁻¹ • P.comap (Subtype.val : B → Ω) : Measure B)
          (Subtype.val ⁻¹' A1)) = P (B ∩ A1)
        exact mul_exitLaw_preimage_eq hBmeas hB0 A1
      have hmulAY : P B * Q (Subtype.val ⁻¹' AY) = P (B ∩ AY) := by
        change P B * (((P B)⁻¹ • P.comap (Subtype.val : B → Ω) : Measure B)
          (Subtype.val ⁻¹' AY)) = P (B ∩ AY)
        exact mul_exitLaw_preimage_eq hBmeas hB0 AY
      calc P (B ∩ A1) = P B * Q (Subtype.val ⁻¹' A1) := hmulA1.symm
        _ = P B * Q {a : exitSet τ | (x : ℝ≥0∞) <
              totalSup (fun t (a : exitSet τ) ↦ X t a.val - stoppedProcess X τ t a.val) a} := by
            rw [hpreX]
        _ ≤ P B * (3 * Q {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
              totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a} +
              4 * (b : ℝ≥0∞)) := by gcongr
        _ = 3 * (P B * Q {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
              totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a}) +
              4 * (b : ℝ≥0∞) * P B := by ring
        _ = 3 * P (B ∩ AY) + 4 * (b : ℝ≥0∞) * P B := by
            rw [show P B * Q {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
              totalSup (fun t (a : exitSet τ) ↦ Y t a.val - stoppedProcess Y τ t a.val) a} =
              P (B ∩ AY) from by
                change P B * Q (Subtype.val ⁻¹' AY) = P (B ∩ AY) at hmulAY
                rw [← hpreY]; exact hmulAY]
    have hA2_le : P A2 ≤ 2 * P A3 := by
      have hjumpTail := JumpTail.compare h𝓕 hXY x
      have hPYle : P {ω | (x : ℝ≥0∞) <
          totalSup (fun t ω' ↦ pathJump (fun s ↦ Y s ω') t) ω} ≤ P A3 := by
        have h := measure_mono_ae hjumpIncl
        simpa only [A2Y] using h
      have hmul : 2 * P {ω | (x : ℝ≥0∞) <
          totalSup (fun t ω' ↦ pathJump (fun s ↦ Y s ω') t) ω} ≤ 2 * P A3 := by
        gcongr
      exact hjumpTail.trans hmul
    have hPB_eq : P B = P {ω | (x : ℝ≥0∞) < totalSup X ω} := by
      apply measure_congr
      filter_upwards [hτprop] with ω hω
      exact propext hω.1
    calc P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω}
        ≤ P (B ∩ A1) + P A2 + P A3 := hP_le
      _ ≤ (3 * P (B ∩ AY) + 4 * (b : ℝ≥0∞) * P B) + 2 * P A3 + P A3 := by
          exact add_le_add (add_le_add hA1_le hA2_le) le_rfl
      _ ≤ (3 * P A3 + 4 * (b : ℝ≥0∞) * P B) + 2 * P A3 + P A3 := by
          have hAYle : P (B ∩ AY) ≤ P A3 :=
            measure_mono (Set.inter_subset_right.trans hAY_sub)
          exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAYle (zero_le)) le_rfl)
            le_rfl) le_rfl
      _ = 4 * (b : ℝ≥0∞) * P B + 6 * P A3 := by ring
      _ = 4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} + 6 * P A3 := by rw [hPB_eq]

/-- The tail estimate for a tangential pair of real monotone processes with equal initial values. -/
private lemma tail_bound_monotone
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y : ℝ≥0 → Ω → ℝ}
    (hXY : IsTangential 𝓕 P (fun t ω ↦ (!₂[X t ω] : EuclideanSpace ℝ (Fin 1)))
      fun t ω ↦ (!₂[Y t ω] : EuclideanSpace ℝ (Fin 1)))
    (hX0Y0 : X 0 =ᵐ[P] Y 0)
    (hXmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hYmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω)
    (b x : ℝ≥0) (hble : b ≤ 1) (hx : 0 < x) :
    P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
      4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} +
        6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} := by
  let Xe : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (X t ω)
  let Ye : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (Y t ω)
  have hXe : (fun t ω => (!₂[X t ω] : EuclideanSpace ℝ (Fin 1))) = Xe := by
    funext t ω
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (X t ω)
  have hYe : (fun t ω => (!₂[Y t ω] : EuclideanSpace ℝ (Fin 1))) = Ye := by
    funext t ω
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (Y t ω)
  have hXYe : IsTangential 𝓕 P Xe Ye := by
    rw [← hXe, ← hYe]
    exact hXY
  have hXe0 : Xe 0 =ᵐ[P] Ye 0 := by
    filter_upwards [hX0Y0] with ω hω
    simp [Xe, Ye, hω]
  obtain ⟨hXead, hXecad, -, -⟩ := adapted_and_cadlag_of_isTangential h𝓕 hXYe
  obtain ⟨τ, hτ, hτprop⟩ := TraceMax.exit h𝓕 hXead hXecad x
  have hrestart : P (exitSet τ) ≠ 0 →
      (exitLaw P τ) {a : exitSet τ | (x : ℝ≥0∞) <
          totalSup (fun t (a : exitSet τ) ↦ Xe t a.val - stoppedProcess Xe τ t a.val) a} ≤
        3 * (exitLaw P τ) {a : exitSet τ | ((b * x : ℝ≥0) : ℝ≥0∞) <
          totalSup (fun t (a : exitSet τ) ↦ Ye t a.val - stoppedProcess Ye τ t a.val) a} +
          4 * (b : ℝ≥0∞) := by
    intro hBpos
    let B := exitSet τ
    let Q := exitLaw P τ
    let F := exitFiltration 𝓕 τ
    let RX : ℝ≥0 → B → EuclideanSpace ℝ (Fin 1) :=
      fun t a => Xe t a.val - stoppedProcess Xe τ t a.val
    let RY : ℝ≥0 → B → EuclideanSpace ℝ (Fin 1) :=
      fun t a => Ye t a.val - stoppedProcess Ye τ t a.val
    have hrest : IsProbabilityMeasure Q ∧ F.IsRightContinuous ∧ F.IsCompleteFor Q ∧
        IsTangential F Q RX RY ∧
        (IsLocallySymmetric 𝓕 P Xe → IsLocallySymmetric F Q RX) := by
      have h := RestartPair.restart h𝓕 hXYe hτ hBpos
      simpa only [B, Q, F, RX, RY, exitSet, exitLaw, exitFiltration] using h
    obtain ⟨hQprob, hFrc, hFcplt, hTang, -⟩ := hrest
    let rX : ℝ≥0 → B → ℝ := fun t a => X t a.val - stoppedProcess X τ t a.val
    let rY : ℝ≥0 → B → ℝ := fun t a => Y t a.val - stoppedProcess Y τ t a.val
    have hRX : RX = fun t a => toEuclideanOne (rX t a) := by
      funext t a
      dsimp only [RX, Xe, rX]
      rw [stoppedProcess_comp, Kallenberg.Internal.LevyProcesses.toEuclideanOne_sub]
    have hRY : RY = fun t a => toEuclideanOne (rY t a) := by
      funext t a
      dsimp only [RY, Ye, rY]
      rw [stoppedProcess_comp, Kallenberg.Internal.LevyProcesses.toEuclideanOne_sub]
    have hbangX : (fun t (a : B) => (!₂[rX t a] : EuclideanSpace ℝ (Fin 1))) =
        fun t a => toEuclideanOne (rX t a) := by
      funext t a
      exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (rX t a)
    have hbangY : (fun t (a : B) => (!₂[rY t a] : EuclideanSpace ℝ (Fin 1))) =
        fun t a => toEuclideanOne (rY t a) := by
      funext t a
      exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (rY t a)
    have hTangReal : IsTangential F Q
        (fun t a => (!₂[rX t a] : EuclideanSpace ℝ (Fin 1)))
        (fun t a => (!₂[rY t a] : EuclideanSpace ℝ (Fin 1))) := by
      rw [hbangX, hbangY, ← hRX, ← hRY]
      exact hTang
    have hInitX : ∀ᵐ a : B ∂Q, rX 0 a = 0 := by
      refine Filter.Eventually.of_forall fun a => ?_
      simp [rX, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
    have hInitY : ∀ᵐ a : B ∂Q, rY 0 a = 0 := by
      refine Filter.Eventually.of_forall fun a => ?_
      simp [rY, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
    have hMonoX : ∀ᵐ a : B ∂Q, Monotone fun t ↦ rX t a := by
      have h := RestartPair.ae_law (P := P) (τ := τ)
        (p := fun ω => Monotone fun t ↦ X t ω - stoppedProcess X τ t ω)
        (RestartPair.measurableSet_fin hτ) ?_
      · simpa only [Q, exitLaw, rX, RestartPair.law, RestartPair.fin] using h
      · filter_upwards [hXmono] with ω hω
        exact monotone_restart_real hω
    have hMonoY : ∀ᵐ a : B ∂Q, Monotone fun t ↦ rY t a := by
      have h := RestartPair.ae_law (P := P) (τ := τ)
        (p := fun ω => Monotone fun t ↦ Y t ω - stoppedProcess Y τ t ω)
        (RestartPair.measurableSet_fin hτ) ?_
      · simpa only [Q, exitLaw, rY, RestartPair.law, RestartPair.fin] using h
      · filter_upwards [hYmono] with ω hω
        exact monotone_restart_real hω
    let maximalMomentsInstQProb : IsProbabilityMeasure Q := hQprob
    let maximalMomentsInstFrc : F.IsRightContinuous := hFrc
    have hCompare := IncreasingTail.compare hFcplt hTangReal hInitX hInitY hMonoX hMonoY b x
    change Q {a : B | (x : ℝ≥0∞) < totalSup RX a} ≤
      3 * Q {a : B | ((b * x : ℝ≥0) : ℝ≥0∞) < totalSup RY a} + 4 * (b : ℝ≥0∞)
    rw [hRX, hRY]
    simpa only [IncreasingTail.totalSup_toEuclideanOne] using hCompare
  have hbound := tail_bound_of_exit h𝓕 hXYe hXe0 b x hble hx τ hτ hτprop hrestart
  simpa only [Xe, Ye, IncreasingTail.totalSup_toEuclideanOne] using hbound

/-- The tail estimate for a tangential pair of locally symmetric Euclidean semi-martingales with
equal initial values. -/
private lemma tail_bound_symmetric
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXY : IsTangential 𝓕 P X Y) (hX0Y0 : X 0 =ᵐ[P] Y 0)
    (hXloc : IsLocallySymmetric 𝓕 P X)
    (b x : ℝ≥0) (hble : b ≤ 1) (hx : 0 < x) :
    P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
      4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} +
        6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} := by
  obtain ⟨hXad, hXcad, -, -⟩ := adapted_and_cadlag_of_isTangential h𝓕 hXY
  obtain ⟨τ, hτ, hτprop⟩ := TraceMax.exit h𝓕 hXad hXcad x
  refine tail_bound_of_exit h𝓕 hXY hX0Y0 b x hble hx τ hτ hτprop ?_
  intro hBpos
  let B := exitSet τ
  let Q := exitLaw P τ
  let F := exitFiltration 𝓕 τ
  let RX : ℝ≥0 → B → EuclideanSpace ℝ (Fin d) :=
    fun t a => X t a.val - stoppedProcess X τ t a.val
  let RY : ℝ≥0 → B → EuclideanSpace ℝ (Fin d) :=
    fun t a => Y t a.val - stoppedProcess Y τ t a.val
  have hrest : IsProbabilityMeasure Q ∧ F.IsRightContinuous ∧ F.IsCompleteFor Q ∧
      IsTangential F Q RX RY ∧
      (IsLocallySymmetric 𝓕 P X → IsLocallySymmetric F Q RX) := by
    have h := RestartPair.restart h𝓕 hXY hτ hBpos
    simpa only [B, Q, F, RX, RY, exitSet, exitLaw, exitFiltration] using h
  obtain ⟨hQprob, hFrc, hFcplt, hTang, hSym⟩ := hrest
  have hInitX : ∀ᵐ a : B ∂Q, RX 0 a = 0 := by
    refine Filter.Eventually.of_forall fun a => ?_
    simp [RX, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
  have hInitY : ∀ᵐ a : B ∂Q, RY 0 a = 0 := by
    refine Filter.Eventually.of_forall fun a => ?_
    simp [RY, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time]
  let maximalMomentsInstQProb : IsProbabilityMeasure Q := hQprob
  let maximalMomentsInstFrc : F.IsRightContinuous := hFrc
  have hCompare := SymmetricTail.compare hFcplt hTang hInitX hInitY (hSym hXloc) b x
  change Q {a : B | (x : ℝ≥0∞) < totalSup RX a} ≤
    3 * Q {a : B | ((b * x : ℝ≥0) : ℝ≥0∞) < totalSup RY a} + 4 * (b : ℝ≥0∞)
  exact hCompare

end MaximalMoments

/-- In the increasing-process case of [kallenberg2021], Theorem 16.22, let `X` and `Y` be tangential
real processes with almost surely non-decreasing paths and `X_0 = Y_0` almost surely. For every
nonnegative function `φ` of moderate growth with growth constant `c`, each of `E φ (X*)` and
`E φ (Y*)` is at most `K` times the other, using the monotone extension of `φ` to `[0, ∞]`. The
finite constant `K` depends only on `c`. For a counterexample without equality of the initial
values, see `isTangential_const_one_zero`. -/
theorem exists_lintegral_totalSup_le_of_isTangential_of_monotone (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X Y : ℝ≥0 → Ω → ℝ, IsTangential 𝓕 P (fun t ω ↦ !₂[X t ω]) (fun t ω ↦ !₂[Y t ω]) → X 0 =ᵐ[P] Y 0 →
          (∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) → (∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω) →
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ∧
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  obtain ⟨K, hK⟩ := TailAbsorption.absorb c
  refine ⟨K, ?_⟩
  intro φ hφ Ω m P instP 𝓕 instFrc h𝓕 X Y hXY hX0Y0 hXmono hYmono
  let Xe : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (X t ω)
  let Ye : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω => toEuclideanOne (Y t ω)
  have hXe : (fun t ω => (!₂[X t ω] : EuclideanSpace ℝ (Fin 1))) = Xe := by
    funext t ω
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (X t ω)
  have hYe : (fun t ω => (!₂[Y t ω] : EuclideanSpace ℝ (Fin 1))) = Ye := by
    funext t ω
    exact IncreasingTail.vec_bang_two_eq_toEuclideanOne (Y t ω)
  have hXYe : IsTangential 𝓕 P Xe Ye := by
    rw [← hXe, ← hYe]
    exact hXY
  obtain ⟨hXad, hXcad, hYad, hYcad⟩ := MaximalMoments.adapted_and_cadlag_of_isTangential h𝓕 hXYe
  have hUX : AEMeasurable (totalSup X) P := by
    have h := MaximalMoments.aemeasurable_totalSup_of_adapted_cadlag hXad hXcad
    have htot : totalSup (fun t ω => toEuclideanOne (X t ω)) = totalSup X := by
      funext ω
      exact IncreasingTail.totalSup_toEuclideanOne X ω
    rwa [htot] at h
  have hUY : AEMeasurable (totalSup Y) P := by
    have h := MaximalMoments.aemeasurable_totalSup_of_adapted_cadlag hYad hYcad
    have htot : totalSup (fun t ω => toEuclideanOne (Y t ω)) = totalSup Y := by
      funext ω
      exact IncreasingTail.totalSup_toEuclideanOne Y ω
    rwa [htot] at h
  have hdom : ∀ b x : ℝ≥0, 0 < b → b ≤ 1 → 0 < x →
      P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
        4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} +
          6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} := by
    intro b x _ hble hx
    exact MaximalMoments.tail_bound_monotone h𝓕 hXY hX0Y0 hXmono hYmono b x hble hx
  have hXYrev : IsTangential 𝓕 P (fun t ω => (!₂[Y t ω] : EuclideanSpace ℝ (Fin 1)))
      (fun t ω => (!₂[X t ω] : EuclideanSpace ℝ (Fin 1))) := by
    obtain ⟨ν, C, A, hXlc, hYlc⟩ := hXY
    exact ⟨ν, C, A, hYlc, hXlc⟩
  have hdom' : ∀ b x : ℝ≥0, 0 < b → b ≤ 1 → 0 < x →
      P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} ≤
        4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup Y ω} +
          6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup X ω} := by
    intro b x _ hble hx
    exact MaximalMoments.tail_bound_monotone h𝓕 hXYrev hX0Y0.symm hYmono hXmono b x hble hx
  exact ⟨hK φ hφ (totalSup X) (totalSup Y) hUX hUY hdom,
    hK φ hφ (totalSup Y) (totalSup X) hUY hUX hdom'⟩

/-- [kallenberg2021], Theorem 16.22, for locally symmetric processes, here in `ℝᵈ`: if `X` and `Y`
are tangential and locally symmetric, with `X_0 = Y_0`, then `E φ (X*)` and `E φ (Y*)` are
comparable, in `[0, ∞]`, for every function `φ` of moderate growth. The constant `K` depends only on
the growth constant `c` of `φ`, and not on the dimension. -/
theorem exists_lintegral_totalSup_le_of_isTangential_of_isLocallySymmetric (c : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ φ : ℝ≥0 → ℝ≥0, NNReal.HasModerateGrowth φ c →
      ∀ {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ (d : ℕ) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsTangential 𝓕 P X Y → X 0 =ᵐ[P] Y 0 → IsLocallySymmetric 𝓕 P X →
          ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ∧
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup Y ω) ∂P ≤ K * ∫⁻ ω, NNReal.monotoneExtension φ (totalSup X ω) ∂P := by
  obtain ⟨K, hK⟩ := TailAbsorption.absorb c
  refine ⟨K, ?_⟩
  intro φ hφ Ω m P instP 𝓕 instFrc h𝓕 d X Y hXY hX0Y0 hXloc
  obtain ⟨hXad, hXcad, hYad, hYcad⟩ := MaximalMoments.adapted_and_cadlag_of_isTangential h𝓕 hXY
  have hUX : AEMeasurable (totalSup X) P :=
    MaximalMoments.aemeasurable_totalSup_of_adapted_cadlag hXad hXcad
  have hUY : AEMeasurable (totalSup Y) P :=
    MaximalMoments.aemeasurable_totalSup_of_adapted_cadlag hYad hYcad
  have hdom : ∀ b x : ℝ≥0, 0 < b → b ≤ 1 → 0 < x →
      P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup X ω} ≤
        4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup X ω} +
          6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} := by
    intro b x _ hble hx
    exact MaximalMoments.tail_bound_symmetric h𝓕 hXY hX0Y0 hXloc b x hble hx
  obtain ⟨ν, C, hXlc, hνsym⟩ := hXloc
  have hYlc : MeasureTheory.IsLocalCharacteristics 𝓕 P Y ν C (fun _ _ ↦ 0) :=
    (IsLocalCharacteristics_isTangential_iff h𝓕 hXlc).mp hXY
  have hYX : IsTangential 𝓕 P Y X := ⟨ν, C, fun _ _ ↦ 0, hYlc, hXlc⟩
  have hYloc : IsLocallySymmetric 𝓕 P Y := ⟨ν, C, hYlc, hνsym⟩
  have hdom' : ∀ b x : ℝ≥0, 0 < b → b ≤ 1 → 0 < x →
      P {ω | ((3 * x : ℝ≥0) : ℝ≥0∞) < totalSup Y ω} ≤
        4 * (b : ℝ≥0∞) * P {ω | (x : ℝ≥0∞) < totalSup Y ω} +
          6 * P {ω | ((b * x / 2 : ℝ≥0) : ℝ≥0∞) < totalSup X ω} := by
    intro b x _ hble hx
    exact MaximalMoments.tail_bound_symmetric h𝓕 hYX hX0Y0.symm hYloc b x hble hx
  exact ⟨hK φ hφ (totalSup X) (totalSup Y) hUX hUY hdom,
    hK φ hφ (totalSup Y) (totalSup X) hUY hUX hdom'⟩

end Kallenberg.Internal.Semimartingales
