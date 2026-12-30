/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.LocalMartingales

/-! # Checks of the definition of a semimartingale

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Checks of `IsSemimartingale` -/

section SemimartingaleChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsSemimartingale`: right-continuity of the paths of `X` and `M` is enough. -/
theorem isSemimartingale_iff_isRightContinuous {X : ℝ≥0 → Ω → ℝ} :
    IsSemimartingale 𝓕 P X ↔ Adapted 𝓕 X ∧ (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) ∧ ∃ M A : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) ∧ Adapted 𝓕 A ∧ (∀ᵐ ω ∂P, A 0 ω = 0) ∧
        HasLocallyFiniteVariation P A ∧ Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  constructor
  · rintro ⟨M, A, hD⟩
    have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω := by
      filter_upwards [hD.indistinguishable, hD.isCadlag_martingale, hD.isCadlag_variation] with ω hω hM hA
      have hfun : (fun t ↦ X t ω) = fun t ↦ M t ω + A t ω := funext hω
      rw [hfun]
      exact hM.isRightContinuous.fun_add hA.isRightContinuous
    exact ⟨hD.adapted, hXrc, M, A, hD.isLocalMartingale,
      hD.isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous,
      hD.adapted_variation, hD.zero_variation, hD.hasLocallyFiniteVariation, hD.indistinguishable⟩
  · rintro ⟨hXad, hXrc, M, A, hM, hMrc, hAad, hA0, hAV, hInd⟩
    have hMrcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω :=
      ae_isCadlag_of_isLocalMartingale hM hMrc
    have hArc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω := by
      filter_upwards [hInd, hXrc, hMrc] with ω hω hX hM'
      have hfun : (fun t ↦ A t ω) = fun t ↦ X t ω - M t ω := by
        funext t
        have := hω t
        linarith
      rw [hfun]
      exact hX.fun_sub hM'
    have hAcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω := by
      filter_upwards [hAV, hArc] with ω hV hrc
      exact isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hV hrc
    exact ⟨M, A, ⟨hXad, hM, hMrcad, hAad, hAcad, hA0, hAV, hInd⟩⟩

/-! ### Constant paths and local martingales -/

/-- The constant path at a real number has locally bounded variation. -/
private lemma locallyBoundedVariationOn_const {α : Type*} [LinearOrder α] {s : Set α} (c : ℝ) :
    LocallyBoundedVariationOn (fun _ : α ↦ c) s := by
  intro a b _ _
  have h : eVariationOn (fun _ : α ↦ c) (s ∩ Set.Icc a b) = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro x _ y _
    simp
  show eVariationOn (fun _ : α ↦ c) (s ∩ Set.Icc a b) ≠ ∞
  rw [h]
  exact ENNReal.zero_ne_top

/-- Regular local martingales, and adapted regular processes of locally finite variation with any
initial value, are semi-martingales, and the semi-martingales form a linear space. -/
theorem isSemimartingale_of_isLocalMartingale_and_linear (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsSemimartingale 𝓕 P M) ∧
      (∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyFiniteVariation P A →
        IsSemimartingale 𝓕 P A) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsSemimartingale 𝓕 P Y → ∀ a b : ℝ,
        IsSemimartingale 𝓕 P fun t ω ↦ a * X t ω + b * Y t ω := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM hcad
    refine ⟨M, 0, ?_⟩
    have hMad : Adapted 𝓕 M := fun t ↦ (hM.stronglyAdapted t).measurable
    refine ⟨hMad, hM, hcad, ?_, ?_, ?_, hasLocallyFiniteVariation_zero, ?_⟩
    · exact fun t ↦ measurable_const
    · exact .of_forall fun _ ↦ IsCadlag.const
    · exact .of_forall fun _ ↦ rfl
    · filter_upwards with ω t
      simp
  · intro A hAad hAcad hAV
    refine ⟨fun t ω ↦ A 0 ω, fun t ω ↦ A t ω - A 0 ω, ?_⟩
    have hconstAd : Adapted 𝓕 (fun _ : ℝ≥0 ↦ fun ω ↦ A 0 ω) := by
      intro t
      exact (hAad 0).mono (𝓕.mono zero_le) le_rfl
    refine ⟨hAad, ?_, ?_, hAad.sub hconstAd, ?_, ?_, ?_, ?_⟩
    · exact isLocalMartingale_const_of_stronglyMeasurable (hAad 0).stronglyMeasurable
    · exact .of_forall fun _ ↦ IsCadlag.const
    · filter_upwards [hAcad] with ω hω
      simpa using hω.fun_sub (IsCadlag.const (c := A 0 ω))
    · filter_upwards with ω
      exact sub_self _
    · exact hasLocallyFiniteVariation_sub hAV
        (.of_forall fun ω ↦ locallyBoundedVariationOn_const (α := ℝ≥0) (s := Set.univ) (A 0 ω))
    · filter_upwards with ω t
      ring
  · intro X Y hX hY a b
    obtain ⟨XM, XA, hXD⟩ := hX
    obtain ⟨YM, YA, hYD⟩ := hY
    refine ⟨fun t ω ↦ a * XM t ω + b * YM t ω, fun t ω ↦ a * XA t ω + b * YA t ω, ?_⟩
    have hXM_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ XM t ω :=
      hXD.isCadlag_martingale.mono fun _ h ↦ h.isRightContinuous
    have hYM_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ YM t ω :=
      hYD.isCadlag_martingale.mono fun _ h ↦ h.isRightContinuous
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact (hXD.adapted t).const_mul a |>.add ((hYD.adapted t).const_mul b)
    · have h1 : IsLocalMartingale 𝓕 P (fun t ω ↦ a * XM t ω) :=
        IsLocalMartingale.const_mul hXD.isLocalMartingale a
      have h2 : IsLocalMartingale 𝓕 P (fun t ω ↦ b * YM t ω) :=
        IsLocalMartingale.const_mul hYD.isLocalMartingale b
      have h1rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ a * XM t ω := by
        filter_upwards [hXM_rc] with ω hω
        simpa [Function.comp_def] using hω.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ a * x))
      have h2rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ b * YM t ω := by
        filter_upwards [hYM_rc] with ω hω
        simpa [Function.comp_def] using hω.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ b * x))
      exact IsLocalMartingale.add h𝓕 h1 h2 h1rc h2rc
    · filter_upwards [hXD.isCadlag_martingale, hYD.isCadlag_martingale] with ω h1 h2
      have h1' : IsCadlag fun t ↦ a * XM t ω := by
        simpa [Function.comp_def] using h1.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ a * x))
      have h2' : IsCadlag fun t ↦ b * YM t ω := by
        simpa [Function.comp_def] using h2.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ b * x))
      exact h1'.fun_add h2'
    · intro t
      exact (hXD.adapted_variation t).const_mul a |>.add ((hYD.adapted_variation t).const_mul b)
    · filter_upwards [hXD.isCadlag_variation, hYD.isCadlag_variation] with ω h1 h2
      have h1' : IsCadlag fun t ↦ a * XA t ω := by
        simpa [Function.comp_def] using h1.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ a * x))
      have h2' : IsCadlag fun t ↦ b * YA t ω := by
        simpa [Function.comp_def] using h2.continuous_comp
          (continuous_const.mul continuous_id : Continuous (fun x : ℝ ↦ b * x))
      exact h1'.fun_add h2'
    · filter_upwards [hXD.zero_variation, hYD.zero_variation] with ω h1 h2
      simp [h1, h2]
    · exact hasLocallyFiniteVariation_add
        (hasLocallyFiniteVariation_const_mul hXD.hasLocallyFiniteVariation a)
        (hasLocallyFiniteVariation_const_mul hYD.hasLocallyFiniteVariation b)
    · filter_upwards [hXD.indistinguishable, hYD.indistinguishable] with ω h1 h2 t
      rw [h1 t, h2 t]
      ring

end SemimartingaleChecks

/-! ### Vector-valued paths and processes -/

section VectorHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Adaptiveness is transported by a continuous linear equivalence between Borel spaces. -/
private lemma adapted_continuousLinearEquiv_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    [BorelSpace F] (e : E ≃L[ℝ] F) {X : ℝ≥0 → Ω → E} :
    Adapted 𝓕 X ↔ Adapted 𝓕 (fun t ω ↦ e (X t ω)) := by
  constructor
  · intro hX t
    exact e.continuous.measurable.comp (hX t)
  · intro hX t
    have hcomp : Measurable[𝓕 t] (fun ω ↦ e.symm (e (X t ω))) :=
      e.symm.continuous.measurable.comp (hX t)
    simpa [Function.comp_def, e.symm_apply_apply] using hcomp

/-- A process with values in a finite product of `ℝ` is adapted iff each coordinate is adapted. -/
private lemma adapted_pi_iff {ι : Type*} [Fintype ι] {X : ℝ≥0 → Ω → ι → ℝ} :
    Adapted 𝓕 X ↔ ∀ i, Adapted 𝓕 (fun t ω ↦ X t ω i) := by
  constructor
  · intro h i t
    exact (@measurable_pi_iff Ω ι (fun _ : ι ↦ ℝ) (𝓕 t) _ (fun ω ↦ X t ω)).mp (h t) i
  · intro h t
    exact (@measurable_pi_iff Ω ι (fun _ : ι ↦ ℝ) (𝓕 t) _ (fun ω ↦ X t ω)).mpr fun i ↦ h i t

end VectorHelpers

section LocalMartingaleHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous linear image of a martingale is a martingale. -/
private lemma martingale_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {M : ℝ≥0 → Ω → E}
    (hM : Martingale M 𝓕 P) (T : E →L[ℝ] F) :
    Martingale (fun t ω ↦ T (M t ω)) 𝓕 P := by
  constructor
  · intro t
    exact T.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t)
  · intro i j hij
    have hint : Integrable (M j) P := hM.integrable j
    have hcomp := T.comp_condExp_comm (μ := P) (m := 𝓕 i) (f := M j) hint
    refine hcomp.symm.trans ?_
    filter_upwards [hM.condExp_ae_eq hij] with ω hω
    simp [hω]

/-- A continuous linear image of a local martingale is a local martingale. -/
private lemma isLocalMartingale_comp_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℝ≥0 → Ω → E} (hM : IsLocalMartingale 𝓕 P M) (T : E →L[ℝ] F) :
    IsLocalMartingale 𝓕 P (fun t ω ↦ T (M t ω)) := by
  obtain ⟨σ, hσ, hmart⟩ := hM.exists_localizing
  refine ⟨fun t ↦ T.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), σ, hσ, fun n ↦ ?_⟩
  have h := martingale_comp_continuousLinearMap (hmart n) T
  convert h using 1
  funext t ω
  rw [stoppedProcess_comp, map_sub]

/-- A martingale with values in a finite product of `ℝ` is a martingale iff each coordinate is. -/
private lemma martingale_pi_iff {d : ℕ} {M : ℝ≥0 → Ω → (Fin d → ℝ)} :
    Martingale M 𝓕 P ↔ ∀ i, Martingale (fun t ω ↦ M t ω i) 𝓕 P := by
  constructor
  · intro hM i
    simpa [ContinuousLinearMap.proj_apply] using
      martingale_comp_continuousLinearMap hM (ContinuousLinearMap.proj i)
  · intro hM
    constructor
    · intro t
      have hmeas : Measurable[𝓕 t] (fun ω ↦ M t ω) := by
        refine (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) _ (fun ω ↦ M t ω)).mpr ?_
        intro i
        exact (hM i).stronglyAdapted t |>.measurable
      exact hmeas.stronglyMeasurable
    · intro i j hij
      have hint : Integrable (M j) P := by
        rw [integrable_pi_iff]
        intro k
        exact (hM k).integrable j
      have hcoord : ∀ k, (fun ω ↦ (P[M j | 𝓕 i] ω) k) =ᵐ[P] fun ω ↦ M i ω k := by
        intro k
        have hcomp := (ContinuousLinearMap.proj k).comp_condExp_comm (μ := P) (m := 𝓕 i)
          (f := M j) hint
        refine hcomp.trans ?_
        simpa [Function.comp_def, ContinuousLinearMap.proj_apply] using (hM k).condExp_ae_eq hij
      have hall : ∀ᵐ ω ∂P, ∀ k, (P[M j | 𝓕 i] ω) k = M i ω k := ae_all_iff.mpr hcoord
      filter_upwards [hall] with ω hω
      exact funext hω

/-- A process with values in a finite product of `ℝ` is a local martingale if each coordinate is a
local martingale and all coordinates are almost surely right-continuous. -/
private lemma isLocalMartingale_pi {d : ℕ} {M : ℝ≥0 → Ω → (Fin d → ℝ)}
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hM : ∀ i, IsLocalMartingale 𝓕 P (fun t ω ↦ M t ω i))
    (hrc : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω i) :
    IsLocalMartingale 𝓕 P M := by
  classical
  choose σ hσ hmart using fun i ↦ (hM i).exists_localizing
  have hfin : ∀ s : Finset (Fin d), ∃ κ : ℕ → Ω → WithTop ℝ≥0,
      IsLocalizingSequence 𝓕 κ P ∧ ∀ i ∈ s, ∀ n ω, κ n ω ≤ σ i n ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, isLocalizingSequence_const_top 𝓕 P, by simp⟩
    | insert i s hi ih =>
      obtain ⟨κ, hκ, hle⟩ := ih
      refine ⟨κ ⊓ σ i, hκ.min (hσ i), fun j hj n ω ↦ ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj n ω)
  obtain ⟨τ, hτ, hle⟩ := hfin Finset.univ
  refine ⟨?_, τ, hτ, fun n ↦ ?_⟩
  · intro t
    have hmeas : Measurable[𝓕 t] (fun ω ↦ M t ω) := by
      refine (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) _ (fun ω ↦ M t ω)).mpr ?_
      intro i
      exact (hM i).stronglyAdapted t |>.measurable
    exact hmeas.stronglyMeasurable
  · rw [martingale_pi_iff]
    intro i
    have hi := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_sub_initial_of_le h𝓕 (hrc i)
      (hmart i n) (hτ.isStoppingTime n) (fun ω ↦ hle i (Finset.mem_univ i) n ω)
    convert hi using 1
    funext t ω
    rfl

end LocalMartingaleHelpers

/-! ### Vector-valued semi-martingales -/

section VectorSemimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 20.7: a process in a normed space `E` with coordinates
`e : E ≃L[ℝ] (Fin d → ℝ)` is a vector semi-martingale iff it is adapted and almost surely a sum
`M + A` of a local martingale `M` and an adapted process `A` of locally finite variation, `0` at
time `0`, both with regular paths. -/
theorem isVectorSemimartingale_iff_exists_decomposition (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (e : E ≃L[ℝ] (Fin d → ℝ)) {X : ℝ≥0 → Ω → E} :
    IsVectorSemimartingale 𝓕 P (fun t ω ↦ e (X t ω)) ↔ Adapted 𝓕 X ∧ ∃ M A : ℝ≥0 → Ω → E,
      IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ Adapted 𝓕 A ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) ∧
        (∀ᵐ ω ∂P, A 0 ω = 0) ∧ (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
          Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  constructor
  · intro hVec
    have hDexists : ∀ i : Fin d, ∃ M A : ℝ≥0 → Ω → ℝ,
        IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ e (X t ω) i) M A := fun i ↦ hVec i
    choose M A hD using hDexists
    let Mpi : ℝ≥0 → Ω → (Fin d → ℝ) := fun t ω i ↦ M i t ω
    let Api : ℝ≥0 → Ω → (Fin d → ℝ) := fun t ω i ↦ A i t ω
    have hXad : Adapted 𝓕 X := by
      refine (adapted_continuousLinearEquiv_iff e).mpr ?_
      exact adapted_pi_iff.mpr fun i ↦ (hD i).adapted
    have hMpi_local : IsLocalMartingale 𝓕 P Mpi := by
      refine isLocalMartingale_pi h𝓕 ?_ ?_
      · intro i
        exact (hD i).isLocalMartingale
      · intro i
        exact (hD i).isCadlag_martingale.mono fun ω hω ↦ hω.isRightContinuous
    have hMpi_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Mpi t ω := by
      have hall : ∀ᵐ ω ∂P, ∀ i, IsCadlag fun t ↦ Mpi t ω i :=
        ae_all_iff.mpr fun i ↦ (hD i).isCadlag_martingale
      filter_upwards [hall] with ω hω
      exact isCadlag_pi hω
    have hApi_ad : Adapted 𝓕 Api :=
      adapted_pi_iff.mpr fun i ↦ (hD i).adapted_variation
    have hApi_cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Api t ω := by
      have hall : ∀ᵐ ω ∂P, ∀ i, IsCadlag fun t ↦ Api t ω i :=
        ae_all_iff.mpr fun i ↦ (hD i).isCadlag_variation
      filter_upwards [hall] with ω hω
      exact isCadlag_pi hω
    have hApi_zero : ∀ᵐ ω ∂P, Api 0 ω = 0 := by
      have hall : ∀ᵐ ω ∂P, ∀ i, Api 0 ω i = 0 :=
        ae_all_iff.mpr fun i ↦ (hD i).zero_variation
      filter_upwards [hall] with ω hω
      exact funext hω
    have hApi_var : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ Api t ω) Set.univ := by
      have hall : ∀ᵐ ω ∂P, ∀ i, LocallyBoundedVariationOn (fun t ↦ Api t ω i) Set.univ :=
        ae_all_iff.mpr fun i ↦ (hD i).hasLocallyFiniteVariation
      filter_upwards [hall] with ω hω
      exact locallyBoundedVariationOn_pi_iff.mpr hω
    refine ⟨hXad, fun t ω ↦ e.symm (Mpi t ω), fun t ω ↦ e.symm (Api t ω), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact isLocalMartingale_comp_continuousLinearMap hMpi_local e.symm.toContinuousLinearMap
    · filter_upwards [hMpi_cad] with ω hω
      simpa [Function.comp_def] using hω.continuous_comp e.symm.continuous
    · exact (adapted_continuousLinearEquiv_iff e.symm).mp hApi_ad
    · filter_upwards [hApi_cad] with ω hω
      simpa [Function.comp_def] using hω.continuous_comp e.symm.continuous
    · filter_upwards [hApi_zero] with ω hω
      simp [hω]
    · filter_upwards [hApi_var] with ω hω
      simpa [Function.comp_def] using
        (e.symm.toContinuousLinearMap.lipschitzWith.comp_locallyBoundedVariationOn hω)
    · have hall : ∀ᵐ ω ∂P, ∀ i, ∀ t, e (X t ω) i = Mpi t ω i + Api t ω i :=
        ae_all_iff.mpr fun i ↦ (hD i).indistinguishable
      filter_upwards [hall] with ω hω t
      have hfun : e (X t ω) = Mpi t ω + Api t ω := funext fun i ↦ hω i t
      calc
        X t ω = e.symm (e (X t ω)) := (e.symm_apply_apply (X t ω)).symm
        _ = e.symm (Mpi t ω + Api t ω) := by rw [hfun]
        _ = e.symm (Mpi t ω) + e.symm (Api t ω) := by rw [map_add]
  · rintro ⟨hXad, M, A, hM, hMcad, hAad, hAcad, hA0, hAV, hInd⟩ i
    let T : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    have hdec : IsSemimartingaleDecomposition 𝓕 P (fun t ω ↦ T (X t ω))
        (fun t ω ↦ T (M t ω)) (fun t ω ↦ T (A t ω)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        exact T.continuous.measurable.comp (hXad t)
      · exact isLocalMartingale_comp_continuousLinearMap hM T
      · filter_upwards [hMcad] with ω hω
        exact hω.continuous_comp T.continuous
      · intro t
        exact T.continuous.measurable.comp (hAad t)
      · filter_upwards [hAcad] with ω hω
        exact hω.continuous_comp T.continuous
      · filter_upwards [hA0] with ω hω
        simp [hω]
      · filter_upwards [hAV] with ω hω
        simpa [Function.comp_def] using T.lipschitzWith.comp_locallyBoundedVariationOn hω
      · filter_upwards [hInd] with ω hω t
        simpa [map_add] using congrArg T (hω t)
    exact ⟨fun t ω ↦ T (M t ω), fun t ω ↦ T (A t ω), hdec⟩

end VectorSemimartingales

end Kallenberg.Internal.Semimartingales
