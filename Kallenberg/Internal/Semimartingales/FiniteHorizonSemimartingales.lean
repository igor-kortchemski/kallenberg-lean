/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.DensityProcessExistence
public import Kallenberg.Internal.Semimartingales.SemimartingaleMeasureChange
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.CadlagPaths
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess

/-! # Preservation of semimartingales when the filtration is complete on finite horizons

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Stopping at a constant time -/

/-- Stopping a process at a constant time `T` is the process `t ↦ X (min t T)`. -/
private lemma stoppedProcess_const_eq_min {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    stoppedProcess X (fun _ : Ω ↦ (T : WithTop ℝ≥0)) = fun t ω ↦ X (min t T) ω := by
  funext t ω
  exact Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply X T t ω

/-- Stopping a process at a constant time preserves adaptedness. -/
private lemma adapted_stoppedProcess_const {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (T : ℝ≥0) :
    Adapted 𝓕 (stoppedProcess X (fun _ : Ω ↦ (T : WithTop ℝ≥0))) := by
  intro t
  rw [stoppedProcess_const_eq_min]
  exact (hX (min t T)).mono (𝓕.mono (min_le_left t T)) le_rfl

/-- Stopping a right-continuous path at a constant time preserves right-continuity. -/
private lemma isRightContinuous_min_const {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) (T : ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 ↦ f (min t T) := by
  simpa only [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply] using
    (Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
      (M := fun t (_ : Unit) ↦ f t) (ω := ()) hf (fun _ : Unit ↦ (T : WithTop ℝ≥0)))

/-- Stopping at a constant time preserves local bounded variation. -/
private lemma locallyBoundedVariationOn_min_const_of_eVariationOn_ne_top {f : ℝ≥0 → ℝ}
    {T : ℝ≥0} (hf : eVariationOn f (Set.Icc 0 T) ≠ ∞) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ f (min t T)) Set.univ := by
  intro a b _ _
  rw [Set.univ_inter]
  have hmono : MonotoneOn (fun t : ℝ≥0 ↦ min t T) (Set.Icc a b) := by
    intro x _ y _ hxy
    exact min_le_min_right T hxy
  have hmaps : Set.MapsTo (fun t : ℝ≥0 ↦ min t T) (Set.Icc a b) (Set.Icc 0 T) := by
    intro t _
    exact ⟨zero_le, min_le_right t T⟩
  exact ne_top_of_le_ne_top hf
    (eVariationOn.comp_le_of_monotoneOn f (fun t : ℝ≥0 ↦ min t T) hmono hmaps)

/-- Stopping at a constant time preserves local bounded variation on `[0, ∞)`. -/
private lemma locallyBoundedVariationOn_min_const {f : ℝ≥0 → ℝ}
    (hf : LocallyBoundedVariationOn f Set.univ) (T : ℝ≥0) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ f (min t T)) Set.univ := by
  refine locallyBoundedVariationOn_min_const_of_eVariationOn_ne_top ?_
  simpa [BoundedVariationOn, Set.univ_inter] using hf 0 T (Set.mem_univ _) (Set.mem_univ _)

/-- A finite sum of functions of locally bounded variation has locally bounded variation. -/
private lemma locallyBoundedVariationOn_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ≥0 → ℝ} (hf : ∀ i ∈ s, LocallyBoundedVariationOn (f i) Set.univ) :
    LocallyBoundedVariationOn (fun t ↦ ∑ i ∈ s, f i t) Set.univ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hconst : (fun t : ℝ≥0 ↦ ∑ i ∈ (∅ : Finset ι), f i t) = fun _ ↦ (0 : ℝ) := by
        funext t
        simp
      rw [hconst]
      exact locallyBoundedVariationOn_of_monotone (monotone_const : Monotone fun _ : ℝ≥0 ↦ (0 : ℝ))
  | insert a s ha ih =>
      have hsum : (fun t : ℝ≥0 ↦ ∑ i ∈ insert a s, f i t) =
          fun t ↦ f a t + ∑ i ∈ s, f i t := by
        funext t
        simp [Finset.sum_insert ha]
      rw [hsum]
      exact locallyBoundedVariationOn_add
        (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Local martingales without completeness of the filtration -/

/-- A process constant in time with `𝓕 0`-strongly-measurable value is strongly adapted. -/
private lemma stronglyAdapted_const_time {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 0] c) :
    StronglyAdapted 𝓕 (fun _ ω ↦ c ω) :=
  fun t ↦ hc.mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le))

/-- A process indistinguishable from a local martingale, adapted and right-continuous for every `ω`,
is a local martingale, without completeness of the filtration. -/
private theorem isLocalMartingale_of_indistinguishable_of_rightContinuous {Ω : Type*}
    {m : MeasurableSpace Ω} {R : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M M' : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 R M) (hM'_ad : Adapted 𝓕 M')
    (hM'_rc : ∀ ω, IsRightContinuous fun t ↦ M' t ω) (hMM' : Indistinguishable R M M') :
    IsLocalMartingale 𝓕 R M' := by
  have hM'_strong : StronglyAdapted 𝓕 M' := hM'_ad.stronglyAdapted
  have hprog : IsStronglyProgressive 𝓕 M' :=
    isStronglyProgressive_of_isRightContinuous hM'_strong hM'_rc
  obtain ⟨τ, hτ, hMmart⟩ := hM.exists_localizing
  refine ⟨hM'_strong, τ, hτ, fun n ↦ ?_⟩
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M' (τ n) t ω - M' 0 ω
  let N0 : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω
  have hN_strong : StronglyAdapted 𝓕 N :=
    (hprog.stronglyAdapted_stoppedProcess (hτ.isStoppingTime n)).sub
      (stronglyAdapted_const_time (hM'_strong 0))
  have hNN0 : Indistinguishable R N0 N := by
    filter_upwards [indistinguishable_stoppedProcess hMM' (τ n), hMM'] with ω hstop hM_eq
    intro t
    simp only [N0, N]
    rw [hstop t, hM_eq 0]
  have hN0_mart : Martingale N0 𝓕 R := hMmart n
  exact hN0_mart.congr hN_strong (fun t ↦ hNN0.mono fun ω hω ↦ hω t)

/-- A local martingale with right-continuous paths is a local martingale after stopping at any
optional time, without completeness of the filtration. -/
private theorem isLocalMartingale_stoppedProcess_of_rightContinuous {Ω : Type*}
    {m : MeasurableSpace Ω} {R : Measure Ω} [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 R M) (hMrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingale 𝓕 R (stoppedProcess M τ) := by
  have hprog : IsStronglyProgressive 𝓕 M :=
    isStronglyProgressive_of_isRightContinuous hM.stronglyAdapted hMrc
  obtain ⟨σ, hσ, hmart⟩ := hM.exists_localizing
  refine ⟨hprog.stronglyAdapted_stoppedProcess hτ, σ, hσ, fun n ↦ ?_⟩
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (σ n) t ω - M 0 ω
  have hA_mart : Martingale A 𝓕 R := hmart n
  have hA_rc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ A t ω := by
    filter_upwards with ω
    exact (isRightContinuous_stoppedProcess (hMrc ω) (σ n)).sub (IsRightContinuous.const)
  have hA_stop_strong : StronglyAdapted 𝓕 (stoppedProcess A τ) := by
    have hEq : stoppedProcess A τ =
        fun t ω ↦ stoppedProcess M (τ ⊓ σ n) t ω - M 0 ω := by
      funext t ω
      simp only [A, stoppedProcess_sub_const, stoppedProcess_stoppedProcess]
    rw [hEq]
    exact (hprog.stronglyAdapted_stoppedProcess (hτ.min (hσ.isStoppingTime n))).sub
      (stronglyAdapted_const_time (hM.stronglyAdapted 0))
  have hstopA := martingale_stoppedProcess_of_isRightContinuous hA_mart hA_rc hτ hA_stop_strong
  have hEq2 : (fun t ω ↦ stoppedProcess (stoppedProcess M τ) (σ n) t ω -
      (stoppedProcess M τ) 0 ω) = stoppedProcess A τ := by
    funext t ω
    simp only [A, stoppedProcess_sub_const, stoppedProcess_stoppedProcess,
      Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time, inf_comm]
  rw [hEq2]
  exact hstopA

/-- The sum of two local martingales with right-continuous paths is a local martingale, without
completeness of the filtration. -/
private theorem isLocalMartingale_add_of_rightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {R : Measure Ω} [IsProbabilityMeasure R] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 R M) (hN : IsLocalMartingale 𝓕 R N)
    (hMrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hNrc : ∀ ω, IsRightContinuous fun t ↦ N t ω) :
    IsLocalMartingale 𝓕 R fun t ω ↦ M t ω + N t ω := by
  have hprogMN : IsStronglyProgressive 𝓕 (fun t ω ↦ M t ω + N t ω) :=
    isStronglyProgressive_of_isRightContinuous
      (hM.stronglyAdapted.add hN.stronglyAdapted)
      (fun ω ↦ (hMrc ω).add (hNrc ω))
  obtain ⟨τ, hτ, hMmart⟩ := hM.exists_localizing
  obtain ⟨σ, hσ, hNmart⟩ := hN.exists_localizing
  have hρ : IsLocalizingSequence 𝓕 (τ ⊓ σ) R := hτ.min hσ
  refine ⟨hM.stronglyAdapted.add hN.stronglyAdapted, τ ⊓ σ, hρ, fun n ↦ ?_⟩
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (stoppedProcess M (τ n) t ω - M 0 ω) + (stoppedProcess N (σ n) t ω - N 0 ω)
  have hA_mart : Martingale A 𝓕 R := (hMmart n).add (hNmart n)
  have hA_rc : ∀ᵐ ω ∂R, IsRightContinuous fun t ↦ A t ω := by
    filter_upwards with ω
    exact ((isRightContinuous_stoppedProcess (hMrc ω) (τ n)).sub IsRightContinuous.const).add
      ((isRightContinuous_stoppedProcess (hNrc ω) (σ n)).sub IsRightContinuous.const)
  have hρτ : (τ ⊓ σ) n ≤ τ n := inf_le_left
  have hρσ : (τ ⊓ σ) n ≤ σ n := inf_le_right
  have hA_split : A = (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) +
      (fun t ω ↦ stoppedProcess N (σ n) t ω - N 0 ω) := rfl
  have hEq : stoppedProcess A ((τ ⊓ σ) n) =
      fun t ω ↦ stoppedProcess (fun t ω ↦ M t ω + N t ω) ((τ ⊓ σ) n) t ω -
        ((fun t ω ↦ M t ω + N t ω) 0 ω) := by
    rw [hA_split, stoppedProcess_add, stoppedProcess_sub_const, stoppedProcess_sub_const,
      stoppedProcess_stoppedProcess_of_le_right hρτ,
      stoppedProcess_stoppedProcess_of_le_right hρσ]
    have hMN : (fun t ω ↦ M t ω + N t ω) = M + N := rfl
    rw [hMN, stoppedProcess_add]
    funext t ω
    simp only [Pi.add_apply]
    ring
  have hA_stop_strong : StronglyAdapted 𝓕 (stoppedProcess A ((τ ⊓ σ) n)) := by
    rw [hEq]
    exact (hprogMN.stronglyAdapted_stoppedProcess (hρ.isStoppingTime n)).sub
      (stronglyAdapted_const_time ((hM.stronglyAdapted 0).add (hN.stronglyAdapted 0)))
  have hstopA := martingale_stoppedProcess_of_isRightContinuous hA_mart hA_rc (hρ.isStoppingTime n) hA_stop_strong
  rw [← hEq]
  exact hstopA

/-- The difference of two local martingales with right-continuous paths is a local martingale,
without completeness of the filtration. -/
private theorem isLocalMartingale_sub_of_rightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {R : Measure Ω} [IsProbabilityMeasure R] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 R M) (hN : IsLocalMartingale 𝓕 R N)
    (hMrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hNrc : ∀ ω, IsRightContinuous fun t ↦ N t ω) :
    IsLocalMartingale 𝓕 R fun t ω ↦ M t ω - N t ω := by
  have hNeg : IsLocalMartingale 𝓕 R fun t ω ↦ -N t ω :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg hN
  have hNeg_rc : ∀ ω, IsRightContinuous fun t ↦ -N t ω :=
    fun ω ↦ (hNrc ω).continuous_comp continuous_neg
  have hAdd := isLocalMartingale_add_of_rightContinuous hM hNeg hMrc hNeg_rc
  simpa [sub_eq_add_neg] using hAdd

/-- A finite sum of local martingales with right-continuous paths is a local martingale, without
completeness of the filtration. -/
private theorem isLocalMartingale_finset_sum_of_rightContinuous {Ω : Type*}
    {m : MeasurableSpace Ω} {R : Measure Ω} [IsProbabilityMeasure R]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0 → Ω → ℝ}
    (hf : ∀ i ∈ s, IsLocalMartingale 𝓕 R (f i))
    (hrc : ∀ i ∈ s, ∀ ω, IsRightContinuous fun t ↦ f i t ω) :
    IsLocalMartingale 𝓕 R (fun t ω ↦ ∑ i ∈ s, f i t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (isLocalMartingale_const_of_stronglyMeasurable (P := R) (𝓕 := 𝓕) (ξ := fun _ ↦ 0) stronglyMeasurable_const)
  | insert a s ha ih =>
      have hsum : (fun t ω ↦ ∑ i ∈ insert a s, f i t ω) =
          fun t ω ↦ f a t ω + ∑ i ∈ s, f i t ω := by
        funext t ω
        simp [Finset.sum_insert ha]
      rw [hsum]
      have hfa : IsLocalMartingale 𝓕 R (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : IsLocalMartingale 𝓕 R (fun t ω ↦ ∑ i ∈ s, f i t ω) :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hrc i (Finset.mem_insert_of_mem hi))
      have hfs_rc : ∀ ω, IsRightContinuous fun t ↦ ∑ i ∈ s, f i t ω := by
        intro ω
        exact isRightContinuous_finsetSum s (fun i hi ↦ hrc i (Finset.mem_insert_of_mem hi) ω)
      exact isLocalMartingale_add_of_rightContinuous hfa hfs
        (hrc a (Finset.mem_insert_self a s)) hfs_rc

section KeepFin

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- On a finite horizon, a decomposition for `P` yields a decomposition for `Q` with
right-continuous paths for every `ω`. -/
private theorem exists_horizon_decomposition (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0)
    {X : ℝ≥0 → Ω → ℝ} (hcad : ∀ ω, IsCadlag fun t ↦ X t ω)
    {M A : ℝ≥0 → Ω → ℝ} (hdec : IsSemimartingaleDecomposition 𝓕 P X M A)
    (k : ℕ) (hk : 0 < k) : ∃ M2 A2 : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale 𝓕 Q M2 ∧
      (∀ ω, IsRightContinuous fun t ↦ M2 t ω) ∧
      (∀ᵐ ω ∂Q, IsCadlag fun t ↦ M2 t ω) ∧
      Adapted 𝓕 A2 ∧
      (∀ᵐ ω ∂Q, IsCadlag fun t ↦ A2 t ω) ∧
      (∀ᵐ ω ∂Q, A2 0 ω = 0) ∧
      HasLocallyFiniteVariation Q A2 ∧
      (∀ t ω, M2 t ω + A2 t ω = X (min t (k : ℝ≥0)) ω) := by
  classical
  have hM_ad : Adapted 𝓕 M := hdec.isLocalMartingale.stronglyAdapted.adapted
  obtain ⟨M', hM'_ad, hM'_rc, hM'_ind⟩ :=
    exists_version_isRightContinuous (R := P) (𝓕 := 𝓕) hM_ad hdec.isCadlag_martingale
  have hM'_locP : IsLocalMartingale 𝓕 P M' :=
    isLocalMartingale_of_indistinguishable_of_rightContinuous hdec.isLocalMartingale hM'_ad hM'_rc hM'_ind
  let A' : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - M' t ω
  have hA'_ad : Adapted 𝓕 A' := fun t ↦ (hdec.adapted t).sub (hM'_ad t)
  have hA'_rc : ∀ ω, IsRightContinuous fun t ↦ A' t ω :=
    fun ω ↦ (hcad ω).isRightContinuous.sub (hM'_rc ω)
  have hA'_ind : Indistinguishable P A' A := by
    filter_upwards [hdec.indistinguishable, hM'_ind] with ω hXeq hMeq t
    simp only [A']
    rw [hXeq t, ← hMeq t]
    ring
  have hA'_fv : HasLocallyFiniteVariation P A' := by
    filter_upwards [hA'_ind, hdec.hasLocallyFiniteVariation] with ω hind hv
    have hfun : (fun t ↦ A' t ω) = fun t ↦ A t ω := by
      funext t
      exact hind t
    rw [hfun]
    exact hv
  have hA'_0 : ∀ᵐ ω ∂P, A' 0 ω = 0 := by
    filter_upwards [hdec.indistinguishable, hdec.zero_variation, hM'_ind] with ω hXeq hA0 hMeq
    have h0 : X 0 ω = M 0 ω + A 0 ω := hXeq 0
    have hM0 : M' 0 ω = M 0 ω := (hMeq 0).symm
    simp only [A']
    rw [h0, hA0, hM0]
    ring

  let Pk : @Measure Ω (𝓕 (k : ℝ≥0)) := P.trim (𝓕.le (k : ℝ≥0))
  let Qk : @Measure Ω (𝓕 (k : ℝ≥0)) := Q.trim (𝓕.le (k : ℝ≥0))
  let 𝒢 : @Filtration Ω ℝ≥0 _ (𝓕 (k : ℝ≥0)) := horizonFiltration 𝓕 k
  let Xk : ℝ≥0 → Ω → ℝ := stoppedProcess X (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
  let Mk : ℝ≥0 → Ω → ℝ := stoppedProcess M' (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
  let Ak : ℝ≥0 → Ω → ℝ := stoppedProcess A' (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
  have hPk_prob : @IsProbabilityMeasure Ω (𝓕 (k : ℝ≥0)) Pk :=
    ⟨by rw [trim_measurableSet_eq (𝓕.le (k : ℝ≥0)) MeasurableSet.univ, measure_univ]⟩
  have hQk_prob : @IsProbabilityMeasure Ω (𝓕 (k : ℝ≥0)) Qk :=
    ⟨by rw [trim_measurableSet_eq (𝓕.le (k : ℝ≥0)) MeasurableSet.univ, measure_univ]⟩

  let E : Set Ω :=
    {ω | eVariationOn (fun t ↦ A' t ω) (Set.Icc 0 (k : ℝ≥0)) < ∞ ∧ A' 0 ω = 0}
  have hE1_meas : MeasurableSet[𝓕 (k : ℝ≥0)]
      {ω | eVariationOn (fun t ↦ A' t ω) (Set.Icc 0 (k : ℝ≥0)) < ∞} :=
    (measurable_eVariationOn_Icc hA'_ad hA'_rc (k : ℝ≥0)) measurableSet_Iio
  have hE2_meas : MeasurableSet[𝓕 (k : ℝ≥0)] {ω | A' 0 ω = 0} := by
    have h0m : Measurable[𝓕 (k : ℝ≥0)] fun ω ↦ A' 0 ω :=
      (hA'_ad 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ (k : ℝ≥0) from zero_le)) le_rfl
    exact h0m (measurableSet_singleton (0 : ℝ))
  have hE_meas : MeasurableSet[𝓕 (k : ℝ≥0)] E := hE1_meas.inter hE2_meas
  have hE_P : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [hA'_fv, hA'_0] with ω hfv h0
    exact ⟨lt_top_iff_ne_top.2 (eVariationOn_Icc_ne_top hfv 0 (k : ℝ≥0)), h0⟩
  have hE_Pk : ∀ᵐ ω ∂Pk, ω ∈ E :=
    ae_of_ae_trim_of_measurableSet (P := P) (𝓕 := 𝓕) hE_meas hE_P
  have hOnE_A_cad : ∀ ω ∈ E, IsCadlag fun t ↦ A' (min t (k : ℝ≥0)) ω := by
    intro ω hω
    have hloc : LocallyBoundedVariationOn (fun t ↦ A' (min t (k : ℝ≥0)) ω) Set.univ :=
      locallyBoundedVariationOn_min_const_of_eVariationOn_ne_top
        (f := fun s : ℝ≥0 ↦ A' s ω) (T := (k : ℝ≥0)) (ne_of_lt hω.1)
    have hrc : IsRightContinuous fun t ↦ A' (min t (k : ℝ≥0)) ω :=
      isRightContinuous_min_const (hA'_rc ω) (k : ℝ≥0)
    exact isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hloc hrc
  have hOnE_M_cad : ∀ ω ∈ E, IsCadlag fun t ↦ M' (min t (k : ℝ≥0)) ω := by
    intro ω hω
    have hA_cad := hOnE_A_cad ω hω
    have hX_cad : IsCadlag fun t ↦ X (min t (k : ℝ≥0)) ω :=
      Kallenberg.Internal.Feller.isCadlag_min_const (hcad ω) (k : ℝ≥0)
    have hEq : (fun t ↦ M' (min t (k : ℝ≥0)) ω) =
        fun t ↦ X (min t (k : ℝ≥0)) ω - A' (min t (k : ℝ≥0)) ω := by
      funext t
      simp only [A']
      ring
    rw [hEq]
    exact hX_cad.sub hA_cad

  have hdecPk : IsSemimartingaleDecomposition 𝒢 Pk Xk Mk Ak := by
    refine {
      adapted := ?_
      isLocalMartingale := ?_
      isCadlag_martingale := ?_
      adapted_variation := ?_
      isCadlag_variation := ?_
      zero_variation := ?_
      hasLocallyFiniteVariation := ?_
      indistinguishable := ?_ }
    · intro t
      change Measurable[(horizonFiltration 𝓕 k) t] (Xk t)
      rw [show Xk = fun t ω ↦ X (min t (k : ℝ≥0)) ω from stoppedProcess_const_eq_min X (k : ℝ≥0)]
      exact hdec.adapted (min t (k : ℝ≥0))
    · have h := isLocalMartingale_horizonFiltration_of_isLocalMartingale (n := k) (P := P) hM'_locP
      simpa only [Mk, 𝒢, Pk, stoppedProcess_const_eq_min] using h
    · filter_upwards [hE_Pk] with ω hω
      simpa only [Mk, stoppedProcess_const_eq_min] using hOnE_M_cad ω hω
    · intro t
      change Measurable[(horizonFiltration 𝓕 k) t] (Ak t)
      rw [show Ak = fun t ω ↦ A' (min t (k : ℝ≥0)) ω from stoppedProcess_const_eq_min A' (k : ℝ≥0)]
      exact hA'_ad (min t (k : ℝ≥0))
    · filter_upwards [hE_Pk] with ω hω
      simpa only [Ak, stoppedProcess_const_eq_min] using hOnE_A_cad ω hω
    · filter_upwards [hE_Pk] with ω hω
      have h0 : min (0 : ℝ≥0) (k : ℝ≥0) = 0 := min_eq_left (show (0 : ℝ≥0) ≤ (k : ℝ≥0) from zero_le)
      simpa only [Ak, stoppedProcess_const_eq_min, h0] using hω.2
    · filter_upwards [hE_Pk] with ω hω
      have hloc := locallyBoundedVariationOn_min_const_of_eVariationOn_ne_top
        (f := fun s : ℝ≥0 ↦ A' s ω) (T := (k : ℝ≥0)) (ne_of_lt hω.1)
      simpa only [Ak, stoppedProcess_const_eq_min] using hloc
    · refine Eventually.of_forall fun ω => ?_
      intro t
      simp only [Xk, Mk, Ak, stoppedProcess_const_eq_min, A']
      ring

  have hPk_sem : IsSemimartingale 𝒢 Pk Xk := ⟨Mk, Ak, hdecPk⟩
  have hQP_h : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝒢 t] A → Pk A = 0 → Qk A = 0 := by
    intro t ht A hA hPA
    have hkpos : (0 : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast hk
    have hminpos : (0 : ℝ≥0) < min t (k : ℝ≥0) := lt_min ht hkpos
    have hA_f : MeasurableSet[𝓕 (min t (k : ℝ≥0))] A := by
      change MeasurableSet[(horizonFiltration 𝓕 k) t] A at hA
      rwa [horizonFiltration_apply] at hA
    have hA_k : MeasurableSet[𝓕 (k : ℝ≥0)] A :=
      𝓕.mono (min_le_right t (k : ℝ≥0)) A hA_f
    have hPA' : P A = 0 := by
      rw [← trim_measurableSet_eq (𝓕.le (k : ℝ≥0)) hA_k]
      exact hPA
    have hQA : Q A = 0 := hQP (min t (k : ℝ≥0)) hminpos A hA_f hPA'
    change Q.trim (𝓕.le (k : ℝ≥0)) A = 0
    rw [trim_measurableSet_eq (𝓕.le (k : ℝ≥0)) hA_k]
    exact hQA
  have hG_rc : 𝒢.IsRightContinuous := horizonFiltration_isRightContinuous (𝓕 := 𝓕) k
  have hcomplete : 𝒢.IsCompleteFor Pk := horizonFiltration_isCompleteFor h𝓕 k
  have hQ_sem : IsSemimartingale 𝒢 Qk Xk :=
    isSemimartingale_of_forall_measure_eq_zero hcomplete hQP_h hPk_sem
  obtain ⟨Mh, Ah, hdec_h⟩ := hQ_sem

  let M1 : ℝ≥0 → Ω → ℝ := stoppedProcess Mh (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
  let A1 : ℝ≥0 → Ω → ℝ := stoppedProcess Ah (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))
  have hM1_loc : IsLocalMartingale 𝓕 Q M1 := by
    have h := isLocalMartingale_of_isLocalMartingale_horizonFiltration (n := k) (P := Q)
      hdec_h.isLocalMartingale
    simpa only [M1, stoppedProcess_const_eq_min] using h
  have hM1_ad : Adapted 𝓕 M1 := hM1_loc.stronglyAdapted.adapted
  have hM1_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M1 t ω := by
    have hcadQh := ae_of_ae_trim (𝓕.le (k : ℝ≥0)) hdec_h.isCadlag_martingale
    filter_upwards [hcadQh] with ω hω
    simpa only [M1, stoppedProcess_const_eq_min] using Kallenberg.Internal.Feller.isCadlag_min_const hω (k : ℝ≥0)
  have hAh_ad : Adapted 𝓕 Ah := by
    intro t
    exact (hdec_h.adapted_variation t).mono
      (𝓕.mono (min_le_left t (k : ℝ≥0))) le_rfl
  have hA1_ad : Adapted 𝓕 A1 := adapted_stoppedProcess_const hAh_ad (k : ℝ≥0)
  have hA1_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ A1 t ω := by
    have hcadQh := ae_of_ae_trim (𝓕.le (k : ℝ≥0)) hdec_h.isCadlag_variation
    filter_upwards [hcadQh] with ω hω
    simpa only [A1, stoppedProcess_const_eq_min] using Kallenberg.Internal.Feller.isCadlag_min_const hω (k : ℝ≥0)
  have hA1_fv : HasLocallyFiniteVariation Q A1 := by
    have hfvQh := ae_of_ae_trim (𝓕.le (k : ℝ≥0)) hdec_h.hasLocallyFiniteVariation
    filter_upwards [hfvQh] with ω hω
    have hloc := locallyBoundedVariationOn_min_const hω (k : ℝ≥0)
    simpa only [A1, stoppedProcess_const_eq_min] using hloc
  have hA1_zero : ∀ᵐ ω ∂Q, A1 0 ω = 0 := by
    have hzeroQh := ae_of_ae_trim (𝓕.le (k : ℝ≥0)) hdec_h.zero_variation
    filter_upwards [hzeroQh] with ω hω
    have h0 : min (0 : ℝ≥0) (k : ℝ≥0) = 0 := min_eq_left (show (0 : ℝ≥0) ≤ (k : ℝ≥0) from zero_le)
    simpa only [A1, stoppedProcess_const_eq_min, h0] using hω
  have hM1A1 : Indistinguishable Q Xk (fun t ω ↦ M1 t ω + A1 t ω) := by
    filter_upwards [ae_of_ae_trim (𝓕.le (k : ℝ≥0)) hdec_h.indistinguishable] with ω hω
    intro t
    have h := hω (min t (k : ℝ≥0))
    simpa only [Xk, M1, A1, stoppedProcess_const_eq_min, min_assoc, min_self] using h

  obtain ⟨M2, hM2_ad, hM2_rc, hM2_ind⟩ :=
    exists_version_isRightContinuous (R := Q) (𝓕 := 𝓕) hM1_ad hM1_cadQ
  have hM2_loc : IsLocalMartingale 𝓕 Q M2 :=
    isLocalMartingale_of_indistinguishable_of_rightContinuous hM1_loc hM2_ad hM2_rc hM2_ind
  have hM2_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M2 t ω := by
    filter_upwards [hM1_cadQ, hM2_ind] with ω hcadω hEq
    have hfun : (fun t ↦ M2 t ω) = fun t ↦ M1 t ω := by
      funext t
      exact (hEq t).symm
    rwa [hfun]
  let A2 : ℝ≥0 → Ω → ℝ := fun t ω ↦ Xk t ω - M2 t ω
  have hXk_ad : Adapted 𝓕 Xk := adapted_stoppedProcess_const hdec.adapted (k : ℝ≥0)
  have hA2_ad : Adapted 𝓕 A2 := fun t ↦ (hXk_ad t).sub (hM2_ad t)
  have hA2_ind : Indistinguishable Q A2 A1 := by
    filter_upwards [hM1A1, hM2_ind] with ω h1 hM12
    intro t
    have hX : Xk t ω = M1 t ω + A1 t ω := h1 t
    have hM : M1 t ω = M2 t ω := hM12 t
    simp only [A2]
    rw [hX, hM]
    ring
  have hA2_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ A2 t ω := by
    filter_upwards [hA1_cadQ, hA2_ind] with ω hcadω hEq
    have hfun : (fun t ↦ A2 t ω) = fun t ↦ A1 t ω := by
      funext t
      exact hEq t
    rwa [hfun]
  have hA2_fv : HasLocallyFiniteVariation Q A2 := by
    filter_upwards [hA1_fv, hA2_ind] with ω hfv hEq
    have hfun : (fun t ↦ A2 t ω) = fun t ↦ A1 t ω := by
      funext t
      exact hEq t
    rwa [hfun]
  have hA2_zero : ∀ᵐ ω ∂Q, A2 0 ω = 0 := by
    filter_upwards [hA1_zero, hA2_ind] with ω h0 hEq
    rw [hEq 0]
    exact h0
  have hM2A2 : ∀ t ω, M2 t ω + A2 t ω = X (min t (k : ℝ≥0)) ω := by
    intro t ω
    simp only [A2]
    rw [show Xk t ω = X (min t (k : ℝ≥0)) ω from Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply X (k : ℝ≥0) t ω]
    ring
  exact ⟨M2, A2, hM2_loc, hM2_rc, hM2_cadQ, hA2_ad, hA2_cadQ, hA2_zero, hA2_fv, hM2A2⟩

/-- [kallenberg2021], Corollary 20.11, when `𝓕` is only complete on finite horizons, so that `Q`
need not be absolutely continuous with respect to `P` on the whole σ-field. The paths of `X` are
regular for every `ω`. -/
theorem isSemimartingale_of_forall_measure_eq_zero_of_isCompleteOnFiniteHorizons (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    (hQP : ∀ t : ℝ≥0, 0 < t → ∀ A : Set Ω, MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) {X : ℝ≥0 → Ω → ℝ}
    (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) (hX : IsSemimartingale 𝓕 P X) : IsSemimartingale 𝓕 Q X := by
  classical
  obtain ⟨M, A, hdec⟩ := hX
  have hEx : ∀ n : ℕ, ∃ M2 A2 : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale 𝓕 Q M2 ∧
      (∀ ω, IsRightContinuous fun t ↦ M2 t ω) ∧
      (∀ᵐ ω ∂Q, IsCadlag fun t ↦ M2 t ω) ∧
      Adapted 𝓕 A2 ∧
      (∀ᵐ ω ∂Q, IsCadlag fun t ↦ A2 t ω) ∧
      (∀ᵐ ω ∂Q, A2 0 ω = 0) ∧
      HasLocallyFiniteVariation Q A2 ∧
      (∀ t ω, M2 t ω + A2 t ω = X (min t (((n + 1 : ℕ) : ℝ≥0))) ω) :=
    fun n ↦ exists_horizon_decomposition h𝓕 hQP hcad hdec (n + 1) (Nat.succ_pos n)
  choose M2 A2 hM2loc hM2rc hM2cad hA2ad hA2cad hA20 hA2fv hM2A2 using hEx

  let termM : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ M2 n t ω - M2 n (min t (n : ℝ≥0)) ω
  let termA : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ A2 n t ω - A2 n (min t (n : ℝ≥0)) ω
  let timeN : ℝ≥0 → ℕ := fun t ↦ ⌊t⌋₊ + 1
  let Mfin : ℝ≥0 → Ω → ℝ := fun t ω ↦
    X 0 ω + ∑ n ∈ Finset.range (timeN t), termM n t ω
  let Afin : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ n ∈ Finset.range (timeN t), termA n t ω

  have htermM_zero : ∀ n : ℕ, ∀ s : ℝ≥0, s ≤ (n : ℝ≥0) → ∀ ω, termM n s ω = 0 := by
    intro n s hs ω
    simp only [termM, min_eq_left hs, sub_self]
  have htermA_zero : ∀ n : ℕ, ∀ s : ℝ≥0, s ≤ (n : ℝ≥0) → ∀ ω, termA n s ω = 0 := by
    intro n s hs ω
    simp only [termA, min_eq_left hs, sub_self]

  have hMfin_eq_sum : ∀ (N : ℕ) (s : ℝ≥0) (ω : Ω), s < (N : ℝ≥0) →
      Mfin s ω = X 0 ω + ∑ n ∈ Finset.range N, termM n s ω := by
    intro N s ω hs
    have hle : timeN s ≤ N := Nat.succ_le_of_lt
      ((Nat.floor_lt (show (0 : ℝ≥0) ≤ s from zero_le)).2 hs)
    have hsum : ∑ n ∈ Finset.range N, termM n s ω =
        ∑ n ∈ Finset.range (timeN s), termM n s ω := by
      refine (Finset.sum_subset (Finset.range_mono hle) ?_).symm
      intro n hnN hnTime
      have hge : timeN s ≤ n := Nat.le_of_not_lt (by simpa using hnTime)
      have hsn : s ≤ (n : ℝ≥0) := by
        have hlt : s < (timeN s : ℝ≥0) := by
          simpa only [timeN, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one s
        exact (hlt.trans_le (by exact_mod_cast hge)).le
      exact htermM_zero n s hsn ω
    simp only [Mfin, timeN]
    rw [hsum]
  have hAfin_eq_sum : ∀ (N : ℕ) (s : ℝ≥0) (ω : Ω), s < (N : ℝ≥0) →
      Afin s ω = ∑ n ∈ Finset.range N, termA n s ω := by
    intro N s ω hs
    have hle : timeN s ≤ N := Nat.succ_le_of_lt
      ((Nat.floor_lt (show (0 : ℝ≥0) ≤ s from zero_le)).2 hs)
    have hsum : ∑ n ∈ Finset.range N, termA n s ω =
        ∑ n ∈ Finset.range (timeN s), termA n s ω := by
      refine (Finset.sum_subset (Finset.range_mono hle) ?_).symm
      intro n hnN hnTime
      have hge : timeN s ≤ n := Nat.le_of_not_lt (by simpa using hnTime)
      have hsn : s ≤ (n : ℝ≥0) := by
        have hlt : s < (timeN s : ℝ≥0) := by
          simpa only [timeN, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one s
        exact (hlt.trans_le (by exact_mod_cast hge)).le
      exact htermA_zero n s hsn ω
    simp only [Afin, timeN]
    rw [hsum]

  have hMA_eq : ∀ t ω, Mfin t ω + Afin t ω = X t ω := by
    intro t ω
    let N : ℕ := ⌊t⌋₊ + 1
    have hterm : ∀ n : ℕ, termM n t ω + termA n t ω =
        X (min t (((n + 1 : ℕ) : ℝ≥0))) ω - X (min t (n : ℝ≥0)) ω := by
      intro n
      have hmin : min (min t (n : ℝ≥0)) (((n + 1 : ℕ) : ℝ≥0)) = min t (n : ℝ≥0) := by
        rw [min_assoc]
        congr 1
        exact min_eq_left (by exact_mod_cast Nat.le_succ n)
      calc
        termM n t ω + termA n t ω
            = (M2 n t ω + A2 n t ω) -
                (M2 n (min t (n : ℝ≥0)) ω + A2 n (min t (n : ℝ≥0)) ω) := by
                simp only [termM, termA]
                ring
        _ = X (min t (((n + 1 : ℕ) : ℝ≥0))) ω -
                X (min (min t (n : ℝ≥0)) (((n + 1 : ℕ) : ℝ≥0))) ω := by
                rw [hM2A2 n t, hM2A2 n (min t (n : ℝ≥0))]
        _ = X (min t (((n + 1 : ℕ) : ℝ≥0))) ω - X (min t (n : ℝ≥0)) ω := by
                rw [hmin]
    have hsum : ∑ n ∈ Finset.range N, (termM n t ω + termA n t ω) =
        X (min t (N : ℝ≥0)) ω - X (min t (0 : ℝ≥0)) ω := by
      calc
        ∑ n ∈ Finset.range N, (termM n t ω + termA n t ω)
            = ∑ n ∈ Finset.range N,
                (X (min t (((n + 1 : ℕ) : ℝ≥0))) ω - X (min t (n : ℝ≥0)) ω) :=
                Finset.sum_congr rfl (fun n _ ↦ hterm n)
        _ = X (min t (N : ℝ≥0)) ω - X (min t 0) ω := by
                simpa using (Finset.sum_range_sub (fun n : ℕ ↦ X (min t (n : ℝ≥0)) ω) N)
    have hNt : t < (N : ℝ≥0) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
    calc
      Mfin t ω + Afin t ω
          = X 0 ω + ∑ n ∈ Finset.range N, (termM n t ω + termA n t ω) := by
              simp only [Mfin, Afin, timeN, N, Finset.sum_add_distrib]
              ring
      _ = X 0 ω + (X (min t (N : ℝ≥0)) ω - X (min t 0) ω) := by
              rw [hsum]
      _ = X t ω := by
              rw [min_eq_left hNt.le, show min t (0 : ℝ≥0) = 0 from min_eq_right zero_le]
              ring

  have hMfin_ad : Adapted 𝓕 Mfin := by
    intro t
    let N : ℕ := ⌊t⌋₊ + 1
    have hmeas_term : ∀ n ∈ Finset.range N, Measurable[𝓕 t] (fun ω ↦ termM n t ω) := by
      intro n _
      have h1 : Measurable[𝓕 t] (fun ω ↦ M2 n t ω) :=
        ((hM2loc n).stronglyAdapted t).measurable
      have h2 : Measurable[𝓕 t] (fun ω ↦ M2 n (min t (n : ℝ≥0)) ω) :=
        ((hM2loc n).stronglyAdapted (min t (n : ℝ≥0))).measurable.mono
          (𝓕.mono (min_le_left t (n : ℝ≥0))) le_rfl
      exact h1.sub h2
    have hX0 : Measurable[𝓕 t] (fun ω ↦ X 0 ω) :=
      (hdec.adapted 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
    change Measurable[𝓕 t] (fun ω ↦ X 0 ω + ∑ n ∈ Finset.range N, termM n t ω)
    exact hX0.add (Finset.measurable_sum _ hmeas_term)
  have hAfin_ad : Adapted 𝓕 Afin := by
    intro t
    let N : ℕ := ⌊t⌋₊ + 1
    have hmeas_term : ∀ n ∈ Finset.range N, Measurable[𝓕 t] (fun ω ↦ termA n t ω) := by
      intro n _
      have h1 : Measurable[𝓕 t] (fun ω ↦ A2 n t ω) := hA2ad n t
      have h2 : Measurable[𝓕 t] (fun ω ↦ A2 n (min t (n : ℝ≥0)) ω) :=
        (hA2ad n (min t (n : ℝ≥0))).mono (𝓕.mono (min_le_left t (n : ℝ≥0))) le_rfl
      exact h1.sub h2
    change Measurable[𝓕 t] (fun ω ↦ ∑ n ∈ Finset.range N, termA n t ω)
    exact Finset.measurable_sum _ hmeas_term

  have hMfin_rc : ∀ ω, IsRightContinuous fun t ↦ Mfin t ω := by
    intro ω t
    let N : ℕ := ⌊t⌋₊ + 2
    have htN : t < (N : ℝ≥0) := by
      exact (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast Nat.le_succ (⌊t⌋₊ + 1))
    let F : ℝ≥0 → ℝ := fun s ↦ X 0 ω + ∑ n ∈ Finset.range N, termM n s ω
    have hterm_rc : ∀ n ∈ Finset.range N, IsRightContinuous fun s : ℝ≥0 ↦ termM n s ω := by
      intro n _
      have h1 : IsRightContinuous fun s : ℝ≥0 ↦ M2 n s ω := hM2rc n ω
      have h2 : IsRightContinuous fun s : ℝ≥0 ↦ M2 n (min s (n : ℝ≥0)) ω :=
        isRightContinuous_min_const (hM2rc n ω) (n : ℝ≥0)
      exact h1.sub h2
    have hF_rc : ContinuousWithinAt F (Set.Ioi t) t := by
      have hsum_rc : IsRightContinuous fun s ↦ ∑ n ∈ Finset.range N, termM n s ω :=
        isRightContinuous_finsetSum (Finset.range N) hterm_rc
      exact (IsRightContinuous.const.add hsum_rc) t
    have hev : (fun s ↦ Mfin s ω) =ᶠ[𝓝[>] t] F := by
      filter_upwards [Ioo_mem_nhdsGT htN] with s hs
      rw [show Mfin s ω = X 0 ω + ∑ n ∈ Finset.range N, termM n s ω from
        hMfin_eq_sum N s ω hs.2]
    have hFt : Mfin t ω = F t := by
      have hNt : t < (N : ℝ≥0) := htN
      exact hMfin_eq_sum N t ω hNt
    exact hF_rc.congr_of_eventuallyEq hev hFt

  have hAfin_zero : ∀ ω, Afin 0 ω = 0 := by
    intro ω
    simp [Afin, timeN, termA]

  have hAllCad : ∀ᵐ ω ∂Q,
      (∀ n, IsCadlag fun t ↦ M2 n t ω) ∧ (∀ n, IsCadlag fun t ↦ A2 n t ω) := by
    have h1 : ∀ᵐ ω ∂Q, ∀ n, IsCadlag fun t ↦ M2 n t ω := ae_all_iff.2 hM2cad
    have h2 : ∀ᵐ ω ∂Q, ∀ n, IsCadlag fun t ↦ A2 n t ω := ae_all_iff.2 hA2cad
    filter_upwards [h1, h2] with ω hω1 hω2 using ⟨hω1, hω2⟩

  have hMfin_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Mfin t ω := by
    filter_upwards [hAllCad] with ω hω
    apply isCadlag_of_forall_exists_eventuallyEq
    intro t
    let N : ℕ := ⌊t⌋₊ + 2
    have htN : t < (N : ℝ≥0) := by
      exact (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast Nat.le_succ (⌊t⌋₊ + 1))
    let F : ℝ≥0 → ℝ := fun s ↦ X 0 ω + ∑ n ∈ Finset.range N, termM n s ω
    have hterm_cad : ∀ n ∈ Finset.range N, IsCadlag fun s : ℝ≥0 ↦ termM n s ω := by
      intro n _
      have h1 : IsCadlag fun s : ℝ≥0 ↦ M2 n s ω := hω.1 n
      have h2 : IsCadlag fun s : ℝ≥0 ↦ M2 n (min s (n : ℝ≥0)) ω :=
        Kallenberg.Internal.Feller.isCadlag_min_const (hω.1 n) (n : ℝ≥0)
      exact h1.sub h2
    have hF_cad : IsCadlag F :=
      IsCadlag.const.add (isCadlag_finsetSum (Finset.range N) hterm_cad)
    refine ⟨F, hF_cad, ?_⟩
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact hMfin_eq_sum N s ω hs

  have hAfin_cadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Afin t ω := by
    filter_upwards [hAllCad] with ω hω
    apply isCadlag_of_forall_exists_eventuallyEq
    intro t
    let N : ℕ := ⌊t⌋₊ + 2
    have htN : t < (N : ℝ≥0) := by
      exact (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast Nat.le_succ (⌊t⌋₊ + 1))
    let F : ℝ≥0 → ℝ := fun s ↦ ∑ n ∈ Finset.range N, termA n s ω
    have hterm_cad : ∀ n ∈ Finset.range N, IsCadlag fun s : ℝ≥0 ↦ termA n s ω := by
      intro n _
      have h1 : IsCadlag fun s : ℝ≥0 ↦ A2 n s ω := hω.2 n
      have h2 : IsCadlag fun s : ℝ≥0 ↦ A2 n (min s (n : ℝ≥0)) ω :=
        Kallenberg.Internal.Feller.isCadlag_min_const (hω.2 n) (n : ℝ≥0)
      exact h1.sub h2
    have hF_cad : IsCadlag F := isCadlag_finsetSum (Finset.range N) hterm_cad
    refine ⟨F, hF_cad, ?_⟩
    filter_upwards [Iio_mem_nhds htN] with s hs
    exact hAfin_eq_sum N s ω hs

  have hAfin_fv : HasLocallyFiniteVariation Q Afin := by
    have hAllFV : ∀ᵐ ω ∂Q, ∀ n, LocallyBoundedVariationOn (fun t ↦ A2 n t ω) Set.univ :=
      ae_all_iff.2 hA2fv
    filter_upwards [hAllFV] with ω hall
    intro a b _ _
    rw [Set.univ_inter]
    let N : ℕ := ⌊b⌋₊ + 1
    have hbN : b < (N : ℝ≥0) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one b
    let F : ℝ≥0 → ℝ := fun s ↦ ∑ n ∈ Finset.range N, termA n s ω
    have hterm_fv : ∀ n ∈ Finset.range N, LocallyBoundedVariationOn (fun s ↦ termA n s ω) Set.univ := by
      intro n _
      have h1 : LocallyBoundedVariationOn (fun s : ℝ≥0 ↦ A2 n s ω) Set.univ := hall n
      have h2 : LocallyBoundedVariationOn (fun s : ℝ≥0 ↦ A2 n (min s (n : ℝ≥0)) ω) Set.univ :=
        locallyBoundedVariationOn_min_const h1 (n : ℝ≥0)
      have hsub : (fun s : ℝ≥0 ↦ termA n s ω) =
          fun s ↦ A2 n s ω + (-1) * A2 n (min s (n : ℝ≥0)) ω := by
        funext s
        simp only [termA]
        ring
      rw [hsub]
      exact locallyBoundedVariationOn_add h1 (locallyBoundedVariationOn_const_mul h2 (-1))
    have hF_fv : LocallyBoundedVariationOn F Set.univ :=
      locallyBoundedVariationOn_finset_sum (Finset.range N) hterm_fv
    have heq : Set.EqOn (fun s ↦ Afin s ω) F (Set.Icc a b) := by
      intro s hs
      exact hAfin_eq_sum N s ω (lt_of_le_of_lt hs.2 hbN)
    have hvar : eVariationOn (fun s ↦ Afin s ω) (Set.Icc a b) = eVariationOn F (Set.Icc a b) :=
      eVariationOn.eq_of_eqOn heq
    rw [BoundedVariationOn]
    rw [hvar]
    have hF_bdd : eVariationOn F (Set.Icc 0 b) ≠ ∞ := by
      simpa [BoundedVariationOn, Set.univ_inter] using hF_fv 0 b (Set.mem_univ _) (Set.mem_univ _)
    exact ne_top_of_le_ne_top hF_bdd (eVariationOn.mono F (Set.Icc_subset_Icc zero_le le_rfl))

  have hMfin_stop_eq : ∀ (n : ℕ) (t : ℝ≥0) (ω : Ω),
      stoppedProcess Mfin (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω =
        X 0 ω + ∑ k ∈ Finset.range n,
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
           stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω) := by
    intro n t ω
    let s : ℝ≥0 := min t (n : ℝ≥0)
    have hs_n : s ≤ (n : ℝ≥0) := min_le_right _ _
    have hs_lt : s < (((n + 1 : ℕ) : ℝ≥0)) := by
      have hlt : (n : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by exact_mod_cast Nat.lt_succ_self n
      exact lt_of_le_of_lt hs_n hlt
    have hM_s := hMfin_eq_sum (n + 1) s ω hs_lt
    have hstop : stoppedProcess Mfin (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω = Mfin s ω := by
      exact Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply Mfin (n : ℝ≥0) t ω
    rw [hstop, hM_s]
    congr 1
    have hsplit : ∑ k ∈ Finset.range (n + 1), termM k s ω =
        (∑ k ∈ Finset.range n, termM k s ω) + termM n s ω := by
      rw [Finset.sum_range_succ]
    rw [hsplit]
    have htermn : termM n s ω = 0 := htermM_zero n s hs_n ω
    rw [htermn, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hks : min s (k : ℝ≥0) = min t (k : ℝ≥0) := by
      simp only [s]
      rw [min_assoc]
      congr 1
      exact min_eq_right (by exact_mod_cast hklt.le)
    simp only [termM, Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, hks, s]

  have hYnat : ∀ n : ℕ, IsLocalMartingale 𝓕 Q (stoppedProcess Mfin (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) := by
    intro n
    have hEq : stoppedProcess Mfin (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) =
        fun t ω ↦ X 0 ω + ∑ k ∈ Finset.range n,
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
           stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω) := by
      funext t ω
      exact hMfin_stop_eq n t ω
    rw [hEq]
    have hX0_strong : StronglyMeasurable[𝓕 0] (X 0) := (hdec.adapted 0).stronglyMeasurable
    have hconst : IsLocalMartingale 𝓕 Q (fun _ ω ↦ X 0 ω) :=
      isLocalMartingale_const_of_stronglyMeasurable hX0_strong
    have hterm_loc : ∀ k ∈ Finset.range n,
        IsLocalMartingale 𝓕 Q (fun t ω ↦
          stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
          stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω) := by
      intro k _
      have h1 : IsLocalMartingale 𝓕 Q
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) :=
        isLocalMartingale_stoppedProcess_of_rightContinuous (hM2loc k) (hM2rc k)
          (isStoppingTime_const 𝓕 (n : ℝ≥0))
      have h2 : IsLocalMartingale 𝓕 Q
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0))) :=
        isLocalMartingale_stoppedProcess_of_rightContinuous (hM2loc k) (hM2rc k)
          (isStoppingTime_const 𝓕 (k : ℝ≥0))
      have h1rc : ∀ ω, IsRightContinuous fun t ↦
          stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω :=
        fun ω ↦ isRightContinuous_stoppedProcess (hM2rc k ω) _
      have h2rc : ∀ ω, IsRightContinuous fun t ↦
          stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω :=
        fun ω ↦ isRightContinuous_stoppedProcess (hM2rc k ω) _
      exact isLocalMartingale_sub_of_rightContinuous h1 h2 h1rc h2rc
    have hsum_loc : IsLocalMartingale 𝓕 Q (fun t ω ↦ ∑ k ∈ Finset.range n,
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
           stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω)) :=
      isLocalMartingale_finset_sum_of_rightContinuous (Finset.range n) hterm_loc (by
        intro k _ ω
        exact (isRightContinuous_stoppedProcess (hM2rc k ω) _).sub
          (isRightContinuous_stoppedProcess (hM2rc k ω) _))
    have hsum_rc : ∀ ω, IsRightContinuous fun t ↦ ∑ k ∈ Finset.range n,
          (stoppedProcess (M2 k) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω -
           stoppedProcess (M2 k) (fun _ : Ω ↦ ((k : ℝ≥0) : WithTop ℝ≥0)) t ω) := by
      intro ω
      exact isRightContinuous_finsetSum (Finset.range n) (by
        intro k _
        exact (isRightContinuous_stoppedProcess (hM2rc k ω) _).sub
          (isRightContinuous_stoppedProcess (hM2rc k ω) _))
    exact isLocalMartingale_add_of_rightContinuous hconst hsum_loc
      (fun ω ↦ IsRightContinuous.const) hsum_rc

  have hMfin_strong : StronglyAdapted 𝓕 Mfin := hMfin_ad.stronglyAdapted
  have hprogM : IsStronglyProgressive 𝓕 Mfin :=
    isStronglyProgressive_of_isRightContinuous hMfin_strong hMfin_rc
  have hMfin_loc : IsLocalMartingale 𝓕 Q Mfin :=
    isLocalMartingale_of_isLocalMartingale_stoppedProcess_nat hMfin_strong
      (Eventually.of_forall hMfin_rc)
      (fun τ hτ ↦ hprogM.stronglyAdapted_stoppedProcess hτ) hYnat

  refine ⟨Mfin, Afin, {
    adapted := hdec.adapted
    isLocalMartingale := hMfin_loc
    isCadlag_martingale := hMfin_cadQ
    adapted_variation := hAfin_ad
    isCadlag_variation := hAfin_cadQ
    zero_variation := by filter_upwards with ω; exact hAfin_zero ω
    hasLocallyFiniteVariation := hAfin_fv
    indistinguishable := by
      exact Eventually.of_forall fun ω t ↦ (hMA_eq t ω).symm }⟩

end KeepFin

end Kallenberg.Internal.Semimartingales
