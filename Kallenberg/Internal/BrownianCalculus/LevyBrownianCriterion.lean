/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.StochasticCalculus.TimeChangeDecomposition
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.BrownianCalculus.Covariance

/-! # Auxiliary results: the criterion of Lévy

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.TimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### Elementary helpers -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The σ-field at a constant optional time `c` is `𝓕 c`. -/
private lemma ambientSpace_const_eq (c : ℝ≥0) :
    (isStoppingTime_const 𝓕 c).ambientSpace = 𝓕 c := by
  ext A
  constructor
  · intro h
    have h2 := h.2 c
    have hset : A ∩ {ω : Ω | (fun _ : Ω => (c : WithTop ℝ≥0)) ω ≤ ((c : ℝ≥0) : WithTop ℝ≥0)} = A := by
      ext ω
      refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
      change ((c : ℝ≥0) : WithTop ℝ≥0) ≤ ((c : ℝ≥0) : WithTop ℝ≥0)
      exact le_rfl
    rw [hset] at h2
    exact h2
  · intro h
    refine ⟨𝓕.le c A h, fun t => ?_⟩
    by_cases hct : c ≤ t
    · have hle : ((c : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
        WithTop.coe_le_coe.mpr hct
      have hset : {ω : Ω | (fun _ : Ω => (c : WithTop ℝ≥0)) ω ≤ ((t : ℝ≥0) : WithTop ℝ≥0)} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact hle
      rw [hset, Set.inter_univ]
      exact 𝓕.mono hct A h
    · have hle : ¬ (((c : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0)) := by
        intro hle
        exact hct (WithTop.coe_le_coe.mp hle)
      have hset : {ω : Ω | (fun _ : Ω => (c : WithTop ℝ≥0)) ω ≤ ((t : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hle
      rw [hset, Set.inter_empty]
      exact @MeasurableSet.empty Ω (𝓕 t)

/-- Stopping a continuous local martingale at an optional time gives a continuous local martingale.
-/
private lemma isContinuousLocalMartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
  ⟨isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale
      (hM.continuous.mono fun _ h => h.isRightContinuous) hτ,
    hM.continuous.mono fun _ h => continuous_stoppedProcess h τ⟩

/-- The difference of two continuous local martingales is a continuous local martingale. -/
private lemma IsContinuousLocalMartingale.sub (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω => M t ω - N t ω) := by
  refine ⟨IsLocalMartingale.sub h𝓕 hM.toIsLocalMartingale hN.toIsLocalMartingale
      (hM.continuous.mono fun _ h => h.isRightContinuous)
      (hN.continuous.mono fun _ h => h.isRightContinuous), ?_⟩
  filter_upwards [hM.continuous, hN.continuous] with ω h1 h2
  exact h1.sub h2

/-- Stopping the two arguments of a covariation at constant times stops the covariation at the
smaller time. -/
private lemma isCovariation_stoppedProcess_const (h𝓕 : 𝓕.IsCompleteFor P) {M N V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hCov : IsCovariation 𝓕 P M N V) (a b : ℝ≥0) :
    IsCovariation 𝓕 P (stoppedProcess M (fun _ : Ω => (a : WithTop ℝ≥0)))
      (stoppedProcess N (fun _ : Ω => (b : WithTop ℝ≥0)))
      (fun v ω => V (min v (min a b)) ω) := by
  let τa : Ω → WithTop ℝ≥0 := fun _ => (a : WithTop ℝ≥0)
  let τb : Ω → WithTop ℝ≥0 := fun _ => (b : WithTop ℝ≥0)
  have hτa : IsStoppingTime 𝓕 τa := isStoppingTime_const 𝓕 a
  have hτb : IsStoppingTime 𝓕 τb := isStoppingTime_const 𝓕 b
  have hMa : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τa) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτa
  have h1 : IsCovariation 𝓕 P (stoppedProcess M τa) N (stoppedProcess V τa) :=
    (isCovariation_stoppedProcess h𝓕 hM hN hCov hτa).1
  have h1comm : IsCovariation 𝓕 P N (stoppedProcess M τa) (stoppedProcess V τa) :=
    isCovariation_comm.mp h1
  have h2 := (isCovariation_stoppedProcess h𝓕 hN hMa h1comm hτb).1
  have h2' : IsCovariation 𝓕 P (stoppedProcess M τa) (stoppedProcess N τb)
      (stoppedProcess (stoppedProcess V τa) τb) :=
    isCovariation_comm.mp h2
  refine IsCovariation.congr h𝓕 h2' (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  refine .of_forall fun ω v => ?_
  dsimp only [τa, τb]
  rw [stoppedProcess_const_apply, stoppedProcess_const_apply]
  congr 1
  rw [min_assoc, min_comm b a]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The minimum of a nonnegative time with a fixed nonnegative time tends to that fixed time. -/
private lemma tendsto_min_atTop_nnreal (c : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => ((min r c : ℝ≥0) : ℝ)) atTop (𝓝 (c : ℝ)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop c] with r hr
  rw [min_eq_right hr]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A shifted process stopped at `s + t` tends to its value at `s + t`. -/
private lemma tendsto_shift_min_atTop (X : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    Tendsto (fun r : ℝ≥0 => X (min (s + r) (s + t)) ω) atTop (𝓝 (X (s + t) ω)) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop t] with r hr
  rw [min_eq_right (by gcongr)]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For the time change `r ↦ s + r`, a process that is constant on `[0, s]` is flat on the
time-change intervals. -/
private lemma isTimeChangeFlat_shift_of_const (s : ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    (hconst : ∀ ω, ∀ v ≤ s, X v ω = X s ω) :
    IsTimeChangeFlat P (fun (r : ℝ≥0) (_ : Ω) => s + r) X := by
  filter_upwards with ω r v hleft hv
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr
  · rw [add_zero]
    exact hconst ω v (by simpa using hv)
  · have hsv : s ≤ v := by simpa using hleft 0 hr
    have hge : s + r ≤ v := by
      by_contra hnot
      have hlt : v < s + r := lt_of_not_ge hnot
      have hsub : v - s < r := (tsub_lt_iff_left hsv).mpr (by simpa [add_comm] using hlt)
      obtain ⟨q, hq1, hq2⟩ := exists_between hsub
      have hle := hleft q hq2
      have hvlt : v < s + q := by
        have h' : s + (v - s) < s + q := add_lt_add_right hq1 s
        rwa [add_comm s (v - s), tsub_add_cancel_of_le hsv] at h'
      exact not_lt_of_ge hle hvlt
    have hveq : v = s + r := le_antisymm hv hge
    rw [hveq]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For the time change `r ↦ s + r`, a continuous process that is constant on `[0, s]` is continuous
in the time-change sense. -/
private lemma isTimeChangeContinuous_shift_of_const (s : ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous fun v => X v ω)
    (hconst : ∀ ω, ∀ v ≤ s, X v ω = X s ω) :
    IsTimeChangeContinuous P (fun (r : ℝ≥0) (_ : Ω) => s + r) X := by
  have hflat := isTimeChangeFlat_shift_of_const (P := P) s hconst
  filter_upwards [hcont, hflat] with ω hc hf
  exact ⟨hc, fun r v hleft hv => hf r v hleft hv⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The measurable map from coordinate families indexed by `Fin d × ℝ≥0` to vector-valued paths. -/
private noncomputable def coordToPath {d : ℕ} :
    (Fin d × ℝ≥0 → ℝ) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  fun x t => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => x (i, t))

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The map `coordToPath` is measurable. -/
private lemma measurable_coordToPath {d : ℕ} : Measurable (coordToPath (d := d)) := by
  refine measurable_pi_iff.mpr fun t => ?_
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i => ?_
  exact measurable_pi_apply (i, t)

end Helpers

section ShiftedGaussian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.3, the key conditional Gaussian step: for fixed `s`, the increments
`B (s + t) - B s` of a continuous local martingale with covariance `δ_{ij} min s t` are
conditionally centered Gaussian given `𝓕 s`, with covariance `δ_{ij} min s t`. -/
private theorem isConditionallyCenteredGaussian_shifted (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hBmart : IsLocalMartingale 𝓕 P B)
    (hcov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j)
      fun t _ ↦ if i = j then (t : ℝ) else 0)
    (s : ℝ≥0) :
    IsConditionallyCenteredGaussian (𝓕 s)
      (fun (p : Fin d × ℝ≥0) ω ↦ B (s + p.2) ω p.1 - B s ω p.1)
      (fun p q _ ↦ if p.1 = q.1 then ((min p.2 q.2 : ℝ≥0) : ℝ) else 0) P := by
  classical
  have hBclm : IsContinuousLocalMartingale 𝓕 P B := ⟨hBmart, hcont⟩
  let N : Fin d → ℝ≥0 → Ω → ℝ := fun i u ω ↦ B u ω i
  have hN : ∀ i, IsContinuousLocalMartingale 𝓕 P (N i) := fun i =>
    (isContinuousLocalMartingale_euclidean_iff h𝓕).mp hBclm i
  let τ : ℝ≥0 → Ω → ℝ≥0 := fun r _ ↦ s + r
  have hτ : IsFiniteTimeChange 𝓕 τ :=
    { isStoppingTime := fun r => isStoppingTime_const 𝓕 (s + r)
      mono := fun _ r r' hrr' => add_le_add_right hrr' s
      isRightContinuous := fun _ => (continuous_const.add continuous_id).isRightContinuous }
  let 𝓕s : Filtration ℝ≥0 m := hτ.filtration
  have h𝓕s_rc : 𝓕s.IsRightContinuous := (isRightContinuous_and_isCompleteFor_timeChange (P := P) hτ).1 inferInstance
  have h𝓕s : 𝓕s.IsCompleteFor P := (isRightContinuous_and_isCompleteFor_timeChange (P := P) hτ).2 h𝓕
  have h𝓕s0 : 𝓕s 0 = 𝓕 s := by
    change (isStoppingTime_const 𝓕 (s + 0)).ambientSpace = 𝓕 s
    rw [ambientSpace_const_eq (𝓕 := 𝓕) (s + 0)]
    simp
  let SN : Fin d → ℝ≥0 → ℝ≥0 → Ω → ℝ := fun i a u ω ↦
    stoppedProcess (N i) (fun _ : Ω => (a : WithTop ℝ≥0)) u ω
  have hSN_clm : ∀ i a, IsContinuousLocalMartingale 𝓕 P (SN i a) := fun i a =>
    isContinuousLocalMartingale_stoppedProcess h𝓕 (hN i) (isStoppingTime_const 𝓕 a)
  have hSN_apply : ∀ i a u ω, SN i a u ω = B (min u a) ω i := by
    intro i a u ω
    simpa only [SN, N] using stoppedProcess_const_apply (N i) a u ω
  let F : (Fin d × ℝ≥0) → ℝ≥0 → Ω → ℝ := fun p u ω =>
    SN p.1 (s + p.2) u ω - SN p.1 s u ω
  have hF_clm : ∀ p, IsContinuousLocalMartingale 𝓕 P (F p) := fun p =>
    IsContinuousLocalMartingale.sub h𝓕 (hSN_clm p.1 (s + p.2)) (hSN_clm p.1 s)
  have hF_apply : ∀ p u ω, F p u ω = B (min u (s + p.2)) ω p.1 - B (min u s) ω p.1 := by
    intro p u ω
    simp only [F, hSN_apply]
  have hF_const : ∀ p ω u, u ≤ s → F p u ω = F p s ω := by
    intro p ω u hu
    have hua : u ≤ s + p.2 := le_trans hu le_self_add
    have hmin1 : min u (s + p.2) = u := min_eq_left hua
    have hmin2 : min u s = u := min_eq_left hu
    have hmin3 : min s (s + p.2) = s := min_eq_left le_self_add
    have hmin4 : min s s = s := min_self s
    simp only [hF_apply, hmin1, hmin2, hmin3, hmin4, sub_self]
  have hF_flat : ∀ p, IsTimeChangeFlat P τ (F p) := fun p =>
    isTimeChangeFlat_shift_of_const (P := P) s (hF_const p)
  have hF_tc : ∀ p, IsTimeChangeContinuous P τ (F p) := fun p =>
    isTimeChangeContinuous_shift_of_const (P := P) s (hF_clm p).continuous (hF_const p)
  let Mp : (Fin d × ℝ≥0) → ℝ≥0 → Ω → ℝ := fun p r ω =>
    B (min (s + r) (s + p.2)) ω p.1 - B s ω p.1
  let Cov : (Fin d × ℝ≥0) → (Fin d × ℝ≥0) → ℝ≥0 → Ω → ℝ := fun p q r _ =>
    if p.1 = q.1 then ((min r (min p.2 q.2) : ℝ≥0) : ℝ) else 0
  let ρ : (Fin d × ℝ≥0) → (Fin d × ℝ≥0) → Ω → ℝ := fun p q _ =>
    if p.1 = q.1 then ((min p.2 q.2 : ℝ≥0) : ℝ) else 0
  have hMp_comp : ∀ p, IsContinuousLocalMartingale 𝓕s P (fun r ω => F p (τ r ω) ω) := fun p =>
    isLocalMartingale_comp_timeChange h𝓕 hτ (hF_clm p) (hF_flat p)
  have hF_comp : ∀ p ω r, F p (τ r ω) ω = Mp p r ω := by
    intro p ω r
    simp only [F, Mp, hSN_apply, τ]
    have hmin : min (s + r) s = s := min_eq_right le_self_add
    rw [hmin]
  have hMp : ∀ p, IsContinuousLocalMartingale 𝓕s P (Mp p) := fun p =>
    IsContinuousLocalMartingale.congr h𝓕s (hMp_comp p) (.of_forall fun ω r => hF_comp p ω r)
  let DF : (Fin d × ℝ≥0) → (Fin d × ℝ≥0) → ℝ≥0 → Ω → ℝ := fun p q v _ =>
    if p.1 = q.1 then
      ((min v (min (s + p.2) (s + q.2)) : ℝ≥0) : ℝ) - ((min v s : ℝ≥0) : ℝ)
    else 0
  have hFcov : ∀ p q, IsCovariation 𝓕 P (F p) (F q) (DF p q) := by
    intro p q
    let V : ℝ≥0 → Ω → ℝ := fun v _ => if p.1 = q.1 then (v : ℝ) else 0
    have hV : IsCovariation 𝓕 P (N p.1) (N q.1) V := hcov p.1 q.1
    have h_ab := isCovariation_stoppedProcess_const h𝓕 (hN p.1) (hN q.1) hV (s + p.2) (s + q.2)
    have h_as := isCovariation_stoppedProcess_const h𝓕 (hN p.1) (hN q.1) hV (s + p.2) s
    have h_sb := isCovariation_stoppedProcess_const h𝓕 (hN p.1) (hN q.1) hV s (s + q.2)
    have h_ss := isCovariation_stoppedProcess_const h𝓕 (hN p.1) (hN q.1) hV s s
    have hMb : IsCovariation 𝓕 P (F p) (SN q.1 (s + q.2))
        (fun v ω => V (min v (min (s + p.2) (s + q.2))) ω - V (min v (min s (s + q.2))) ω) := by
      have hlin := isCovariation_linear h𝓕 (hSN_clm p.1 (s + p.2)) (hSN_clm p.1 s)
        (hSN_clm q.1 (s + q.2)) h_ab h_sb 1 (-1)
      refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P _) ?_
      · refine .of_forall fun ω v => ?_
        simp only [F, one_mul, neg_one_mul]
        ring
      · refine .of_forall fun ω v => ?_
        simp only [one_mul, neg_one_mul]
        ring
    have hMs : IsCovariation 𝓕 P (F p) (SN q.1 s)
        (fun v ω => V (min v (min (s + p.2) s)) ω - V (min v (min s s)) ω) := by
      have hlin := isCovariation_linear h𝓕 (hSN_clm p.1 (s + p.2)) (hSN_clm p.1 s)
        (hSN_clm q.1 s) h_as h_ss 1 (-1)
      refine IsCovariation.congr h𝓕 hlin ?_ (Indistinguishable.refl P _) ?_
      · refine .of_forall fun ω v => ?_
        simp only [F, one_mul, neg_one_mul]
        ring
      · refine .of_forall fun ω v => ?_
        simp only [one_mul, neg_one_mul]
        ring
    have hlin2 := isCovariation_linear_right h𝓕 (hF_clm p) (hSN_clm q.1 (s + q.2))
      (hSN_clm q.1 s) hMb hMs 1 (-1)
    refine IsCovariation.congr h𝓕 hlin2 (Indistinguishable.refl P _) ?_ ?_
    · refine .of_forall fun ω v => ?_
      simp only [F, one_mul, neg_one_mul]
      ring
    · refine .of_forall fun ω v => ?_
      simp only [DF, V, one_mul, neg_one_mul]
      by_cases hij : p.1 = q.1
      · simp only [hij, ite_true]
        have h1 : min s (s + q.2) = s := min_eq_left le_self_add
        have h2 : min (s + p.2) s = s := min_eq_right le_self_add
        have h3 : min s s = s := min_self s
        rw [h1, h2, h3]
        ring
      · simp only [hij, ite_false]
        ring
  have hMp_cov_comp : ∀ p q, IsCovariation 𝓕s P (fun r ω => F p (τ r ω) ω)
      (fun r ω => F q (τ r ω) ω) (fun r ω => DF p q (τ r ω) ω) := by
    intro p q
    have hsem := isSemimartingaleCovariation_of_isCovariation (hF_clm p) (hF_clm q) (hFcov p q)
    have hsem_shift := isSemimartingaleCovariation_timeChange h𝓕 hτ (hF_tc p) (hF_tc q) hsem
    exact isCovariation_of_isSemimartingaleCovariation h𝓕s (hMp_comp p) (hMp_comp q) hsem_shift
  have hDF_congr : ∀ p q ω r, DF p q (τ r ω) ω = Cov p q r ω := by
    intro p q ω r
    simp only [DF, Cov, τ]
    by_cases hij : p.1 = q.1
    · simp only [hij, ite_true]
      rw [min_add_add_left s p.2 q.2, min_add_add_left s r (min p.2 q.2)]
      have hmin : min (s + r) s = s := min_eq_right le_self_add
      rw [hmin, NNReal.coe_add, add_sub_cancel_left]
    · simp only [hij, ite_false]
  have hCov_shift : ∀ p q, IsCovariation 𝓕s P (Mp p) (Mp q) (Cov p q) := by
    intro p q
    refine IsCovariation.congr h𝓕s (hMp_cov_comp p q) ?_ ?_ ?_
    · refine .of_forall fun ω r => hF_comp p ω r
    · refine .of_forall fun ω r => hF_comp q ω r
    · refine .of_forall fun ω r => hDF_congr p q ω r
  have hMp0 : ∀ p, ∀ᵐ ω ∂P, Mp p 0 ω = 0 := by
    intro p
    refine .of_forall fun ω => ?_
    simp only [Mp]
    have hmin : min (s + 0) (s + p.2) = s := by
      rw [add_zero]
      exact min_eq_left le_self_add
    rw [hmin, sub_self]
  have hρ_meas : ∀ p q, Measurable[𝓕s 0] (ρ p q) := fun p q => measurable_const
  have hlim : ∀ p q, ∀ᵐ ω ∂P, Tendsto (fun r => Cov p q r ω) atTop (𝓝 (ρ p q ω)) := by
    intro p q
    refine .of_forall fun ω => ?_
    simp only [Cov, ρ]
    by_cases hij : p.1 = q.1
    · simp only [hij, ite_true]
      exact tendsto_min_atTop_nnreal (min p.2 q.2)
    · simp only [hij, ite_false]
      exact tendsto_const_nhds
  have hXlim : ∀ p, ∀ᵐ ω ∂P, Tendsto (fun r => Mp p r ω) atTop
      (𝓝 (B (s + p.2) ω p.1 - B s ω p.1)) := by
    intro p
    refine .of_forall fun ω => ?_
    have h1 : Tendsto (fun r : ℝ≥0 => B (min (s + r) (s + p.2)) ω p.1) atTop
        (𝓝 (B (s + p.2) ω p.1)) := tendsto_shift_min_atTop (fun u ω => B u ω p.1) s p.2 ω
    exact h1.sub_const (B s ω p.1)
  have hres := isConditionallyCenteredGaussian_of_tendsto h𝓕s hMp hMp0 hCov_shift hρ_meas hlim hXlim
  rw [h𝓕s0] at hres
  exact hres

/-- Under the covariation hypotheses of Lévy's criterion, `B` has independent future increments. -/
private theorem hasIndepFutureIncrements_of_isLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (hBmart : IsLocalMartingale 𝓕 P B)
    (hcov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j)
      fun t _ ↦ if i = j then (t : ℝ) else 0) :
    HasIndepFutureIncrements B 𝓕 P := by
  refine ⟨fun t => (hBmart.stronglyAdapted t).measurable, fun s => ?_⟩
  have hGaus := isConditionallyCenteredGaussian_shifted h𝓕 hcont hBmart hcov s
  have hcoord_meas : ∀ (i : Fin d) (u : ℝ≥0), Measurable (fun ω => B u ω i) := by
    intro i u
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      ((hBmart.stronglyAdapted u).measurable.mono (𝓕.le u) le_rfl)
  let Xcoord : (Fin d × ℝ≥0) → Ω → ℝ := fun p ω => B (s + p.2) ω p.1 - B s ω p.1
  have hXmeas : ∀ p : Fin d × ℝ≥0, Measurable (Xcoord p) := fun p =>
    (hcoord_meas p.1 (s + p.2)).sub (hcoord_meas p.1 s)
  have hIndepCoord : Indep
      (MeasurableSpace.comap (fun ω (p : Fin d × ℝ≥0) => Xcoord p ω) inferInstance) (𝓕 s) P :=
    indep_of_isConditionallyCenteredGaussian (𝓕.le s) hXmeas hGaus
  let Xvec : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) := fun ω t => B (s + t) ω - B s ω
  have hcomp : Xvec = coordToPath ∘ (fun ω (p : Fin d × ℝ≥0) => Xcoord p ω) := by
    funext ω t
    simp only [Xvec, Xcoord, Function.comp_apply, coordToPath]
    ext i
    simp
  have hle : MeasurableSpace.comap Xvec inferInstance ≤
      MeasurableSpace.comap (fun ω (p : Fin d × ℝ≥0) => Xcoord p ω) inferInstance := by
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_coordToPath (d := d)).comap_le
  exact indep_of_indep_of_le_left hIndepCoord hle

/-- Under the covariance hypotheses of Lévy's criterion and `B 0 = 0`, `B` is a Brownian motion in
`ℝᵈ`. -/
private theorem isBrownianVec_of_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (hBmart : IsLocalMartingale 𝓕 P B)
    (hcov : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j)
      fun t _ ↦ if i = j then (t : ℝ) else 0) :
    IsBrownianVec B P := by
  have hGaus0 := isConditionallyCenteredGaussian_shifted h𝓕 hcont hBmart hcov 0
  have hρ_sym : ∀ p q : Fin d × ℝ≥0,
      (if p.1 = q.1 then ((min p.2 q.2 : ℝ≥0) : ℝ) else 0) =
        (if q.1 = p.1 then ((min q.2 p.2 : ℝ≥0) : ℝ) else 0) := by
    intro p q
    by_cases h : p.1 = q.1
    · simp only [h, ite_true, min_comm q.2 p.2]
    · have h' : q.1 ≠ p.1 := fun h' => h h'.symm
      simp only [h, h', ite_false]
  have hG := isGaussianProcess_of_isConditionallyCenteredGaussian (𝓖 := 𝓕 0) (𝓕.le 0) hρ_sym hGaus0
  let Y : (Fin d × ℝ≥0) → Ω → ℝ := fun p ω => B p.2 ω p.1
  have hX0_Y : ∀ p : Fin d × ℝ≥0,
      (fun ω => B (0 + p.2) ω p.1 - B 0 ω p.1) =ᵐ[P] Y p := by
    intro p
    filter_upwards [h0] with ω hω
    simp [Y, hω]
  have hGY : IsGaussianProcess Y P := hG.1.congr hX0_Y
  have hcovY : ∀ p q : Fin d × ℝ≥0,
      cov[Y p, Y q; P] = (if p.1 = q.1 then ((min p.2 q.2 : ℝ≥0) : ℝ) else 0) := by
    intro p q
    rw [covariance_congr_ae (hX0_Y p).symm (hX0_Y q).symm]
    exact hG.2.2 p q
  have hmeanY : ∀ p : Fin d × ℝ≥0, ∫ ω, Y p ω ∂P = 0 := by
    intro p
    rw [← integral_congr_ae (hX0_Y p)]
    exact hG.2.1 p
  refine ⟨fun i => ?_, ?_⟩
  · have hGi : IsGaussianProcess (fun (t : ℝ≥0) (ω : Ω) => Y (i, t) ω) P := by
      simpa [Function.comp_def, Y] using hGY.comp_right (fun t : ℝ≥0 => (i, t))
    have hmeani : ∀ t : ℝ≥0, ∫ ω, Y (i, t) ω ∂P = 0 := fun t => hmeanY (i, t)
    have hcovi : ∀ s t : ℝ≥0, s ≤ t →
        cov[fun ω => Y (i, s) ω, fun ω => Y (i, t) ω; P] = (s : ℝ) := by
      intro s t hst
      have h := hcovY (i, s) (i, t)
      simpa [hst, min_eq_left hst] using h
    have hpre : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Ω) => Y (i, t) ω) P :=
      IsGaussianProcess.isPreBrownianReal_of_covariance hGi hmeani hcovi
    refine ⟨hpre, ?_⟩
    filter_upwards [hcont] with ω hω
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω
  · have hGsig : IsGaussianProcess
        (fun (p : Sigma (fun _ : Fin d => ℝ≥0)) ω => B p.2 ω p.1) P := by
      have hcomp := hGY.comp_right (fun (p : Sigma (fun _ : Fin d => ℝ≥0)) => (p.1, p.2))
      simpa [Function.comp_def, Y] using hcomp
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (i : Fin d) (t : ℝ≥0) ω => B t ω i) hGsig ?_ ?_
    · intro i t
      simpa [Y] using hGY.aemeasurable (i, t)
    · intro i j hij s t
      have h := hcovY (i, s) (j, t)
      simpa [hij] using h

end ShiftedGaussian

section Criterion

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.3 (Lévy): a continuous process `B` in `ℝ^d`, `0` at time `0`, is an
`𝓕`-Brownian motion iff it is a local `𝓕`-martingale with `[B^i, B^j]_t = δ_{ij} t` almost surely.
-/
theorem isFiltrationBrownianVec_iff_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsFiltrationBrownianVec 𝓕 P B ↔ IsLocalMartingale 𝓕 P B ∧
      ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j)
        fun t _ ↦ if i = j then (t : ℝ) else 0 := by
  constructor
  · intro hB
    have hiso := (isIsotropicWithRate_brownian h𝓕).1 d B hB
    refine ⟨hiso.isContinuousLocalMartingale.toIsLocalMartingale, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij
      simpa using hiso.isCovariation_self i
    · simpa [hij] using hiso.isCovariation_of_ne i j hij
  · rintro ⟨hBmart, hcov⟩
    refine ⟨isBrownianVec_of_isCovariation h𝓕 hcont h0 hBmart hcov, ?_⟩
    exact hasIndepFutureIncrements_of_isLocalMartingale h𝓕 hcont hBmart hcov

end Criterion

end Kallenberg.Internal.BrownianCalculus
