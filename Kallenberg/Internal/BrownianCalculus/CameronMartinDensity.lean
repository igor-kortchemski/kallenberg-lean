/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.FiniteLinearCombination
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.BrownianPathChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralExistence
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Brownian.PathProperties
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: the density of a shifted Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.CameronMartin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-- Distinct coordinates of a filtration Brownian vector have zero covariation. -/
private lemma isCovariation_brownian_ne {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {i j : Fin d} (hij : i ≠ j) :
    IsCovariation F P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j) (fun _ _ ↦ 0) := by
  have hclm (k : Fin d) : IsContinuousLocalMartingale F P (fun t ω ↦ B t ω k) :=
    (isCovariation_brownian (hB.isBrownianVec.isBrownianReal k)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) k))).1
  let s : ℝ := Real.sqrt 2
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  have hplus := isFiltrationBrownianReal_pair_linear hB i j hij 1 (by norm_num)
  have hminus := isFiltrationBrownianReal_pair_linear hB i j hij (-1) (by norm_num)
  have hC := isCovariation_brownian hplus.isBrownianReal hplus.hasIndepFutureIncrements
  have hD := isCovariation_brownian hminus.isBrownianReal hminus.hasIndepFutureIncrements
  have hS : IsCovariation F P (fun t ω ↦ B t ω i + B t ω j) (fun t ω ↦ B t ω i + B t ω j)
      (fun t _ ↦ 2 * (t : ℝ)) := by
    have hsc := isCovariation_const_mul hC.2 s s
    refine IsCovariation.congr hF hsc ?_ ?_ ?_
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      rw [hs2]
  have hDcov : IsCovariation F P (fun t ω ↦ B t ω i - B t ω j) (fun t ω ↦ B t ω i - B t ω j)
      (fun t _ ↦ 2 * (t : ℝ)) := by
    have hsc := isCovariation_const_mul hD.2 s s
    refine IsCovariation.congr hF hsc ?_ ?_ ?_
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      field_simp [hs_ne]
      ring
    · filter_upwards with ω t
      rw [hs2]
  have hp := isCovariation_polarization hF (hclm i) (hclm j) hS hDcov
  refine IsCovariation.congr hF hp (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards with ω t
  simp

/-- Covariation of two Brownian coordinates, with zero off the diagonal. -/
private lemma isCovariation_brownian_ite {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) (i j : Fin d) :
    IsCovariation F P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j)
      (fun u _ ↦ if i = j then (u : ℝ) else 0) := by
  have hclm (k : Fin d) : IsContinuousLocalMartingale F P (fun t ω ↦ B t ω k) :=
    (isCovariation_brownian (hB.isBrownianVec.isBrownianReal k)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) k))).1
  by_cases hij : i = j
  · subst j
    simpa using (isCovariation_brownian (hB.isBrownianVec.isBrownianReal i)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) i))).2
  · simpa [hij] using isCovariation_brownian_ne hF hB hij

/-- Covariation of Brownian coordinates stopped at deterministic times. -/
private lemma isCovariation_stopped_brownian {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) (i j : Fin d) (s r : ℝ≥0) :
    IsCovariation F P (stoppedProcess (fun t ω ↦ B t ω i) (fun _ ↦ (s : WithTop ℝ≥0)))
      (stoppedProcess (fun t ω ↦ B t ω j) (fun _ ↦ (r : WithTop ℝ≥0)))
      (fun u _ ↦ if i = j then ((min u (min s r) : ℝ≥0) : ℝ) else 0) := by
  have hclm (k : Fin d) : IsContinuousLocalMartingale F P (fun t ω ↦ B t ω k) :=
    (isCovariation_brownian (hB.isBrownianVec.isBrownianReal k)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) k))).1
  have hbase := isCovariation_brownian_ite hF hB j i
  have hright0 := (isCovariation_stoppedProcess hF (hclm j) (hclm i) hbase
    (isStoppingTime_const F r)).1
  have hright := isCovariation_comm.1 hright0
  have hboth := (isCovariation_stoppedProcess hF (hclm i)
    (isContinuousLocalMartingale_stoppedProcess hF (hclm j) (isStoppingTime_const F r)) hright
    (isStoppingTime_const F s)).1
  refine IsCovariation.congr hF hboth (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards with x u
  by_cases hij : i = j
  · subst j
    simp only [stoppedProcess, untopA_min_coe, ite_true]
    rw [show min (min u s) r = min u (min s r) by simp [min_comm, min_left_comm]]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, stoppedProcess]

/-- Covariation of a stopped Brownian coordinate and a stopped stochastic integral. -/
private lemma isCovariation_stopped_brownian_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {g : Fin d → ℝ≥0 → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral F P (fun t ω ↦ B t ω i) (fun t _ ↦ g i t) (J i))
    (i j : Fin d) (s r : ℝ≥0) :
    IsCovariation F P (stoppedProcess (fun t ω ↦ B t ω j) (fun _ ↦ (s : WithTop ℝ≥0)))
      (stoppedProcess (J i) (fun _ ↦ (r : WithTop ℝ≥0)))
      (fun u _ ↦ if i = j then ∫ v in Set.Ioc 0 (min u (min s r)), g i v ∂lebesgueNNReal else 0) := by
  have hclm (k : Fin d) : IsContinuousLocalMartingale F P (fun t ω ↦ B t ω k) :=
    (isCovariation_brownian (hB.isBrownianVec.isBrownianReal k)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) k))).1
  have hbase := (hJ i).isCovariation (fun t ω ↦ B t ω j)
    (fun u _ ↦ if i = j then (u : ℝ) else 0) (hclm j) (isCovariation_brownian_ite hF hB i j)
  have hleft := (isCovariation_stoppedProcess hF (hJ i).isContinuousLocalMartingale
    (hclm j) hbase (isStoppingTime_const F r)).1
  have hright := isCovariation_comm.1 hleft
  have hboth0 := (isCovariation_stoppedProcess hF (hclm j)
    (isContinuousLocalMartingale_stoppedProcess hF (hJ i).isContinuousLocalMartingale
      (isStoppingTime_const F r)) hright (isStoppingTime_const F s)).1
  have hboth := hboth0
  refine IsCovariation.congr hF hboth (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards with x u
  by_cases hij : i = j
  · subst j
    simp only [stoppedProcess, untopA_min_coe, ite_true, finiteVariationIntegral_time_eq_integral]
    rw [show min (min u s) r = min u (min s r) by simp [min_comm, min_left_comm]]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, stoppedProcess, finiteVariationIntegral_zero_right]

/-- Covariation of two stochastic integrals stopped at the same deterministic time. -/
private lemma isCovariation_stopped_integral_integral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {g : Fin d → ℝ≥0 → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral F P (fun t ω ↦ B t ω i) (fun t _ ↦ g i t) (J i))
    (i j : Fin d) (r : ℝ≥0) :
    IsCovariation F P (stoppedProcess (J i) (fun _ ↦ (r : WithTop ℝ≥0)))
      (stoppedProcess (J j) (fun _ ↦ (r : WithTop ℝ≥0)))
      (fun u _ ↦ if i = j then ∫ v in Set.Ioc 0 (min u r), g i v * g i v ∂lebesgueNNReal else 0) := by
  have hbase := isCovariation_isStochasticIntegral hF (hJ i) (hJ j)
    (isCovariation_brownian_ite hF hB i j)
  have hleft := (isCovariation_stoppedProcess hF (hJ i).isContinuousLocalMartingale
    (hJ j).isContinuousLocalMartingale hbase (isStoppingTime_const F r)).1
  have hright := isCovariation_comm.1 hleft
  have hboth0 := (isCovariation_stoppedProcess hF (hJ j).isContinuousLocalMartingale
    (isContinuousLocalMartingale_stoppedProcess hF (hJ i).isContinuousLocalMartingale
      (isStoppingTime_const F r)) hright (isStoppingTime_const F r)).1
  have hboth := isCovariation_comm.1 hboth0
  refine IsCovariation.congr hF hboth (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_
  filter_upwards with x u
  by_cases hij : i = j
  · subst j
    simp only [stoppedProcess, untopA_min_coe, ite_true, finiteVariationIntegral_time_eq_integral]
    rw [show min (min u r) r = min u r by simp [min_comm]]
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, stoppedProcess, finiteVariationIntegral_zero_right]

/-- The Brownian coordinates up to a finite horizon and the terminal stochastic integral form a
centered Gaussian family with their deterministic covariances. -/
private lemma isGaussianProcess_cameronMartin_terminal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {g : Fin d → ℝ≥0 → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral F P (fun t ω ↦ B t ω i) (fun t _ ↦ g i t) (J i))
    (t : ℝ≥0) :
    let T := (Fin d × Set.Iic t) ⊕ Unit
    let X : T → Ω → ℝ := fun a ↦ match a with
      | Sum.inl (i, s) => fun x => B s.1 x i
      | Sum.inr _ => fun x => ∑ i, J i t x
    let ρ : T → T → ℝ := fun a b ↦ match a, b with
      | Sum.inl (i, s), Sum.inl (j, r) => if i = j then ((min s.1 r.1 : ℝ≥0) : ℝ) else 0
      | Sum.inl (i, s), Sum.inr _ => ∑ l, if l = i then ∫ v in Set.Ioc 0 s.1, g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inl (j, r) => ∑ l, if l = j then ∫ v in Set.Ioc 0 r.1, g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inr _ => ∑ k, ∑ l, if k = l then
          ∫ v in Set.Ioc 0 t, g k v * g k v ∂lebesgueNNReal else 0
    IsGaussianProcess X P ∧ (∀ a, ∫ x, X a x ∂P = 0) ∧ ∀ a b, cov[X a, X b; P] = ρ a b := by
  dsimp only
  let X : ((Fin d × Set.Iic t) ⊕ Unit) → Ω → ℝ := fun a ↦ match a with
    | Sum.inl (i, s) => fun x => B s.1 x i
    | Sum.inr _ => fun x => ∑ i, J i t x
  let ρ : ((Fin d × Set.Iic t) ⊕ Unit) → ((Fin d × Set.Iic t) ⊕ Unit) → ℝ :=
    fun a b ↦ match a, b with
      | Sum.inl (i, s), Sum.inl (j, r) => if i = j then ((min s.1 r.1 : ℝ≥0) : ℝ) else 0
      | Sum.inl (i, s), Sum.inr _ => ∑ l, if l = i then ∫ v in Set.Ioc 0 s.1, g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inl (j, r) => ∑ l, if l = j then ∫ v in Set.Ioc 0 r.1, g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inr _ => ∑ k, ∑ l, if k = l then
          ∫ v in Set.Ioc 0 t, g k v * g k v ∂lebesgueNNReal else 0
  change IsGaussianProcess X P ∧ (∀ a, ∫ x, X a x ∂P = 0) ∧ ∀ a b, cov[X a, X b; P] = ρ a b
  let M : ((Fin d × Set.Iic t) ⊕ Unit) → ℝ≥0 → Ω → ℝ := fun a u x ↦ match a with
    | Sum.inl (i, s) => stoppedProcess (fun v y => B v y i) (fun _ => (s.1 : WithTop ℝ≥0)) u x
    | Sum.inr _ => ∑ i, stoppedProcess (J i) (fun _ => (t : WithTop ℝ≥0)) u x
  let C : ((Fin d × Set.Iic t) ⊕ Unit) → ((Fin d × Set.Iic t) ⊕ Unit) → ℝ≥0 → Ω → ℝ :=
    fun a b u _ ↦ match a, b with
      | Sum.inl (i, s), Sum.inl (j, r) =>
          if i = j then ((min u (min s.1 r.1) : ℝ≥0) : ℝ) else 0
      | Sum.inl (i, s), Sum.inr _ => ∑ l, if l = i then
          ∫ v in Set.Ioc 0 (min u (min s.1 t)), g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inl (j, r) => ∑ l, if l = j then
          ∫ v in Set.Ioc 0 (min u (min r.1 t)), g l v ∂lebesgueNNReal else 0
      | Sum.inr _, Sum.inr _ => ∑ k, ∑ l, if k = l then
          ∫ v in Set.Ioc 0 (min u t), g k v * g k v ∂lebesgueNNReal else 0
  have hclm (i : Fin d) : IsContinuousLocalMartingale F P (fun u x ↦ B u x i) :=
    (isCovariation_brownian (hB.isBrownianVec.isBrownianReal i)
      (hasIndepFutureIncrements_brownian_linear hB.hasIndepFutureIncrements
        (EuclideanSpace.proj (𝕜 := ℝ) i))).1
  have hM : ∀ a, IsContinuousLocalMartingale F P (M a) := by
    rintro (⟨i, s⟩ | ⟨⟩)
    · exact isContinuousLocalMartingale_stoppedProcess hF (hclm i) (isStoppingTime_const F s.1)
    · change IsContinuousLocalMartingale F P
        (fun u x ↦ ∑ i, stoppedProcess (J i) (fun _ ↦ (t : WithTop ℝ≥0)) u x)
      classical
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty =>
          have hzero := (isCovariation_const (P := P) (𝓕 := F) (ξ := fun _ ↦ (0 : ℝ))
            measurable_const).1
          simpa using hzero
      | @insert a A ha ih =>
          have hadd := IsContinuousLocalMartingale.add hF
            (isContinuousLocalMartingale_stoppedProcess hF (hJ a).isContinuousLocalMartingale
              (isStoppingTime_const F t)) ih
          simpa only [Finset.sum_insert ha] using hadd
  have hM0 : ∀ a, ∀ᵐ x ∂P, M a 0 x = 0 := by
    rintro (⟨i, s⟩ | ⟨⟩)
    · filter_upwards [(hB.isBrownianVec.isBrownianReal i).eval_zero_ae_eq_zero] with x hx
      dsimp only [M]
      rw [stoppedProcess_zero_time, hx]
    · filter_upwards [ae_all_iff.2 fun i ↦ (hJ i).zero] with x hx
      dsimp only [M]
      simp_rw [stoppedProcess_zero_time]
      simp [hx]
  have hC : ∀ a b, IsCovariation F P (M a) (M b) (C a b) := by
    rintro (⟨i, s⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩)
    · exact isCovariation_stopped_brownian hF hB i j s.1 r.1
    · have hleft := isCovariation_finsetSum_left hF
        (fun l ↦ isContinuousLocalMartingale_stoppedProcess hF (hJ l).isContinuousLocalMartingale
          (isStoppingTime_const F t))
        (isContinuousLocalMartingale_stoppedProcess hF (hclm i) (isStoppingTime_const F s.1))
        (fun l ↦ isCovariation_comm.1
          (isCovariation_stopped_brownian_integral hF hB hJ l i s.1 t))
        Finset.univ (fun _ ↦ 1)
      have hcomm := isCovariation_comm.1 hleft.2
      simpa only [M, C, one_mul] using hcomm
    · have hleft := isCovariation_finsetSum_left hF
        (fun l ↦ isContinuousLocalMartingale_stoppedProcess hF (hJ l).isContinuousLocalMartingale
          (isStoppingTime_const F t))
        (isContinuousLocalMartingale_stoppedProcess hF (hclm j) (isStoppingTime_const F r.1))
        (fun l ↦ isCovariation_comm.1
          (isCovariation_stopped_brownian_integral hF hB hJ l j r.1 t))
        Finset.univ (fun _ ↦ 1)
      simpa only [M, C, one_mul] using hleft.2
    · have hself := isCovariation_finsetSum_self hF
        (fun l ↦ isContinuousLocalMartingale_stoppedProcess hF (hJ l).isContinuousLocalMartingale
          (isStoppingTime_const F t))
        (fun k l ↦ isCovariation_stopped_integral_integral hF hB hJ k l t)
        Finset.univ (fun _ ↦ 1)
      simpa only [M, C, one_mul] using hself
  have hlim : ∀ a b, ∀ᵐ x ∂P, Tendsto (fun u ↦ C a b u x) atTop (𝓝 (ρ a b)) := by
    rintro (⟨i, s⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩) <;>
      refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    · filter_upwards [eventually_ge_atTop (min s.1 r.1)] with u hu
      by_cases hij : i = j
      · subst j
        simp only [C, ρ, ite_true]
        rw [min_eq_right hu]
      · simp [C, ρ, hij]
    · filter_upwards [eventually_ge_atTop (min s.1 t)] with u hu
      have hst : min s.1 t = s.1 := min_eq_left s.2
      simp only [C, ρ, hst]
      rw [hst] at hu
      rw [min_eq_right hu]
    · filter_upwards [eventually_ge_atTop (min r.1 t)] with u hu
      have hrt : min r.1 t = r.1 := min_eq_left r.2
      simp only [C, ρ, hrt]
      rw [hrt] at hu
      rw [min_eq_right hu]
    · filter_upwards [eventually_ge_atTop t] with u hu
      simp only [C, ρ]
      rw [min_eq_right hu]
  have hX : ∀ a, ∀ᵐ x ∂P, Tendsto (fun u ↦ M a u x) atTop (𝓝 (X a x)) := by
    rintro (⟨i, s⟩ | ⟨⟩) <;> refine .of_forall fun x ↦ tendsto_const_nhds.congr' ?_
    · filter_upwards [eventually_ge_atTop s.1] with u hu
      change B s.1 x i = stoppedProcess (fun v y ↦ B v y i) (fun _ ↦ (s.1 : WithTop ℝ≥0)) u x
      symm
      exact (stoppedProcess_eq_of_ge (u := fun v y ↦ B v y i)
        (τ := fun _ : Ω ↦ (s.1 : WithTop ℝ≥0)) (i := u) (ω := x)
        (show (s.1 : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) by exact_mod_cast hu)).trans
          (congrArg (fun v : ℝ≥0 ↦ B v x i) (WithTop.untopA_coe_nnreal s.1))
    · filter_upwards [eventually_ge_atTop t] with u hu
      change (∑ i, J i t x) = ∑ i, stoppedProcess (J i) (fun _ ↦ (t : WithTop ℝ≥0)) u x
      exact Finset.sum_congr rfl fun i _ ↦ by
        symm
        exact (stoppedProcess_eq_of_ge (u := J i)
          (τ := fun _ : Ω ↦ (t : WithTop ℝ≥0)) (i := u) (ω := x)
          (show (t : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) by exact_mod_cast hu)).trans
            (congrArg (fun v : ℝ≥0 ↦ J i v x) (WithTop.untopA_coe_nnreal t))
  have hcond := isConditionallyCenteredGaussian_of_tendsto hF hM hM0 hC
    (fun _ _ ↦ measurable_const) hlim hX
  have hsym : ∀ a b, ρ a b = ρ b a := by
    rintro (⟨i, s⟩ | ⟨⟩) (⟨j, r⟩ | ⟨⟩) <;> simp [ρ, eq_comm, min_comm]
  exact isGaussianProcess_of_isConditionallyCenteredGaussian (F.le 0) hsym hcond

/-- For a centered jointly Gaussian pair, the complex exponential with imaginary coefficient on
one variable and real coefficient one on the other has the Cameron–Martin form. -/
private lemma integral_gaussian_pair_exp {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G N : Ω → ℝ}
    (hpair : HasGaussianLaw (fun x ↦ (G x, N x)) P)
    (hmeanG : ∫ x, G x ∂P = 0) (hmeanN : ∫ x, N x ∂P = 0) :
    ∫ x, Complex.exp (Complex.I * (G x : ℝ) + (N x : ℝ) - (Var[N; P] / 2 : ℝ)) ∂P =
      Complex.exp (-(Var[G; P] / 2 : ℝ) + Complex.I * (cov[G, N; P] : ℝ)) := by
  let a : ℝ := if Var[N; P] = 0 then 0 else cov[G, N; P] / Var[N; P]
  let R : Ω → ℝ := G - a • N
  have hmemG : MemLp G 2 P := hpair.fst.memLp_two
  have hmemN : MemLp N 2 P := hpair.snd.memLp_two
  have ha : a * Var[N; P] = cov[G, N; P] := by
    by_cases hv : Var[N; P] = 0
    · have hN0 : ∀ᵐ x ∂P, N x = 0 := by
        filter_upwards [ae_eq_integral_of_variance_eq_zero hmemN hv] with x hx
        simpa [hmeanN] using hx
      have hcov0 : cov[G, N; P] = 0 := by
        rw [covariance]
        simp_rw [hmeanN, sub_zero]
        rw [← integral_zero]
        exact integral_congr_ae (hN0.mono fun x hx ↦ by simp [hx])
      simp [a, hv, hcov0]
    · simp only [a, hv, ↓reduceIte]
      field_simp
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hpair' : HasGaussianLaw (fun x ↦ (R x, N x)) P := by
    simpa [L, R, Function.comp_def] using hpair.map L
  have hmemR : MemLp R 2 P := hpair'.fst.memLp_two
  have hmeanR : ∫ x, R x ∂P = 0 := by
    change ∫ x, (G - a • N) x ∂P = 0
    change ∫ x, G x - a * N x ∂P = 0
    rw [integral_sub (hmemG.integrable (by simp))
      ((hmemN.const_mul a).integrable (by simp)), integral_const_mul, hmeanG, hmeanN]
    simp
  have hcovRN : cov[R, N; P] = 0 := by
    change cov[G - a • N, N; P] = 0
    rw [covariance_sub_left hmemG (hmemN.const_smul a) hmemN,
      covariance_smul_left, covariance_self hmemN.aemeasurable]
    exact sub_eq_zero.mpr ha.symm
  have hindep : IndepFun R N P := hpair'.indepFun_of_covariance_eq_zero hcovRN
  have hvarR : Var[R; P] = Var[G; P] - 2 * (a * cov[G, N; P]) + a ^ 2 * Var[N; P] := by
    change Var[G - a • N; P] = _
    rw [variance_sub hmemG (hmemN.const_smul a), variance_smul,
      covariance_smul_right]
  have hfactor := hindep.integral_fun_comp_mul_comp hpair'.fst.aemeasurable hpair.snd.aemeasurable
    (f := fun x : ℝ ↦ Complex.exp (Complex.I * x))
    (g := fun y : ℝ ↦ Complex.exp ((1 + Complex.I * (a : ℝ)) * y))
    (by fun_prop) (by fun_prop)
  have hlawR : HasLaw R (gaussianReal (∫ x, R x ∂P) (Var[R; P]).toNNReal) P :=
    ⟨hpair'.fst.aemeasurable, hpair'.fst.map_eq_gaussianReal⟩
  have hlawN : HasLaw N (gaussianReal (∫ x, N x ∂P) (Var[N; P]).toNNReal) P :=
    ⟨hpair.snd.aemeasurable, hpair.snd.map_eq_gaussianReal⟩
  calc
    ∫ x, Complex.exp (Complex.I * (G x : ℝ) + (N x : ℝ) - (Var[N; P] / 2 : ℝ)) ∂P =
        Complex.exp (-(Var[N; P] / 2 : ℝ)) *
          ∫ x, Complex.exp (Complex.I * (R x : ℝ)) *
            Complex.exp ((1 + Complex.I * (a : ℝ)) * (N x : ℝ)) ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change Complex.exp (Complex.I * (G x : ℝ) + (N x : ℝ) - (Var[N; P] / 2 : ℝ)) =
        Complex.exp (-(Var[N; P] / 2 : ℝ)) *
          (Complex.exp (Complex.I * (R x : ℝ)) *
            Complex.exp ((1 + Complex.I * (a : ℝ)) * (N x : ℝ)))
      simp only [← Complex.exp_add]
      congr 1
      simp only [R, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    _ = Complex.exp (-(Var[N; P] / 2 : ℝ)) *
        ((∫ x, Complex.exp (Complex.I * (R x : ℝ)) ∂P) *
          ∫ x, Complex.exp ((1 + Complex.I * (a : ℝ)) * (N x : ℝ)) ∂P) := by rw [hfactor]
    _ = Complex.exp (-(Var[N; P] / 2 : ℝ)) *
        (complexMGF R P Complex.I * complexMGF N P (1 + Complex.I * (a : ℝ))) := rfl
    _ = Complex.exp (-(Var[N; P] / 2 : ℝ)) *
        (Complex.exp (Complex.I * (∫ x, R x ∂P) + Var[R; P] * Complex.I ^ 2 / 2) *
          Complex.exp ((1 + Complex.I * (a : ℝ)) * (∫ x, N x ∂P) +
            Var[N; P] * (1 + Complex.I * (a : ℝ)) ^ 2 / 2)) := by
      rw [complexMGF_gaussianReal hlawR, complexMGF_gaussianReal hlawN]
      simp only [Real.coe_toNNReal _ (variance_nonneg R P),
        Real.coe_toNNReal _ (variance_nonneg N P)]
    _ = Complex.exp (-(Var[G; P] / 2 : ℝ) + Complex.I * (cov[G, N; P] : ℝ)) := by
      rw [hmeanR, hmeanN]
      simp only [Complex.ofReal_zero, mul_zero, zero_add]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have haC : (a : ℂ) * (Var[N; P] : ℂ) = (cov[G, N; P] : ℂ) := by exact_mod_cast ha
      have hvarRC : (Var[R; P] : ℂ) =
          (Var[G; P] : ℂ) - 2 * ((a : ℂ) * (cov[G, N; P] : ℂ)) +
            (a : ℂ) ^ 2 * (Var[N; P] : ℂ) := by exact_mod_cast hvarR
      rw [hvarRC]
      ring_nf
      rw [Complex.I_sq]
      rw [← haC]
      push_cast
      ring

/-- Adjoin a finite linear combination of a Gaussian process to one of its variables. -/
private lemma isGaussianProcess_with_combination {T Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : T → Ω → ℝ}
    (hX : IsGaussianProcess X P) (I : Finset T) (c : T → ℝ) (a : T) :
    IsGaussianProcess (fun b : Bool ↦ if b then X a else fun x ↦ ∑ i ∈ I, c i * X i x) P := by
  refine hX.of_isGaussianProcess fun b ↦ ?_
  cases b with
  | false =>
      refine ⟨I, ∑ i : I, c i.1 • ContinuousLinearMap.proj i, fun x ↦ ?_⟩
      simpa using (Finset.sum_attach I (fun i ↦ c i * X i x)).symm
  | true =>
      exact ⟨{a}, ContinuousLinearMap.proj ⟨a, by simp⟩, by simp⟩

/-- The Gaussian exponential identity for a finite linear functional of the Brownian coordinates
and the terminal stochastic integral. -/
private lemma integral_cameronMartin_exp {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {g : Fin d → ℝ≥0 → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral F P (fun t ω ↦ B t ω i) (fun t _ ↦ g i t) (J i))
    (t : ℝ≥0) (I : Finset ((Fin d × Set.Iic t) ⊕ Unit)) (c : ((Fin d × Set.Iic t) ⊕ Unit) → ℝ) :
    let X : ((Fin d × Set.Iic t) ⊕ Unit) → Ω → ℝ := fun a ↦ match a with
      | Sum.inl (i, s) => fun x ↦ B s.1 x i
      | Sum.inr _ => fun x ↦ ∑ i, J i t x
    let G : Ω → ℝ := fun x ↦ ∑ a ∈ I, c a * X a x
    let N : Ω → ℝ := X (Sum.inr ())
    ∫ x, Complex.exp (Complex.I * (G x : ℝ) + (N x : ℝ) - (Var[N; P] / 2 : ℝ)) ∂P =
      Complex.exp (-(Var[G; P] / 2 : ℝ) + Complex.I * (cov[G, N; P] : ℝ)) := by
  dsimp only
  let X : ((Fin d × Set.Iic t) ⊕ Unit) → Ω → ℝ := fun a ↦ match a with
    | Sum.inl (i, s) => fun x ↦ B s.1 x i
    | Sum.inr _ => fun x ↦ ∑ i, J i t x
  let G : Ω → ℝ := fun x ↦ ∑ a ∈ I, c a * X a x
  let N : Ω → ℝ := X (Sum.inr ())
  have hG := isGaussianProcess_cameronMartin_terminal hF hB hJ t
  have hX : IsGaussianProcess X P := hG.1
  have hmeanX : ∀ a, ∫ x, X a x ∂P = 0 := hG.2.1
  have hY := isGaussianProcess_with_combination hX I c (Sum.inr ())
  have hpair : HasGaussianLaw (fun x ↦ (G x, N x)) P := by
    have hp := hY.hasGaussianLaw_prodMk (s := false) (t := true)
    simpa [G, N, X] using hp
  have hmeanG : ∫ x, G x ∂P = 0 := by
    rw [show G = fun x ↦ ∑ a ∈ I, c a * X a x from rfl,
      integral_finsetSum I fun a _ ↦ (hX.hasGaussianLaw_eval a).integrable.const_mul (c a)]
    apply Finset.sum_eq_zero
    intro a ha
    rw [integral_const_mul, hmeanX a, mul_zero]
  have hmeanN : ∫ x, N x ∂P = 0 := hG.2.1 (Sum.inr ())
  exact integral_gaussian_pair_exp hpair hmeanG hmeanN

/-- Covariance of a finite coordinate combination with the terminal integral. -/
private lemma covariance_cameronMartin_combination {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous]
    (hF : F.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsFiltrationBrownianVec F P B) {g : Fin d → ℝ≥0 → ℝ}
    {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStochasticIntegral F P (fun t ω ↦ B t ω i) (fun t _ ↦ g i t) (J i))
    (t : ℝ≥0) (I : Finset ((Fin d × Set.Iic t) ⊕ Unit)) (c : ((Fin d × Set.Iic t) ⊕ Unit) → ℝ) :
    let X : ((Fin d × Set.Iic t) ⊕ Unit) → Ω → ℝ := fun a ↦ match a with
      | Sum.inl (i, s) => fun x ↦ B s.1 x i
      | Sum.inr _ => fun x ↦ ∑ i, J i t x
    let G : Ω → ℝ := fun x ↦ ∑ a ∈ I, c a * X a x
    let N : Ω → ℝ := X (Sum.inr ())
    let ρ : ((Fin d × Set.Iic t) ⊕ Unit) → ((Fin d × Set.Iic t) ⊕ Unit) → ℝ :=
      fun a b ↦ match a, b with
        | Sum.inl (i, s), Sum.inl (j, r) => if i = j then ((min s.1 r.1 : ℝ≥0) : ℝ) else 0
        | Sum.inl (i, s), Sum.inr _ => ∑ l, if l = i then ∫ v in Set.Ioc 0 s.1, g l v ∂lebesgueNNReal else 0
        | Sum.inr _, Sum.inl (j, r) => ∑ l, if l = j then ∫ v in Set.Ioc 0 r.1, g l v ∂lebesgueNNReal else 0
        | Sum.inr _, Sum.inr _ => ∑ k, ∑ l, if k = l then
            ∫ v in Set.Ioc 0 t, g k v * g k v ∂lebesgueNNReal else 0
    cov[G, N; P] = ∑ a ∈ I, c a * ρ a (Sum.inr ()) := by
  dsimp only
  let X : ((Fin d × Set.Iic t) ⊕ Unit) → Ω → ℝ := fun a ↦ match a with
    | Sum.inl (i, s) => fun x ↦ B s.1 x i
    | Sum.inr _ => fun x ↦ ∑ i, J i t x
  let G : Ω → ℝ := fun x ↦ ∑ a ∈ I, c a * X a x
  let N : Ω → ℝ := X (Sum.inr ())
  have hG := isGaussianProcess_cameronMartin_terminal hF hB hJ t
  have hX : IsGaussianProcess X P := hG.1
  have hmemN : MemLp N 2 P := (hX.hasGaussianLaw_eval (Sum.inr ())).memLp_two
  change cov[G, N; P] = _
  rw [show G = fun x ↦ ∑ a ∈ I, c a * X a x from rfl,
    covariance_fun_sum_left' (fun a _ ↦ (hX.hasGaussianLaw_eval a).memLp_two.const_mul (c a)) hmemN]
  apply Finset.sum_congr rfl
  intro a ha
  rw [covariance_const_mul_left]
  have hcov := hG.2.2 a (Sum.inr ())
  change cov[X a, N; P] = _ at hcov
  exact congrArg (fun r : ℝ ↦ c a * r) hcov

/-- Real-valued Brownian coordinates on a finite time horizon. -/
private def realPathCoordinates {d : ℕ} (t : ℝ≥0) (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    (Set.Iic t × Fin d) → ℝ := fun p ↦ x.1 p.1.1 p.2

/-- The real coordinate map is measurable. -/
private lemma measurable_realPathCoordinates {d : ℕ} (t : ℝ≥0) :
    Measurable (realPathCoordinates (d := d) t) := by
  refine measurable_pi_iff.2 fun p ↦ ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp
    ((measurable_pi_apply p.1.1).comp measurable_subtype_coe)

/-- The raw path filtration is generated by real square cylinders. -/
private lemma pathInduced_eq_generateFrom_realCylinders {d : ℕ} (t : ℝ≥0) :
    Filtration.pathInduced Continuous t =
      MeasurableSpace.generateFrom ((realPathCoordinates (d := d) t ⁻¹' ·) ''
        squareCylinders (fun _ : Set.Iic t × Fin d ↦ {A : Set ℝ | MeasurableSet A})) := by
  have hraw : Filtration.pathInduced Continuous t =
      MeasurableSpace.comap (realPathCoordinates (d := d) t) inferInstance := by
    let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have hle₁ : Filtration.pathInduced Continuous t ≤
        MeasurableSpace.comap (realPathCoordinates (d := d) t) inferInstance := by
      refine iSup₂_le fun s hs ↦ ?_
      have hc : Measurable (fun y : (Set.Iic t × Fin d → ℝ) ↦ fun i : Fin d ↦ y (⟨s, hs⟩, i)) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
      have h := (e.measurable.comp hc).comp (comap_measurable (realPathCoordinates (d := d) t))
      exact h.comap_le
    have hle₂ : MeasurableSpace.comap (realPathCoordinates (d := d) t) inferInstance ≤
        Filtration.pathInduced Continuous t := by
      let _ : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
        Filtration.pathInduced Continuous t
      have hm : Measurable (realPathCoordinates (d := d) t) := by
        refine Measurable.of_eval fun p ↦ ?_
        have hEval : Measurable[Filtration.pathInduced Continuous t]
            (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 p.1.1) :=
          measurable_iff_comap_le.2 (le_iSup₂_of_le
            (f := fun (j : ℝ≥0) (_ : j ≤ t) ↦ MeasurableSpace.comap
              (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 j) _)
            p.1.1 p.1.2 le_rfl)
        exact (EuclideanSpace.proj (𝕜 := ℝ) p.2).measurable.comp hEval
      exact hm.comap_le
    exact le_antisymm hle₁ hle₂
  rw [hraw, ← generateFrom_squareCylinders, MeasurableSpace.comap_generateFrom]

/-- Real square cylinders form a π-system after pulling back to paths. -/
private lemma isPiSystem_realPathCylinders {d : ℕ} (t : ℝ≥0) :
    IsPiSystem ((realPathCoordinates (d := d) t ⁻¹' ·) ''
      squareCylinders (fun _ : Set.Iic t × Fin d ↦ {A : Set ℝ | MeasurableSet A})) := by
  have hpi := isPiSystem_squareCylinders
    (fun _ : Set.Iic t × Fin d ↦
      (MeasurableSpace.isPiSystem_measurableSet : IsPiSystem {A : Set ℝ | MeasurableSet A}))
    (fun _ ↦ by simp)
  rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ hne
  rw [← Set.preimage_inter] at hne ⊢
  refine ⟨D ∩ E, hpi D hD E hE ?_, rfl⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨realPathCoordinates (d := d) t x, hx⟩

set_option linter.style.haveILetI false in
/-- The terminal integral has variance equal to the deterministic Cameron–Martin energy. -/
private lemma variance_cameronMartin_terminal {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) {h : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (_hf : IsCameronMartinDensity f h.1)
    {J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ : ∀ i, IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
      (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) (t : ℝ≥0) :
    Var[fun x ↦ ∑ i, J i t x; P₀.completion] = ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal := by
  let F := (Filtration.pathInduced Continuous).completed P₀
  letI cameronMartinProbabilityVariance : IsProbabilityMeasure P₀.completion :=
    ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
  have hXm : ∀ t : ℝ≥0, Measurable (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hInd := isCompleteInducedFiltration_completed (P := P₀) hXm
  have hBc : IsBrownianVec ContinuousPath.eval P₀.completion := isBrownianVec_completion hB
  have hF : F.IsCompleteFor P₀.completion ∧ F.IsRightContinuous ∧
      IsFiltrationBrownianVec F P₀.completion ContinuousPath.eval := by
    simpa [F, Filtration.pathInduced] using
      isRightContinuous_of_isCompleteInducedFiltration (P := P₀.completion) hBc hInd
  letI cameronMartinRightContinuousVariance : F.IsRightContinuous := hF.2.1
  have hG := isGaussianProcess_cameronMartin_terminal hF.1 hF.2.2 hJ t
  have hNgauss : HasGaussianLaw (fun x ↦ ∑ i, J i t x) P₀.completion :=
    hG.1.hasGaussianLaw_eval (Sum.inr ())
  have hvar := hG.2.2 (Sum.inr ()) (Sum.inr ())
  change cov[fun x ↦ ∑ i, J i t x, fun x ↦ ∑ i, J i t x; P₀.completion] = _ at hvar
  rw [covariance_self hNgauss.aemeasurable] at hvar
  have hf_sq_int (i : Fin d) : IntegrableOn (fun s ↦ f s i * f s i) (Set.Ioc 0 t) lebesgueNNReal := by
    have hmeas : Measurable (fun s ↦ f s i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp _hf.measurable
    refine ⟨hmeas.mul hmeas |>.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      (∫⁻ s in Set.Ioc 0 t, ‖f s i * f s i‖ₑ ∂lebesgueNNReal) =
          ∫⁻ s in Set.Ioc 0 t, ‖f s i‖ₑ ^ 2 ∂lebesgueNNReal := by
        congr with s
        simp [enorm_mul, pow_two]
      _ ≤ ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal :=
        lintegral_mono fun s ↦ pow_le_pow_left₀ zero_le (PiLp.enorm_apply_le (f s) i) 2
      _ < ∞ := _hf.lintegral_lt_top t
  rw [hvar]
  classical
  simp
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hf_sq_int i]
  congr with s
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [pow_two]

set_option linter.style.haveILetI false in
/-- A raw measurable version of the terminal exponential has unit integral. -/
private lemma exists_measurable_density {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ : ∀ i, IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
      (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) (t : ℝ≥0) :
    ∃ N' : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, Measurable N' ∧
      (fun x ↦ ∑ i, J i t x) =ᵐ[P₀] N' ∧
      Integrable (fun x ↦ Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) P₀ ∧
      P₀.withDensity (fun x ↦ ENNReal.ofReal
        (Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2))) Set.univ = 1 := by
  let F := (Filtration.pathInduced Continuous).completed P₀
  letI cameronMartinProbabilityDensity : IsProbabilityMeasure P₀.completion :=
    ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
  have hXm : ∀ t : ℝ≥0, Measurable (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hInd := isCompleteInducedFiltration_completed (P := P₀) hXm
  have hBc : IsBrownianVec ContinuousPath.eval P₀.completion := isBrownianVec_completion hB
  have hF : F.IsCompleteFor P₀.completion ∧ F.IsRightContinuous ∧
      IsFiltrationBrownianVec F P₀.completion ContinuousPath.eval := by
    simpa [F, Filtration.pathInduced] using
      isRightContinuous_of_isCompleteInducedFiltration (P := P₀.completion) hBc hInd
  letI cameronMartinRightContinuousDensity : F.IsRightContinuous := hF.2.1
  have hNmeasComp : @AEMeasurable (NullMeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d))) P₀)
      ℝ _ NullMeasurableSpace.instMeasurableSpace (fun x ↦ ∑ i, J i t x) P₀.completion := by
    exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (((hJ i).isContinuousLocalMartingale.stronglyAdapted t).mono (F.le t)).measurable.aemeasurable
  have hNnull : NullMeasurable (fun x ↦ ∑ i, J i t x) P₀ :=
    hNmeasComp.nullMeasurable.measurable_of_complete
  have hNraw : AEMeasurable (fun x ↦ ∑ i, J i t x) P₀ := hNnull.aemeasurable
  obtain ⟨N', hN'meas, hNN'⟩ := hNraw
  have hDensMeas : Measurable (fun x ↦ Real.exp
      (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) :=
    (hN'meas.sub measurable_const).exp
  have hG := isGaussianProcess_cameronMartin_terminal hF.1 hF.2.2 hJ t
  have hNgauss : HasGaussianLaw (fun x ↦ ∑ i, J i t x) P₀.completion :=
    hG.1.hasGaussianLaw_eval (Sum.inr ())
  have hmeanN : ∫ x, (∑ i, J i t x) ∂P₀.completion = 0 := hG.2.1 (Sum.inr ())
  have hlawN : HasLaw (fun x ↦ ∑ i, J i t x)
      (gaussianReal 0 (Var[fun x ↦ ∑ i, J i t x; P₀.completion]).toNNReal) P₀.completion := by
    refine ⟨hNgauss.aemeasurable, ?_⟩
    rw [← hmeanN]
    exact hNgauss.map_eq_gaussianReal
  have hIntN : Integrable (fun x ↦ Real.exp
      ((∑ i, J i t x) - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) P₀.completion := by
    have he := hlawN.integrable_comp (integrable_exp_mul_gaussianReal (μ := (0 : ℝ))
      (v := (Var[fun x ↦ ∑ i, J i t x; P₀.completion]).toNNReal) (1 : ℝ))
    refine (integrable_congr (.of_forall fun x ↦ ?_)).2
      (he.const_mul (Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)))
    change Real.exp ((∑ i, J i t x) - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) =
      Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
        Real.exp (1 * (∑ i, J i t x))
    rw [← Real.exp_add]
    congr 1
    ring
  have hIntN' : Integrable (fun x ↦ Real.exp
      (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) P₀.completion :=
    hIntN.congr (hNN'.mono fun x hx ↦ congrArg
      (fun y : ℝ ↦ Real.exp (y - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) hx)
  have hIntRaw : Integrable (fun x ↦ Real.exp
      (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) P₀ := by
    have ht := hIntN'.trim
      (le_eventuallyMeasurableSpace (m := (inferInstance : MeasurableSpace
        (ContinuousPath (EuclideanSpace ℝ (Fin d))))) (l := ae P₀)) hDensMeas.stronglyMeasurable
    convert ht using 1; exact (trim_completion_eq (P := P₀)).symm
  refine ⟨N', hN'meas, hNN', hIntRaw, ?_⟩
  have hmass : ∫ x, Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) ∂P₀ = 1 := by
    rw [← integral_completion_eq_of_measurable P₀ hDensMeas]
    have hm : ∫ x, Real.exp ((∑ i, J i t x) - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)
        ∂P₀.completion = 1 := by
      calc
        ∫ x, Real.exp ((∑ i, J i t x) - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)
            ∂P₀.completion = Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
              mgf (fun x ↦ ∑ i, J i t x) P₀.completion 1 := by
          change (∫ x, Real.exp ((∑ i, J i t x) -
              Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) ∂P₀.completion) =
            Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
              ∫ x, Real.exp (1 * (∑ i, J i t x)) ∂P₀.completion
          calc
            (∫ x, Real.exp ((∑ i, J i t x) -
                Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) ∂P₀.completion) =
                ∫ x, Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
                  Real.exp (1 * (∑ i, J i t x)) ∂P₀.completion := by
              refine integral_congr_ae (.of_forall fun x ↦ ?_)
              change Real.exp ((∑ i, J i t x) -
                Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) =
                  Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
                    Real.exp (1 * (∑ i, J i t x))
              rw [← Real.exp_add]
              congr 1
              ring
            _ = Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
                ∫ x, Real.exp (1 * (∑ i, J i t x)) ∂P₀.completion := by
              rw [integral_const_mul]
        _ = Real.exp (-Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
            Real.exp (Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) := by
          rw [mgf_gaussianReal hlawN 1]
          norm_num [Real.coe_toNNReal _ (variance_nonneg (fun x ↦ ∑ i, J i t x) P₀.completion)]
        _ = 1 := by
          rw [← Real.exp_add]
          ring_nf
          exact Real.exp_zero
    rw [← hm]
    exact integral_congr_ae (hNN'.mono fun x hx ↦ congrArg
      (fun y : ℝ ↦ Real.exp (y - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) hx.symm)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hIntRaw
      (.of_forall fun x ↦ Real.exp_nonneg (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)),
    hmass, ENNReal.ofReal_one]

set_option linter.style.haveILetI false in
/-- The Cameron–Martin density identifies the shifted law on every event of the raw finite-time
filtration. -/
private lemma map_translate_apply_eq_lintegral_cameronMartin {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) {h : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f h.1)
    {J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hJ : ∀ i, IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
      (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i))
    (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (hA : MeasurableSet[Filtration.pathInduced Continuous t] A) :
    P₀.map (ContinuousPath.translate h) A = ∫⁻ x in A, ENNReal.ofReal
      (realExponential (fun t x ↦ ∑ i, J i t x)
        (fun t _ ↦ ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal) t x) ∂P₀ := by
  let F := (Filtration.pathInduced Continuous).completed P₀
  letI cameronMartinProbabilityFinal : IsProbabilityMeasure P₀.completion :=
    ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
  have hXm : ∀ t : ℝ≥0, Measurable (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hInd := isCompleteInducedFiltration_completed (P := P₀) hXm
  have hBc : IsBrownianVec ContinuousPath.eval P₀.completion := isBrownianVec_completion hB
  have hF : F.IsCompleteFor P₀.completion ∧ F.IsRightContinuous ∧
      IsFiltrationBrownianVec F P₀.completion ContinuousPath.eval := by
    simpa [F, Filtration.pathInduced] using
      isRightContinuous_of_isCompleteInducedFiltration (P := P₀.completion) hBc hInd
  letI cameronMartinRightContinuousFinal : F.IsRightContinuous := hF.2.1
  obtain ⟨N', hN'meas, hNN', _hIntRaw, hνuniv⟩ := exists_measurable_density hB hJ t
  let Dens : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦
    Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)
  let ν : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    P₀.withDensity (fun x ↦ ENNReal.ofReal (Dens x))
  have hDensReal : Measurable Dens := (hN'meas.sub measurable_const).exp
  have hDensEnn : Measurable (fun x ↦ ENNReal.ofReal (Dens x)) := hDensReal.ennreal_ofReal
  have hνuniv' : ν Set.univ = 1 := hνuniv
  letI cameronMartinProbabilityWeighted : IsProbabilityMeasure ν := ⟨hνuniv'⟩
  have hT : Measurable (ContinuousPath.translate h) := (measurable_translate_and_isBrownianVec h).1
  have hmain : ∀ S, MeasurableSet[Filtration.pathInduced Continuous t] S →
      P₀.map (ContinuousPath.translate h) S = ν S := by
    intro S hS
    let C : Set (Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
      (realPathCoordinates (d := d) t ⁻¹' ·) ''
        squareCylinders (fun _ : Set.Iic t × Fin d ↦ {A : Set ℝ | MeasurableSet A})
    refine ext_on_measurableSpace_of_generate_finite
      (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) C ?_
      ((Filtration.pathInduced Continuous).le t) (pathInduced_eq_generateFrom_realCylinders t)
      (isPiSystem_realPathCylinders t) (by rw [hνuniv', measure_univ]) hS
    rintro S ⟨D, hD, rfl⟩
    rcases hD with ⟨K, tset, htset, rfl⟩
    let ΦK : ContinuousPath (EuclideanSpace ℝ (Fin d)) → (K → ℝ) :=
      fun x k ↦ realPathCoordinates t x k.1
    have hΦK : Measurable ΦK := by
      refine Measurable.of_eval fun k ↦ ?_
      exact (measurable_pi_apply k.1).comp (measurable_realPathCoordinates t)
    let V : Set (K → ℝ) := Set.univ.pi (fun k : K ↦ tset k.1)
    have hV : MeasurableSet V :=
      MeasurableSet.pi (Set.to_countable _) fun k _ ↦ htset k.1 (Set.mem_univ _)
    letI cameronMartinProbabilityCylinderShifted : IsProbabilityMeasure
        ((P₀.map (ContinuousPath.translate h)).map ΦK) :=
      (Measure.isProbabilityMeasure_map_iff hΦK.aemeasurable).2 inferInstance
    letI cameronMartinProbabilityCylinderWeighted : IsProbabilityMeasure (ν.map ΦK) :=
      (Measure.isProbabilityMeasure_map_iff hΦK.aemeasurable).2 inferInstance
    have hmaps : (P₀.map (ContinuousPath.translate h)).map ΦK = ν.map ΦK := by
      refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
      obtain ⟨c, hc⟩ := exists_coeff_restrict K L
      let X : ((Fin d × Set.Iic t) ⊕ Unit) → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
        fun a ↦ match a with
          | Sum.inl (i, s) => fun x ↦ ContinuousPath.eval s.1 x i
          | Sum.inr _ => fun x ↦ ∑ i, J i t x
      let e : (Set.Iic t × Fin d) ↪ ((Fin d × Set.Iic t) ⊕ Unit) :=
        ⟨fun p ↦ Sum.inl (p.2, p.1), fun p q hpq ↦ by
          cases p
          cases q
          simp_all only [Sum.inl.injEq, Prod.mk.injEq]⟩
      let Ic : Finset ((Fin d × Set.Iic t) ⊕ Unit) := K.image (fun p ↦ Sum.inl (p.2, p.1))
      have heinj : Set.InjOn (fun p : Set.Iic t × Fin d ↦ (Sum.inl (p.2, p.1) : (Fin d × Set.Iic t) ⊕ Unit)) K := by
        intro p hp q hq hpq
        cases p
        cases q
        simp_all only [Sum.inl.injEq, Prod.mk.injEq]
      let c' : ((Fin d × Set.Iic t) ⊕ Unit) → ℝ := fun a ↦ match a with
        | Sum.inl (i, s) => c (s, i)
        | Sum.inr _ => 0
      let ρ : ((Fin d × Set.Iic t) ⊕ Unit) → ((Fin d × Set.Iic t) ⊕ Unit) → ℝ :=
        fun a b ↦ match a, b with
          | Sum.inl (i, s), Sum.inl (j, r) => if i = j then ((min s.1 r.1 : ℝ≥0) : ℝ) else 0
          | Sum.inl (i, s), Sum.inr _ =>
              ∑ l, if l = i then ∫ v in Set.Ioc 0 s.1, f v l ∂lebesgueNNReal else 0
          | Sum.inr _, Sum.inl (j, r) =>
              ∑ l, if l = j then ∫ v in Set.Ioc 0 r.1, f v l ∂lebesgueNNReal else 0
          | Sum.inr _, Sum.inr _ => ∑ k, ∑ l, if k = l then
              ∫ v in Set.Ioc 0 t, f v k * f v k ∂lebesgueNNReal else 0
      let G : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ L (ΦK x)
      let Gsum : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun x ↦ ∑ a ∈ Ic, c' a * X a x
      let shift : ℝ := L (ΦK h)
      have hGrep : G = Gsum := by
        funext x
        change L (ΦK x) = _
        rw [hc (fun p : Set.Iic t × Fin d ↦ realPathCoordinates t x p)]
        change (∑ p ∈ K, c p * realPathCoordinates t x p) = ∑ a ∈ K.image (fun p ↦ Sum.inl (p.2, p.1)), c' a * X a x
        rw [Finset.sum_image (f := fun a ↦ c' a * X a x) (fun p hp q hq hpq ↦ heinj hp hq hpq)]
        apply Finset.sum_congr rfl
        intro p hp
        rfl
      have hG : IsGaussianProcess X P₀.completion :=
        (isGaussianProcess_cameronMartin_terminal hF.1 hF.2.2 hJ t).1
      have hmeanX : ∀ a, ∫ x, X a x ∂P₀.completion = 0 :=
        (isGaussianProcess_cameronMartin_terminal hF.1 hF.2.2 hJ t).2.1
      letI cameronMartinProbabilityGaussian : IsProbabilityMeasure P₀.completion :=
        cameronMartinProbabilityFinal
      have hGgauss : HasGaussianLaw G P₀.completion := by
        have hg := (hG.smul c').hasGaussianLaw_fun_sum (I := Ic)
        change HasGaussianLaw Gsum P₀.completion at hg
        rwa [← hGrep] at hg
      have hmeanG : ∫ x, G x ∂P₀.completion = 0 := by
        rw [hGrep]
        change ∫ x, (∑ a ∈ Ic, c' a * X a x) ∂P₀.completion = 0
        have hint := integral_finsetSum (μ := P₀.completion) Ic
          (fun a _ ↦ (hG.hasGaussianLaw_eval a).integrable.const_mul (c' a))
        rw [hint]
        apply Finset.sum_eq_zero
        intro a ha
        have hconst : ∫ x, c' a * X a x ∂P₀.completion = c' a * ∫ x, X a x ∂P₀.completion :=
          integral_const_mul _ _
        rw [hconst, hmeanX a, mul_zero]
      have hlawG : HasLaw G (gaussianReal 0 (Var[G; P₀.completion]).toNNReal) P₀.completion := by
        refine ⟨hGgauss.aemeasurable, ?_⟩
        rw [← hmeanG]
        exact hGgauss.map_eq_gaussianReal
      have hweighted := integral_cameronMartin_exp hF.1 hF.2.2 hJ t Ic c'
      change (∫ x, Complex.exp (Complex.I * (Gsum x : ℝ) + ((∑ i, J i t x) : ℝ) -
        (Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2 : ℝ)) ∂P₀.completion) = _ at hweighted
      simp only [← hGrep] at hweighted
      change (∫ x, Complex.exp (Complex.I * (G x : ℝ) + ((∑ i, J i t x) : ℝ) -
        (Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2 : ℝ)) ∂P₀.completion) =
        Complex.exp (-(Var[Gsum; P₀.completion] / 2 : ℝ) +
          Complex.I * (cov[Gsum, fun x ↦ ∑ i, J i t x; P₀.completion] : ℝ)) at hweighted
      rw [show Var[Gsum; P₀.completion] = Var[G; P₀.completion] from by rw [← hGrep],
        show cov[Gsum, fun x ↦ ∑ i, J i t x; P₀.completion] =
          cov[G, fun x ↦ ∑ i, J i t x; P₀.completion] from by rw [← hGrep]] at hweighted
      have hcov := covariance_cameronMartin_combination hF.1 hF.2.2 hJ t Ic c'
      change cov[Gsum, fun x ↦ ∑ i, J i t x; P₀.completion] =
        ∑ a ∈ Ic, c' a * ρ a (Sum.inr ()) at hcov
      simp only [← hGrep] at hcov
      have hshift : cov[G, fun x ↦ ∑ i, J i t x; P₀.completion] = shift := by
        rw [hcov]
        have hsum : (∑ a ∈ Ic, c' a * ρ a (Sum.inr ())) =
            ∑ p ∈ K, c p * ∫ v in Set.Ioc 0 p.1.1, f v p.2 ∂lebesgueNNReal := by
          change (∑ a ∈ K.image (fun p ↦ Sum.inl (p.2, p.1)), c' a * ρ a (Sum.inr ())) = _
          rw [Finset.sum_image (fun p hp q hq hpq ↦ heinj hp hq hpq)]
          apply Finset.sum_congr rfl
          intro p hp
          simp [c', ρ]
        rw [hsum]
        change (∑ p ∈ K, c p * ∫ v in Set.Ioc 0 p.1.1, f v p.2 ∂lebesgueNNReal) =
          L (fun i : K ↦ realPathCoordinates t h i.1)
        rw [hc]
        apply Finset.sum_congr rfl
        intro p hp
        have hfi : IntegrableOn f (Set.Ioc 0 p.1.1) lebesgueNNReal :=
          (continuous_and_ae_eq_of_isCameronMartinDensity hf).2.2.1 p.1.1
        have hpint := (EuclideanSpace.proj (𝕜 := ℝ) p.2).integral_comp_comm hfi
        change c p * (∫ v in Set.Ioc 0 p.1.1, f v p.2 ∂lebesgueNNReal) =
          c p * ContinuousPath.eval p.1.1 h p.2
        rw [show ContinuousPath.eval p.1.1 h = ∫ v in Set.Ioc 0 p.1.1, f v ∂lebesgueNNReal from
          hf.eq_integral p.1.1]
        exact congrArg (fun r : ℝ ↦ c p * r) hpint
      have hchar : ∫ x, Complex.exp ((L (ΦK (ContinuousPath.translate h x)) : ℝ) * Complex.I)
          ∂P₀.completion = ∫ x, Dens x * Complex.exp (Complex.I * (G x : ℝ)) ∂P₀.completion := by
        have htrans (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
            L (ΦK (ContinuousPath.translate h x)) = G x + shift := by
          change L ((fun k : K ↦ realPathCoordinates t x k.1) +
            (fun k : K ↦ realPathCoordinates t h k.1)) = G x + shift
          exact map_add L _ _
        calc
          (∫ x, Complex.exp ((L (ΦK (ContinuousPath.translate h x)) : ℝ) * Complex.I) ∂P₀.completion) =
              Complex.exp ((shift : ℝ) * Complex.I) * ∫ x, Complex.exp (Complex.I * (G x : ℝ)) ∂P₀.completion := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            change Complex.exp ((L (ΦK (ContinuousPath.translate h x)) : ℝ) * Complex.I) =
              Complex.exp ((shift : ℝ) * Complex.I) * Complex.exp (Complex.I * (G x : ℝ))
            rw [show L (ΦK (ContinuousPath.translate h x)) = G x + shift from htrans x,
              ← Complex.exp_add]
            congr 1
            push_cast
            ring
          _ = Complex.exp ((shift : ℝ) * Complex.I) *
              Complex.exp (Complex.I * (0 : ℝ) + Var[G; P₀.completion] * Complex.I ^ 2 / 2) := by
            have hunweighted := complexMGF_gaussianReal hlawG Complex.I
            rw [show (∫ x, Complex.exp (Complex.I * (G x : ℝ)) ∂P₀.completion) =
              complexMGF G P₀.completion Complex.I from rfl, hunweighted]
            simp only [Real.coe_toNNReal _ (variance_nonneg G P₀.completion)]
          _ = Complex.exp (-(Var[G; P₀.completion] / 2 : ℝ) +
              Complex.I * (cov[G, fun x ↦ ∑ i, J i t x; P₀.completion] : ℝ)) := by
            rw [hshift, ← Complex.exp_add]
            congr 1
            push_cast
            ring_nf
            rw [Complex.I_sq]
            ring
          _ = ∫ x, Complex.exp (Complex.I * (G x : ℝ) + ((∑ i, J i t x) : ℝ) -
              (Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2 : ℝ)) ∂P₀.completion := hweighted.symm
          _ = ∫ x, Dens x * Complex.exp (Complex.I * (G x : ℝ)) ∂P₀.completion := by
            refine integral_congr_ae (hNN'.mono fun x hx ↦ ?_)
            change Complex.exp (Complex.I * (G x : ℝ) + ((∑ i, J i t x) : ℝ) -
              (Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2 : ℝ)) =
                Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2) *
                  Complex.exp (Complex.I * (G x : ℝ))
            rw [Complex.ofReal_exp, ← Complex.exp_add]
            congr 1
            rw [show (∑ i, J i t x) = N' x from hx]
            push_cast
            ring
      rw [charFunDual_apply, charFunDual_apply, integral_map hΦK.aemeasurable (by fun_prop),
        integral_map hΦK.aemeasurable (by fun_prop), integral_map hT.aemeasurable (by fun_prop),
        integral_withDensity_eq_integral_toReal_smul hDensEnn
          (.of_forall fun x ↦ ENNReal.ofReal_lt_top)]
      rw [← integral_completion_eq_of_measurable P₀ (by fun_prop : Measurable fun x ↦
        Complex.exp ((L (ΦK (ContinuousPath.translate h x)) : ℝ) * Complex.I)),
        ← integral_completion_eq_of_measurable P₀ (by fun_prop : Measurable fun x ↦
          (ENNReal.ofReal (Dens x)).toReal • Complex.exp ((L (ΦK x) : ℝ) * Complex.I))]
      refine hchar.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
      change (↑(Dens x) * Complex.exp (Complex.I * (G x : ℝ))) =
        (ENNReal.ofReal (Dens x)).toReal • Complex.exp ((L (ΦK x) : ℝ) * Complex.I)
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul]
      simp only [G, Dens]
      ring_nf
    have hev := congrArg (fun ρ : Measure (K → ℝ) ↦ ρ V) hmaps
    rw [Measure.map_apply hΦK hV, Measure.map_apply hΦK hV] at hev
    change (P₀.map (ContinuousPath.translate h)) (ΦK ⁻¹' V) = ν (ΦK ⁻¹' V) at hev
    have hpre : ΦK ⁻¹' V = realPathCoordinates (d := d) t ⁻¹' (K : Set (Set.Iic t × Fin d)).pi tset := by
      ext x
      simp [ΦK, V, realPathCoordinates]
    rw [hpre] at hev
    exact hev
  rw [hmain A hA]
  change ν A = _
  change (P₀.withDensity (fun x ↦ ENNReal.ofReal (Dens x))) A = _
  rw [withDensity_apply _ ((Filtration.pathInduced Continuous).le t A ‹_›)]
  refine lintegral_congr_ae (ae_restrict_of_ae (hNN'.mono fun x hx ↦ ?_))
  have hq := variance_cameronMartin_terminal hB hf hJ t
  change ENNReal.ofReal (Real.exp (N' x - Var[fun x ↦ ∑ i, J i t x; P₀.completion] / 2)) =
    ENNReal.ofReal (Real.exp ((∑ i, J i t x) - (∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal) / 2))
  rw [← hq, show (∑ i, J i t x) = N' x from hx]

set_option linter.style.haveILetI false in
/-- A Cameron–Martin density is progressive and locally square-integrable against every Brownian
component. -/
private lemma isMartingaleIntegrand_cameronMartin {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    {h : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : IsCameronMartinDensity f h) (i : Fin d) :
    IsMartingaleIntegrand ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
      (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) := by
  let F := (Filtration.pathInduced Continuous).completed P₀
  let B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun t x ↦ ContinuousPath.eval t x i
  let P := P₀.completion
  letI cameronMartinProbabilityCompletion : IsProbabilityMeasure P :=
    ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
  have hXm : ∀ t : ℝ≥0, Measurable (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hInd := isCompleteInducedFiltration_completed (P := P₀) hXm
  have hBc : IsBrownianVec ContinuousPath.eval P := isBrownianVec_completion hB
  have hF : F.IsCompleteFor P ∧ F.IsRightContinuous ∧ IsFiltrationBrownianVec F P ContinuousPath.eval := by
    simpa [F, Filtration.pathInduced] using isRightContinuous_of_isCompleteInducedFiltration (P := P) hBc hInd
  letI cameronMartinRightContinuous : F.IsRightContinuous := hF.2.1
  have hBiReal : IsFiltrationBrownianReal F P B :=
    ⟨hBc.isBrownianReal i, hasIndepFutureIncrements_brownian_linear hF.2.2.hasIndepFutureIncrements
      (EuclideanSpace.proj (𝕜 := ℝ) i)⟩
  have hBi : IsContinuousLocalMartingale F P B :=
    (isCovariation_brownian hBiReal.isBrownianReal hBiReal.hasIndepFutureIncrements).1
  have hQ : IsCovariation F P B B (fun t _ ↦ (t : ℝ)) :=
    (isCovariation_brownian hBiReal.isBrownianReal hBiReal.hasIndepFutureIncrements).2
  have hcov : Indistinguishable P (covariation F P B B) (fun t _ ↦ (t : ℝ)) :=
    isCovariation_unique hF.1 hBi hBi (isCovariation_covariation hF.1 hBi hBi).1 hQ
  refine ⟨fun t ↦ ?_, ?_⟩
  · exact (((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
      (hf.measurable.comp (measurable_subtype_coe.comp measurable_fst)))).stronglyMeasurable
  filter_upwards [hcov] with x hx t
  change (∫⁻ s in Set.Ioc 0 t, ‖f s i‖ₑ ^ 2 ∂pathMeasure (fun s ↦ covariation F P B B s x)) < ∞
  rw [show (fun s ↦ covariation F P B B s x) = (fun s : ℝ≥0 ↦ (s : ℝ)) from
    funext fun s ↦ hx s, pathMeasure_coe_eq_lebesgueNNReal]
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hf.lintegral_lt_top t)
  exact pow_le_pow_left₀ zero_le (PiLp.enorm_apply_le (f s) i) 2

set_option linter.style.haveILetI false in
/-- The componentwise stochastic integrals of a Cameron–Martin density exist for the completed path
filtration. -/
private lemma exists_isStochasticIntegral_cameronMartin {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀) {h : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f h.1) :
    ∃ J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, ∀ i,
      IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
        (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i) := by
  let F := (Filtration.pathInduced Continuous).completed P₀
  let P := P₀.completion
  letI cameronMartinProbabilityCompletionExists : IsProbabilityMeasure P :=
    ⟨by change P₀ Set.univ = 1; exact measure_univ⟩
  have hXm : ∀ t : ℝ≥0, Measurable (fun (x : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ x.1 t) :=
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hInd := isCompleteInducedFiltration_completed (P := P₀) hXm
  have hBc : IsBrownianVec ContinuousPath.eval P := isBrownianVec_completion hB
  have hF : F.IsCompleteFor P ∧ F.IsRightContinuous ∧ IsFiltrationBrownianVec F P ContinuousPath.eval := by
    simpa [F, Filtration.pathInduced] using isRightContinuous_of_isCompleteInducedFiltration (P := P) hBc hInd
  letI cameronMartinRightContinuousExists : F.IsRightContinuous := hF.2.1
  have hBiReal (i : Fin d) : IsFiltrationBrownianReal F P (fun t x ↦ ContinuousPath.eval t x i) :=
    ⟨hBc.isBrownianReal i, hasIndepFutureIncrements_brownian_linear hF.2.2.hasIndepFutureIncrements
      (EuclideanSpace.proj (𝕜 := ℝ) i)⟩
  choose J hJ _ using fun i ↦ exists_isStochasticIntegral hF.1
    (isCovariation_brownian (hBiReal i).isBrownianReal (hBiReal i).hasIndepFutureIncrements).1
    (isMartingaleIntegrand_cameronMartin hB hf i)
  exact ⟨J, hJ⟩

/-- [kallenberg2021], Theorem 19.23 (iii): the density of a Cameron–Martin translate of Brownian
motion. -/
theorem map_translate_apply_eq_lintegral_realExponential {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]
    (hB : IsBrownianVec ContinuousPath.eval P₀)
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : IsCameronMartinDensity f h.1) :
    (∃ J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, ∀ i,
      IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
        (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) ∧
      ∀ J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ,
        (∀ i, IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
          (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) →
          ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))), MeasurableSet[Filtration.pathInduced Continuous t] A →
            P₀.map (ContinuousPath.translate h) A = ∫⁻ x in A, ENNReal.ofReal
              (realExponential (fun t x ↦ ∑ i, J i t x) (fun t _ ↦ ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal) t x) ∂P₀ :=
  ⟨exists_isStochasticIntegral_cameronMartin hB hf,
    fun _ hJ ↦ map_translate_apply_eq_lintegral_cameronMartin hB hf hJ⟩

end Kallenberg.Internal.BrownianCalculus
