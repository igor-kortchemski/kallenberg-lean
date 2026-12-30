/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.LevyProcesses.CutLaw
public import Kallenberg.Internal.LevyProcesses.PairTransfer
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `isLevyProcess_of_identDistrib_path`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.LevyItoConstruction
-- `import all` for the private `iIndepFun_add`, `iIndepFun_add_const`, `identDistrib_add_of_indep`
import all Kallenberg.Internal.LevyProcesses.LevyItoConstruction
public import Kallenberg.Internal.InfinitelyDivisible.Assembly
-- `import all` for the private `measure_norm_gt_lt_top`
import all Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Kallenberg.Internal.Feller.LevyProcessExamples
-- `import all` for the private `isLevyProcess_uniform_motion`
import all Kallenberg.Internal.Feller.LevyProcessExamples
import Kallenberg.Internal.InfinitelyDivisible.Exponents
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # Auxiliary results: Recognize an independent sum from its endpoint

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses.SumLaw

open Kallenberg.Internal.LevyProcesses Kallenberg.Internal.InfinitelyDivisible

/-- A Lévy process `X` with characteristics `T` has, at all times, the same law as the independent
sum of a Lévy process with characteristics `small T r`, a compound Poisson process with
characteristic measure `T.levy.restrict {x | r < ‖x‖}`, and the deterministic drift
`t ↦ t • T.truncDrift r`. -/
theorem identDistrib_sum {d : ℕ} {Ω Λ : Type} {Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSpace Γ] {P : Measure Ω} {Q : Measure Λ} {R : Measure Γ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {M : ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))} {J : ℝ≥0 → Λ → (EuclideanSpace ℝ (Fin d))}
    {X : ℝ≥0 → Γ → (EuclideanSpace ℝ (Fin d))} {T : LevyTriple d} {r : ℝ} (hr : 0 < r)
    (hr' : r ≤ 1) (m : ∀ t, Measurable (M t)) (j : ∀ t, Measurable (J t))
    (u : IsLevyProcess M P) (v : HasCharacteristics (P.map (M 1)) (CutLaw.small T r))
    (w : IsCompoundPoissonProcess J (T.levy.restrict {x | r < ‖x‖}) Q)
    (hx : IsLevyProcess X R) (mx : AEMeasurable (fun ω t ↦ X t ω) R)
    (ht : HasCharacteristics (R.map (X 1)) T) :
    IdentDistrib (fun p : Ω × Λ ↦ fun t ↦ M t p.1 + J t p.2 + (t : ℝ) • T.truncDrift r)
      (fun ω t ↦ X t ω) (P.prod Q) R := by
  let M' : ℝ≥0 → Ω × Λ → (EuclideanSpace ℝ (Fin d)) := fun t p ↦ M t p.1
  let J' : ℝ≥0 → Ω × Λ → (EuclideanSpace ℝ (Fin d)) := fun t p ↦ J t p.2
  let L' : ℝ≥0 → Ω × Λ → (EuclideanSpace ℝ (Fin d)) :=
    fun t p ↦ M' t p + J' t p + (t : ℝ) • T.truncDrift r
  have hM'm : ∀ t, Measurable (M' t) := fun t ↦ (m t).comp measurable_fst
  have hJ'm : ∀ t, Measurable (J' t) := fun t ↦ (j t).comp measurable_snd
  have hL'm : ∀ t, Measurable (L' t) := fun t ↦ ((hM'm t).add (hJ'm t)).add measurable_const
  have hMident : IdentDistrib (fun p : Ω × Λ ↦ fun t : ℝ≥0 ↦ M' t p)
      (fun ω : Ω ↦ fun t : ℝ≥0 ↦ M t ω) (P.prod Q) P := by
    refine ⟨(measurable_pi_iff.2 hM'm).aemeasurable, (measurable_pi_iff.2 m).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω ↦ fun t : ℝ≥0 ↦ M t ω) ∘ Prod.fst =
        (fun p : Ω × Λ ↦ fun t : ℝ≥0 ↦ M' t p) := rfl
    rw [← hcomp, ← Measure.map_map (measurable_pi_iff.2 m) measurable_fst,
      measurePreserving_fst.map_eq]
  have hJident : IdentDistrib (fun p : Ω × Λ ↦ fun t : ℝ≥0 ↦ J' t p)
      (fun ω : Λ ↦ fun t : ℝ≥0 ↦ J t ω) (P.prod Q) Q := by
    refine ⟨(measurable_pi_iff.2 hJ'm).aemeasurable, (measurable_pi_iff.2 j).aemeasurable, ?_⟩
    have hcomp : (fun ω : Λ ↦ fun t : ℝ≥0 ↦ J t ω) ∘ Prod.snd =
        (fun p : Ω × Λ ↦ fun t : ℝ≥0 ↦ J' t p) := rfl
    rw [← hcomp, ← Measure.map_map (measurable_pi_iff.2 j) measurable_snd,
      measurePreserving_snd.map_eq]
  have hMlevy : IsLevyProcess M' (P.prod Q) :=
    isLevyProcess_of_identDistrib_path hM'm u hMident
  have hJlevy : IsLevyProcess J' (P.prod Q) :=
    isLevyProcess_of_identDistrib_path hJ'm w.toIsLevyProcess hJident
  have hLzero : ∀ᵐ p ∂(P.prod Q), L' 0 p = 0 := by
    filter_upwards [hMlevy.zero, hJlevy.zero] with p hp1 hp2
    simp [L', hp1, hp2]
  have hLstat : HasStationaryIncrements L' (P.prod Q) := by
    intro s t h
    have hMs := hMlevy.hasStationaryIncrements s t h
    have hJs := hJlevy.hasStationaryIncrements s t h
    have hMs_ind : IndepFun (fun p : Ω × Λ ↦ M' (s + h) p - M' s p)
        (fun p : Ω × Λ ↦ J' (s + h) p - J' s p) (P.prod Q) :=
      indepFun_prod ((m (s + h)).sub (m s)) ((j (s + h)).sub (j s))
    have hMt_ind : IndepFun (fun p : Ω × Λ ↦ M' (t + h) p - M' t p)
        (fun p : Ω × Λ ↦ J' (t + h) p - J' t p) (P.prod Q) :=
      indepFun_prod ((m (t + h)).sub (m t)) ((j (t + h)).sub (j t))
    have hAdd := identDistrib_add_of_indep hMs hJs hMs_ind hMt_ind
    have haddconst_h : Measurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x + (h : ℝ) • T.truncDrift r) :=
      measurable_add_const ((h : ℝ) • T.truncDrift r)
    have hshift := hAdd.comp haddconst_h
    have hLinc (q : ℝ≥0) (p : Ω × Λ) :
        L' (q + h) p - L' q p =
          (M' (q + h) p - M' q p) + (J' (q + h) p - J' q p) +
            (h : ℝ) • T.truncDrift r := by
      simp only [L']
      rw [NNReal.coe_add, add_smul]
      abel
    have hcomp_s : ((fun x : EuclideanSpace ℝ (Fin d) ↦ x + (h : ℝ) • T.truncDrift r) ∘
        (fun p : Ω × Λ ↦ (M' (s + h) p - M' s p) + (J' (s + h) p - J' s p))) =ᵐ[P.prod Q]
        (fun p : Ω × Λ ↦ L' (s + h) p - L' s p) := by
      filter_upwards with p
      exact (hLinc s p).symm
    have hcomp_t : ((fun x : EuclideanSpace ℝ (Fin d) ↦ x + (h : ℝ) • T.truncDrift r) ∘
        (fun p : Ω × Λ ↦ (M' (t + h) p - M' t p) + (J' (t + h) p - J' t p))) =ᵐ[P.prod Q]
        (fun p : Ω × Λ ↦ L' (t + h) p - L' t p) := by
      filter_upwards with p
      exact (hLinc t p).symm
    refine ⟨hshift.aemeasurable_fst.congr hcomp_s, hshift.aemeasurable_snd.congr hcomp_t, ?_⟩
    rw [← Measure.map_congr hcomp_s, ← Measure.map_congr hcomp_t]
    exact hshift.map_eq
  have hLind : HasIndepIncrements L' (P.prod Q) := by
    intro n t ht
    let U : Fin n → Ω × Λ → (EuclideanSpace ℝ (Fin d)) :=
      fun i p ↦ M' (t i.succ) p - M' (t i.castSucc) p
    let V : Fin n → Ω × Λ → (EuclideanSpace ℝ (Fin d)) :=
      fun i p ↦ J' (t i.succ) p - J' (t i.castSucc) p
    let c : Fin n → (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ ((t i.succ : ℝ) - (t i.castSucc : ℝ)) • T.truncDrift r
    have hU : iIndepFun U (P.prod Q) := hMlevy.hasIndepIncrements n t ht
    have hV : iIndepFun V (P.prod Q) := hJlevy.hasIndepIncrements n t ht
    let Xv : Ω → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun ω i ↦ M (t i.succ) ω - M (t i.castSucc) ω
    let Yv : Λ → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun ω i ↦ J (t i.succ) ω - J (t i.castSucc) ω
    have hXvm : Measurable Xv :=
      measurable_pi_iff.2 fun i ↦ (m (t i.succ)).sub (m (t i.castSucc))
    have hYvm : Measurable Yv :=
      measurable_pi_iff.2 fun i ↦ (j (t i.succ)).sub (j (t i.castSucc))
    have hUV : IndepFun (fun p : Ω × Λ ↦ fun i ↦ U i p)
        (fun p : Ω × Λ ↦ fun i ↦ V i p) (P.prod Q) :=
      indepFun_prod (μ := P) (ν := Q) (X := Xv) (Y := Yv) hXvm hYvm
    have hUm : ∀ i, AEMeasurable (U i) (P.prod Q) := fun i ↦
      ((hM'm (t i.succ)).sub (hM'm (t i.castSucc))).aemeasurable
    have hVm : ∀ i, AEMeasurable (V i) (P.prod Q) := fun i ↦
      ((hJ'm (t i.succ)).sub (hJ'm (t i.castSucc))).aemeasurable
    have hsum := iIndepFun_add hU hV hUV hUm hVm
    have hconst := (iIndepFun_add_const (P := P.prod Q) (U := fun i p ↦ U i p + V i p) c).2 hsum
    refine hconst.congr fun i ↦ ?_
    filter_upwards with p
    simp only [L', U, V, c]
    rw [sub_smul]
    abel
  have hDlevy : IsLevyProcess (fun (t : ℝ≥0) (_ : Ω × Λ) ↦ (t : ℝ) • T.truncDrift r) (P.prod Q) :=
    Kallenberg.Internal.Feller.isLevyProcess_uniform_motion (Ω := Ω × Λ) (d := d) (P := P.prod Q)
      (T.truncDrift r)
  have hLtend : ∀ t, TendstoInMeasure (P.prod Q) L' (𝓝 t) (L' t) := by
    intro t
    have h1 : TendstoInMeasure (P.prod Q) (fun s p ↦ M' s p + J' s p) (𝓝 t)
        (fun p ↦ M' t p + J' t p) :=
      tendstoInMeasure_add (hMlevy.tendstoInMeasure t) (hJlevy.tendstoInMeasure t)
    have h2 : TendstoInMeasure (P.prod Q)
        (fun s p ↦ M' s p + J' s p + (s : ℝ) • T.truncDrift r) (𝓝 t)
        (fun p ↦ M' t p + J' t p + (t : ℝ) • T.truncDrift r) :=
      tendstoInMeasure_add h1 (hDlevy.tendstoInMeasure t)
    exact h2
  have hLlevy : IsLevyProcess L' (P.prod Q) :=
    ⟨hLzero, hLstat, hLind, hLtend⟩
  have hL'aem : AEMeasurable (fun p : Ω × Λ ↦ fun t : ℝ≥0 ↦ L' t p) (P.prod Q) :=
    (measurable_pi_iff.2 hL'm).aemeasurable
  have hLaw1 : (P.prod Q).map (L' 1) = R.map (X 1) := by
    apply Measure.ext_of_charFun
    funext u
    have hM1m : Measurable (fun p : Ω × Λ ↦ M' 1 p) := hM'm 1
    have hJ1m : Measurable (fun p : Ω × Λ ↦ J' 1 p) := hJ'm 1
    have hM1J1m : Measurable (fun p : Ω × Λ ↦ M' 1 p + J' 1 p) := (hM'm 1).add (hJ'm 1)
    have hL1 : L' 1 =
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x + T.truncDrift r) ∘
          (fun p : Ω × Λ ↦ M' 1 p + J' 1 p) := by
      funext p
      simp [L', one_smul]
    have hcharL1 : charFun ((P.prod Q).map (L' 1)) u =
        charFun ((P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p + J' 1 p)) u *
          cexp (⟪T.truncDrift r, u⟫ * I) := by
      have haddconst : Measurable
          (fun x : EuclideanSpace ℝ (Fin d) ↦ x + T.truncDrift r) :=
        measurable_add_const (T.truncDrift r)
      rw [hL1, ← Measure.map_map haddconst hM1J1m]
      exact charFun_map_add_const (μ := (P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p + J' 1 p))
        (r := T.truncDrift r) (t := u)
    have hIndJ : IndepFun (fun p : Ω × Λ ↦ M' 1 p) (fun p : Ω × Λ ↦ J' 1 p) (P.prod Q) :=
      indepFun_prod (m 1) (j 1)
    have hcharSum : charFun ((P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p + J' 1 p)) u =
        charFun ((P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p)) u *
          charFun ((P.prod Q).map (fun p : Ω × Λ ↦ J' 1 p)) u :=
      congrFun (hIndJ.charFun_map_fun_add_eq_mul hM1m.aemeasurable hJ1m.aemeasurable) u
    have hM1law : (P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p) = P.map (M 1) := by
      have h : (fun p : Ω × Λ ↦ M' 1 p) = (M 1) ∘ Prod.fst := rfl
      rw [h, ← Measure.map_map (m 1) measurable_fst, measurePreserving_fst.map_eq]
    have hJ1law : (P.prod Q).map (fun p : Ω × Λ ↦ J' 1 p) = Q.map (J 1) := by
      have h : (fun p : Ω × Λ ↦ J' 1 p) = (J 1) ∘ Prod.snd := rfl
      rw [h, ← Measure.map_map (j 1) measurable_snd, measurePreserving_snd.map_eq]
    have hcharM : charFun ((P.prod Q).map (fun p : Ω × Λ ↦ M' 1 p)) u =
        cexp (levyExponent (CutLaw.small T r) u) := by
      rw [hM1law]
      exact charFun_eq_cexp_levyExponent v u
    have hfin : (T.levy.restrict {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖}) Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ]
      exact measure_norm_gt_lt_top hr T.isLevyMeasure.lintegral_lt_top
    have : IsFiniteMeasure (T.levy.restrict {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖}) := ⟨hfin⟩
    have hcharJ : charFun ((P.prod Q).map (fun p : Ω × Λ ↦ J' 1 p)) u =
        cexp (∫ x in {x : EuclideanSpace ℝ (Fin d) | r < ‖x‖},
          (cexp (⟪u, x⟫ * I) - 1) ∂T.levy) := by
      rw [hJ1law, w.hasLaw_one.map_eq, charFun_compoundPoisson]
    rw [charFun_eq_cexp_levyExponent ht u, hcharL1, hcharSum, hcharM, hcharJ,
      ← Complex.exp_add, ← Complex.exp_add, ← CutLaw.split T hr hr' u]
  exact PairTransfer.law hLlevy hx hL'aem mx hLaw1

end Kallenberg.Internal.LevyProcesses.SumLaw
