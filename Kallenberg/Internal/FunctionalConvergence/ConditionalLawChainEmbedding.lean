/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.TwoPointEmbeddingStep

/-! # Auxiliary results: Canonical embedding of a chain of conditional laws with mean zero

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MartingaleEmbedding`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

namespace EmbeddingCanon

open PathEmbedding

attribute [local irreducible] hit

private abbrev History : Type := ℕ → ℝ × ℝ≥0
private abbrev Rest : Type := GoodPath × (ℕ → unitInterval)
private abbrev State : Type := History × Rest
private abbrev Selection : Type := ∀ n : ℕ, (Finset.Iic n → ℝ) → unitInterval → CenteredPair

private noncomputable def selectionAt (f : Selection) (n : ℕ) (h : History) :
    unitInterval → CenteredPair := f n fun k ↦ (h k).1

private noncomputable def stateHit (f : Selection) (n : ℕ) (z : State) : ℝ≥0 :=
  hit (selectionAt f n z.1 (z.2.2 0)) z.2.1

private noncomputable def stateFirst (f : Selection) (n : ℕ) (z : State) : ℝ≥0 × ℝ :=
  (stateHit f n z, z.2.1.1 (stateHit f n z))

private noncomputable def stateRest (f : Selection) (n : ℕ) (z : State) : Rest :=
  (shiftGood (stateHit f n z) z.2.1, fun k ↦ z.2.2 (k + 1))

private noncomputable def historyStep (n : ℕ) (h : History) (p : ℝ≥0 × ℝ) : History :=
  Function.update h (n + 1) ((h n).1 + p.2, (h n).2 + p.1)

private noncomputable def stateStep (f : Selection) (n : ℕ) (z : State) : State :=
  (historyStep n z.1 (stateFirst f n z), stateRest f n z)

private noncomputable def initialState (x : Rest) : State := (0, x)

private noncomputable def state (f : Selection) : ℕ → Rest → State
  | 0, x => initialState x
  | n + 1, x => stateStep f n (state f n x)

private noncomputable def embedTime (f : Selection) (n : ℕ) (x : Rest) : ℝ≥0 :=
  ((state f n x).1 n).2

private lemma state_succ (f : Selection) (n : ℕ) (x : Rest) :
    state f (n + 1) x = stateStep f n (state f n x) := rfl

private lemma embedTime_zero (f : Selection) (x : Rest) : embedTime f 0 x = 0 := rfl

private lemma embedTime_succ (f : Selection) (n : ℕ) (x : Rest) :
    embedTime f (n + 1) x = embedTime f n x + stateHit f n (state f n x) := by
  simp [embedTime, state_succ, stateStep, historyStep, stateFirst]

private lemma state_history_succ_self (f : Selection) (n : ℕ) (x : Rest) :
    (state f (n + 1) x).1 (n + 1) =
      (((state f n x).1 n).1 + (stateFirst f n (state f n x)).2,
       ((state f n x).1 n).2 + (stateFirst f n (state f n x)).1) := by
  simp [state_succ, stateStep, historyStep]

private lemma measurable_selectionAt (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable fun z : State ↦ selectionAt f n z.1 (z.2.2 0) := by
  change Measurable (Function.uncurry (f n) ∘ fun z : State ↦
    ((fun k : Finset.Iic n ↦ (z.1 k).1), z.2.2 0))
  apply (hf n).comp
  refine (measurable_pi_iff.2 fun k ↦ ?_).prodMk ((measurable_pi_apply 0).comp measurable_snd |>.comp measurable_snd)
  exact measurable_fst.comp ((measurable_pi_apply (k : ℕ)).comp measurable_fst)

private lemma measurable_stateHit (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (stateHit f n) := by
  unfold stateHit
  exact measurable_hit.comp ((measurable_selectionAt f hf n).prodMk
    (measurable_fst.comp measurable_snd))

private lemma measurable_stateFirst (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (stateFirst f n) := by
  exact (measurable_stateHit f hf n).prodMk
    (measurable_eval_path (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
      (measurable_stateHit f hf n))

private lemma measurable_stateRest (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (stateRest f n) := by
  refine (measurable_shiftGood.comp ((measurable_stateHit f hf n).prodMk
    (measurable_fst.comp measurable_snd))).prodMk ?_
  exact measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp (measurable_snd.comp measurable_snd)

private lemma measurable_historyStep (n : ℕ) :
    Measurable fun q : History × (ℝ≥0 × ℝ) ↦ historyStep n q.1 q.2 := by
  apply measurable_pi_iff.2
  intro k
  by_cases h : k = n + 1
  · subst k
    simp only [historyStep, Function.update_self]
    have hn : Measurable fun q : History × (ℝ≥0 × ℝ) ↦ q.1 n :=
      (measurable_pi_apply n).comp measurable_fst
    exact ((measurable_fst.comp hn).add (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_snd.comp hn).add (measurable_fst.comp measurable_snd))
  · simp only [historyStep, Function.update_of_ne h]
    exact (measurable_pi_apply k).comp measurable_fst

private lemma measurable_stateStep (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (stateStep f n) := by
  exact (measurable_historyStep n).comp (measurable_fst.prodMk (measurable_stateFirst f hf n)) |>.prodMk
    (measurable_stateRest f hf n)

private lemma measurable_state (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (state f n) := by
  induction n with
  | zero => exact measurable_const.prodMk measurable_id
  | succ n ih => exact (measurable_stateStep f hf n).comp ih

private lemma measurable_embedTime (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n)))
    (n : ℕ) : Measurable (embedTime f n) := by
  exact (measurable_snd.comp (measurable_pi_apply n)).comp (measurable_fst.comp (measurable_state f hf n))

private lemma state_path (f : Selection) (n : ℕ) (x : Rest) (s : ℝ≥0) :
    (state f n x).2.1.1 s = x.1.1 (embedTime f n x + s) - x.1.1 (embedTime f n x) := by
  induction n generalizing s with
  | zero => simp [state, initialState, embedTime, x.1.2.zero]
  | succ n ih =>
    change (state f n x).2.1.1 (stateHit f n (state f n x) + s) -
      (state f n x).2.1.1 (stateHit f n (state f n x)) = _
    rw [ih, ih, embedTime_succ, add_assoc]
    ring

private lemma state_uniform (f : Selection) (n : ℕ) (x : Rest) (k : ℕ) :
    (state f n x).2.2 k = x.2 (k + n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change (state f n x).2.2 (k + 1) = _
    rw [ih, add_assoc, add_comm 1 n]

private lemma state_history (f : Selection) (n : ℕ) (x : Rest) (k : ℕ) (hk : k ≤ n) :
    (state f n x).1 k = (x.1.1 (embedTime f k x), embedTime f k x) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    apply Prod.ext <;> simp [state, initialState, embedTime, x.1.2.zero]
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst k
      rw [state_history_succ_self, stateFirst]
      rw [embedTime_succ]
      have hh := ih n le_rfl
      rw [hh]
      rw [state_path f n x (stateHit f n (state f n x))]
      apply Prod.ext
      · dsimp; ring
      · dsimp
    · have hk' : k ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hk hkn)
      change (Function.update (state f n x).1 (n + 1) _) k = _
      rw [Function.update_of_ne hkn]
      exact ih k hk'

private noncomputable def simpleStep (g : unitInterval → CenteredPair)
    (x : GoodPath × unitInterval) : ℝ≥0 × ℝ :=
  (hit (g x.2) x.1, x.1.1 (hit (g x.2) x.1))

private noncomputable def stepKernel (ν : Measure GoodPath)
    (f : Selection) (n : ℕ) :
    Kernel (Finset.Iic n → ℝ) (ℝ≥0 × ℝ) :=
  ((Kernel.id : Kernel (Finset.Iic n → ℝ) (Finset.Iic n → ℝ)) ×ₖ
    Kernel.const (Finset.Iic n → ℝ) (ν.prod (volume : Measure unitInterval))).map
    (fun q : (Finset.Iic n → ℝ) × (GoodPath × unitInterval) ↦ simpleStep (f n q.1) q.2)

private lemma measurable_stepFunction (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) :
    Measurable (fun q : (Finset.Iic n → ℝ) × (GoodPath × unitInterval) ↦ simpleStep (f n q.1) q.2) := by
  have hg : Measurable fun q : (Finset.Iic n → ℝ) × (GoodPath × unitInterval) ↦ f n q.1 q.2.2 :=
    (hf n).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hp : Measurable fun q : (Finset.Iic n → ℝ) × (GoodPath × unitInterval) ↦ q.2.1 :=
    measurable_fst.comp measurable_snd
  have hh : Measurable fun q : (Finset.Iic n → ℝ) × (GoodPath × unitInterval) ↦
      hit (f n q.1 q.2.2) q.2.1 := measurable_hit.comp (hg.prodMk hp)
  exact hh.prodMk (measurable_eval_path (measurable_subtype_coe.comp hp) hh)

private lemma stepKernel_apply (ν : Measure GoodPath) [IsProbabilityMeasure ν] (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) (h : Finset.Iic n → ℝ) :
    stepKernel ν f n h = stepLaw ν (f n h) := by
  rw [stepKernel, Kernel.map_apply _ (measurable_stepFunction f hf n), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map
      (measurable_stepFunction f hf n) measurable_prodMk_left]
  rfl

private noncomputable def restMeasure (ν : Measure GoodPath) : Measure Rest :=
  ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))

private lemma isProbabilityMeasure_restMeasure (ν : Measure GoodPath) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (restMeasure ν) := by
  unfold restMeasure
  infer_instance

private lemma map_stateFirst (ν : Measure GoodPath)
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) (h : History) :
    (restMeasure ν).map (fun r ↦ stateFirst f n (h, r)) = stepLaw ν (selectionAt f n h) := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  have hstep := map_step_eq (ν := ν) (g := selectionAt f n h) hν (hf n).of_uncurry_left
  change (restMeasure ν).map (fun r ↦ (stateFirst f n (h, r), stateRest f n (h, r))) =
    (stepLaw ν (selectionAt f n h)).prod (restMeasure ν) at hstep
  have hmap := congrArg (fun m : Measure ((ℝ≥0 × ℝ) × Rest) ↦ m.map Prod.fst) hstep
  have hfirst : Measurable fun r : Rest ↦ stateFirst f n (h, r) :=
    (measurable_stateFirst f hf n).comp (measurable_const.prodMk measurable_id)
  have hpair : Measurable fun r : Rest ↦ (stateFirst f n (h, r), stateRest f n (h, r)) :=
    hfirst.prodMk ((measurable_stateRest f hf n).comp (measurable_const.prodMk measurable_id))
  rw [Measure.map_map measurable_fst hpair] at hmap
  simp only [restMeasure, Measure.map_fst_prod, measure_univ, one_smul] at hmap
  change (restMeasure ν).map (fun r ↦ stateFirst f n (h, r)) = stepLaw ν (selectionAt f n h) at hmap
  exact hmap

private lemma map_state (ν : Measure GoodPath) [IsProbabilityMeasure ν]
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) :
    (restMeasure ν).map (fun x ↦ ((state f n x).1, (state f n x).2)) =
      ((restMeasure ν).map (fun x ↦ (state f n x).1)).prod (restMeasure ν) := by
  have := isProbabilityMeasure_restMeasure ν
  induction n with
  | zero =>
    change (restMeasure ν).map (fun x ↦ (0, x)) =
      ((restMeasure ν).map (fun _ : Rest ↦ (0 : History))).prod (restMeasure ν)
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
  | succ n ih =>
    have hnext : Measurable fun z : State ↦
        (historyStep n z.1 (stateFirst f n z), stateRest f n z) :=
      ((measurable_historyStep n).comp (measurable_fst.prodMk (measurable_stateFirst f hf n))).prodMk
        (measurable_stateRest f hf n)
    have hhist : Measurable fun z : State ↦ historyStep n z.1 (stateFirst f n z) :=
      (measurable_historyStep n).comp (measurable_fst.prodMk (measurable_stateFirst f hf n))
    simp only [state_succ]
    change (restMeasure ν).map ((fun z : State ↦
        (historyStep n z.1 (stateFirst f n z), stateRest f n z)) ∘ state f n) =
      ((restMeasure ν).map ((fun z : State ↦ historyStep n z.1 (stateFirst f n z)) ∘ state f n)).prod
        (restMeasure ν)
    rw [← Measure.map_map hnext (measurable_state f hf n),
      ← Measure.map_map hhist (measurable_state f hf n), ih]
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hnext, lintegral_prod (fun z : State ↦
        F (historyStep n z.1 (stateFirst f n z), stateRest f n z)) (hF.comp hnext).aemeasurable,
      lintegral_prod _ hF.aemeasurable, lintegral_map hF.lintegral_prod_right' hhist,
      lintegral_prod (fun z : State ↦ ∫⁻ y, F (historyStep n z.1 (stateFirst f n z), y) ∂restMeasure ν)
        (hF.lintegral_prod_right'.comp hhist).aemeasurable]
    apply lintegral_congr
    intro h
    let Fh : (ℝ≥0 × ℝ) × Rest → ℝ≥0∞ := fun q ↦ F (historyStep n h q.1, q.2)
    have hFh : Measurable Fh := hF.comp <|
      ((measurable_historyStep n).comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
    have hfirst : Measurable fun r : Rest ↦ stateFirst f n (h, r) :=
      (measurable_stateFirst f hf n).comp (measurable_const.prodMk measurable_id)
    have hrest : Measurable fun r : Rest ↦ stateRest f n (h, r) :=
      (measurable_stateRest f hf n).comp (measurable_const.prodMk measurable_id)
    have hstep := map_step_eq (ν := ν) (g := selectionAt f n h) hν (hf n).of_uncurry_left
    change (restMeasure ν).map (fun r ↦ (stateFirst f n (h, r), stateRest f n (h, r))) =
      (stepLaw ν (selectionAt f n h)).prod (restMeasure ν) at hstep
    calc
      (∫⁻ r, F (historyStep n (h, r).1 (stateFirst f n (h, r)), stateRest f n (h, r)) ∂restMeasure ν) =
          ∫⁻ q, Fh q ∂(restMeasure ν).map
            (fun r ↦ (stateFirst f n (h, r), stateRest f n (h, r))) :=
        (lintegral_map hFh (hfirst.prodMk hrest)).symm
      _ = ∫⁻ q, Fh q ∂(stepLaw ν (selectionAt f n h)).prod (restMeasure ν) := by rw [hstep]
      _ = ∫⁻ p, ∫⁻ r, Fh (p, r) ∂restMeasure ν ∂stepLaw ν (selectionAt f n h) :=
        lintegral_prod _ hFh.aemeasurable
      _ = ∫⁻ r, ∫⁻ r', Fh (stateFirst f n (h, r), r') ∂restMeasure ν ∂restMeasure ν := by
        rw [← map_stateFirst ν hν f hf n h, lintegral_map hFh.lintegral_prod_right' hfirst]

private noncomputable def historyPast (n : ℕ) (h : History) : Finset.Iic n → ℝ × ℝ≥0 :=
  fun k ↦ h k

private lemma measurable_historyPast (n : ℕ) : Measurable (historyPast n) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k : ℕ)

private lemma isMarkovKernel_stepKernel (ν : Measure GoodPath) [IsProbabilityMeasure ν]
    (f : Selection) (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) :
    IsMarkovKernel (stepKernel ν f n) := by
  unfold stepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_stepFunction f hf n)

private lemma map_past_next (ν : Measure GoodPath) [IsProbabilityMeasure ν]
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) :
    (restMeasure ν).map (fun x ↦
        (historyPast n (state f n x).1, stateFirst f n (state f n x))) =
      ((restMeasure ν).map (fun x ↦ historyPast n (state f n x).1)) ⊗ₘ
        (stepKernel ν f n).comap (fun h k ↦ (h k).1) (by fun_prop) := by
  have := isProbabilityMeasure_restMeasure ν
  have : IsMarkovKernel (stepKernel ν f n) := isMarkovKernel_stepKernel ν f hf n
  have hpast : Measurable (historyPast n) := measurable_historyPast n
  have hfirst : Measurable (stateFirst f n) := measurable_stateFirst f hf n
  have hpair : Measurable fun z : State ↦ (historyPast n z.1, stateFirst f n z) :=
    (hpast.comp measurable_fst).prodMk hfirst
  have hstate : Measurable (state f n) := measurable_state f hf n
  have hpastlaw : (restMeasure ν).map (fun x ↦ historyPast n (state f n x).1) =
      ((restMeasure ν).map (fun x ↦ (state f n x).1)).map (historyPast n) := by
    rw [Measure.map_map hpast (hstate.fst)]
    rfl
  change (restMeasure ν).map ((fun z : State ↦ (historyPast n z.1, stateFirst f n z)) ∘ state f n) = _
  rw [← Measure.map_map hpair hstate, map_state ν hν f hf, hpastlaw]
  apply Measure.ext_of_lintegral
  intro F hF
  have hG : Measurable fun a : Finset.Iic n → ℝ × ℝ≥0 ↦ ∫⁻ p, F (a, p)
      ∂(stepKernel ν f n).comap (fun h k ↦ (h k).1) (by fun_prop) a :=
    hF.lintegral_kernel_prod_right'
  rw [lintegral_map hF hpair, Measure.lintegral_compProd hF, lintegral_map hG hpast,
    lintegral_prod (fun z : State ↦ F (historyPast n z.1, stateFirst f n z))
      (hF.comp hpair).aemeasurable]
  apply lintegral_congr
  intro h
  have hK : ((stepKernel ν f n).comap (fun h k ↦ (h k).1) (by fun_prop)) (historyPast n h) =
      stepLaw ν (selectionAt f n h) := by
    rw [Kernel.comap_apply, stepKernel_apply ν f hf]
    rfl
  rw [hK, ← map_stateFirst ν hν f hf n h]
  exact (lintegral_map (f := fun p ↦ F (historyPast n h, p))
    (g := fun r : Rest ↦ stateFirst f n (h, r)) (hF.comp (measurable_const.prodMk measurable_id))
    ((measurable_stateFirst f hf n).comp (measurable_const.prodMk measurable_id))).symm

private def canonFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Rest) where
  seq t := MeasurableSpace.comap (Prod.snd : Rest → ℕ → unitInterval) inferInstance ⊔
    ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (fun x : Rest ↦ x.1.1 s) inferInstance
  mono' _ t hst := sup_le_sup_left (iSup₂_le fun u hu ↦
    le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (fun x : Rest ↦ x.1.1 u) inferInstance)
      u (hu.trans hst) le_rfl) _
  le' _ := sup_le measurable_snd.comap_le
    (iSup₂_le fun s _ ↦ (((measurable_pi_apply s).comp measurable_goodPath_eval).comp measurable_fst).comap_le)

private lemma measurable_eval_canonFiltration {s t : ℝ≥0} (hst : s ≤ t) :
    Measurable[canonFiltration t] fun x : Rest ↦ x.1.1 s :=
  (comap_measurable fun x : Rest ↦ x.1.1 s).mono ((le_iSup₂_of_le
    (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (fun x : Rest ↦ x.1.1 u) inferInstance)
    s hst le_rfl).trans le_sup_right) le_rfl

private lemma measurable_uniform_canonFiltration (n : ℕ) (t : ℝ≥0) :
    Measurable[canonFiltration t] fun x : Rest ↦ x.2 n :=
  ((measurable_pi_apply n).comp (comap_measurable (Prod.snd : Rest → ℕ → unitInterval))).mono
    le_sup_left le_rfl

private lemma untopA_coe (a : ℝ≥0) : (a : WithTop ℝ≥0).untopA = a := by
  rw [WithTop.untopA_eq_untop (a := (a : WithTop ℝ≥0)) WithTop.coe_ne_top, WithTop.untop_coe]

private lemma measurable_stopped_embedValue (f : Selection) (n : ℕ) (t : ℝ≥0)
    (hT : IsStoppingTime canonFiltration fun x ↦ (embedTime f n x : WithTop ℝ≥0)) :
    Measurable[canonFiltration t] fun x : Rest ↦ x.1.1 (min (embedTime f n x) t) := by
  have hprog : IsStronglyProgressive canonFiltration (fun t (x : Rest) ↦ x.1.1 t) :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun s ↦ (measurable_eval_canonFiltration (s := s) (t := s) le_rfl).stronglyMeasurable)
      (fun x ↦ x.1.1.continuous)
  have h := stronglyMeasurable_stoppedValue_of_le hprog (hT.min_const t)
    (fun x ↦ min_le_right (embedTime f n x : WithTop ℝ≥0) (t : WithTop ℝ≥0))
  change StronglyMeasurable[canonFiltration t] fun x : Rest ↦
    x.1.1 (min (embedTime f n x : WithTop ℝ≥0) (t : WithTop ℝ≥0)).untopA at h
  simpa only [← WithTop.coe_min, untopA_coe] using h.measurable

private lemma stateHit_le_iff (f : Selection) (n : ℕ) (z : State) (u : ℝ≥0) :
    stateHit f n z ≤ u ↔ ∃ s ≤ u, z.2.1.1 s = (selectionAt f n z.1 (z.2.2 0)).1.1 ∨
      z.2.1.1 s = (selectionAt f n z.1 (z.2.2 0)).1.2 := by
  rw [← hitTop_le_iff, ← WithTop.coe_le_coe]
  unfold stateHit
  rw [coe_hit]

private lemma monotone_embedTime (f : Selection) (x : Rest) : Monotone fun n ↦ embedTime f n x := by
  apply monotone_nat_of_le_succ
  intro n
  rw [embedTime_succ]
  exact le_self_add

private theorem isStoppingTime_embedTime (f : Selection)
    (hf : ∀ n, Measurable (Function.uncurry (f n))) (n : ℕ) :
    IsStoppingTime canonFiltration fun x ↦ (embedTime f n x : WithTop ℝ≥0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      intro t
      have e : {x : Rest | (embedTime f 0 x : WithTop ℝ≥0) ≤ t} = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ WithTop.coe_le_coe.2 ((embedTime_zero f x).trans_le zero_le)
      rw [e]
      exact MeasurableSet.univ
    | succ n =>
      intro t
      have hTn : IsStoppingTime canonFiltration fun x ↦ (embedTime f n x : WithTop ℝ≥0) :=
        ih n (Nat.lt_succ_self n)
      let past : Rest → (Finset.Iic n → ℝ) := fun x k ↦ x.1.1 (min (embedTime f k x) t)
      let pair : Rest → CenteredPair := fun x ↦ f n (past x) (x.2 n)
      let v : Rest → C(ℝ≥0, ℝ) := fun x ↦ ⟨fun s ↦ x.1.1 (min s t), by fun_prop⟩
      let σ : Rest → ℝ≥0 := fun x ↦ min (embedTime f n x) t
      have hpast : Measurable[canonFiltration t] past :=
        (@measurable_pi_iff Rest (Finset.Iic n) (fun _ ↦ ℝ) (canonFiltration t)
          (fun _ ↦ inferInstance) past).2 fun k ↦ measurable_stopped_embedValue f (k : ℕ) t
            (ih (k : ℕ) (Nat.lt_succ_of_le (Finset.mem_Iic.mp k.property)))
      have hpair : Measurable[canonFiltration t] pair :=
        (hf n).comp (hpast.prodMk (measurable_uniform_canonFiltration n t))
      have hv : Measurable[canonFiltration t] v :=
        measurable_continuousMap_of_eval (𝓖 := canonFiltration t) fun s ↦
          measurable_eval_canonFiltration (min_le_right s t)
      have hσ : Measurable[canonFiltration t] σ := by
        refine measurable_of_Iic fun s ↦ ?_
        rcases le_total t s with h | h
        · have e : σ ⁻¹' Set.Iic s = Set.univ :=
            Set.eq_univ_of_forall fun x ↦ (min_le_right _ _).trans h
          rw [e]
          exact MeasurableSet.univ
        · rcases h.eq_or_lt with rfl | h
          · have e : σ ⁻¹' Set.Iic s = Set.univ := Set.eq_univ_of_forall fun x ↦ min_le_right _ _
            rw [e]
            exact MeasurableSet.univ
          · have e : σ ⁻¹' Set.Iic s = {x : Rest | (embedTime f n x : WithTop ℝ≥0) ≤ s} := by
              ext x
              simp only [σ, Set.mem_preimage, Set.mem_Iic, min_le_iff, h.not_ge, or_false,
                Set.mem_ofPred_eq, WithTop.coe_le_coe]
            rw [e]
            exact canonFiltration.mono h.le _ (hTn s)
      have hset : {x : Rest | (embedTime f (n + 1) x : WithTop ℝ≥0) ≤ t} =
          {x : Rest | (embedTime f n x : WithTop ℝ≥0) ≤ t} ∩
          {x | hitTop ((pair x).1.1, (pair x).1.2,
            ⟨fun s ↦ v x (σ x + s) - v x (σ x), by fun_prop⟩) ≤ ((t - σ x : ℝ≥0) : WithTop ℝ≥0)} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_le_coe, hitTop_le_iff,
          embedTime_succ]
        have key (h : embedTime f n x ≤ t) : stateHit f n (state f n x) ≤ t - embedTime f n x ↔
            ∃ s ≤ t - σ x, v x (σ x + s) - v x (σ x) = (pair x).1.1 ∨
              v x (σ x + s) - v x (σ x) = (pair x).1.2 := by
          have eσ : σ x = embedTime f n x := min_eq_left h
          have hsel : selectionAt f n (state f n x).1 ((state f n x).2.2 0) = pair x := by
            unfold selectionAt pair past
            congr 1
            · funext k
              rw [state_history f n x (k : ℕ) (Finset.mem_Iic.mp k.property)]
              change x.1.1 (embedTime f (k : ℕ) x) = x.1.1 (min (embedTime f (k : ℕ) x) t)
              rw [min_eq_left ((monotone_embedTime f x (Finset.mem_Iic.mp k.property)).trans h)]
            · rw [state_uniform]
              simp
          rw [stateHit_le_iff, hsel, eσ]
          refine exists_congr fun s ↦ and_congr_right fun hs ↦ ?_
          have hs' : embedTime f n x + s ≤ t := by
            have h1 := add_le_add_right hs (embedTime f n x)
            rwa [add_tsub_cancel_of_le h] at h1
          have e1 : v x (embedTime f n x + s) = x.1.1 (embedTime f n x + s) :=
            congrArg x.1.1 (min_eq_left hs')
          have e2 : v x (embedTime f n x) = x.1.1 (embedTime f n x) :=
            congrArg x.1.1 (min_eq_left h)
          rw [state_path f n x s, e1, e2]
        constructor
        · intro h
          have h1 : embedTime f n x ≤ t := le_self_add.trans h
          exact ⟨h1, (key h1).1 (le_tsub_of_add_le_left h)⟩
        · rintro ⟨h1, h2⟩
          have h3 := add_le_add_right ((key h1).2 h2) (embedTime f n x)
          rwa [add_tsub_cancel_of_le h1] at h3
      rw [hset]
      refine MeasurableSet.inter (hTn t) ?_
      exact measurableSet_hitTop_le (𝓖 := canonFiltration t)
        (measurable_subtype_coe.comp hpair) hv hσ (hσ.const_sub t)

end EmbeddingCanon

open EmbeddingCanon PathEmbedding

/-- Step for [kallenberg2021], Theorem 22.16: let `μ n` be laws with mean zero that depend
measurably on `n + 1` real numbers. On some standard Borel space there are a Brownian motion `W` and
optional times `T n` such that, given the times and values up to `n`, the increment of the value has
the law `μ n` at the past values, the mean of the increment of the time is the second moment of this
law, and its second moment is at most four times the fourth moment of this law. -/
theorem exists_canonical_embedding (μ : ∀ n : ℕ, Kernel (Finset.Iic n → ℝ) ℝ)
    [∀ n, IsMarkovKernel (μ n)] (hint : ∀ n x, Integrable id (μ n x))
    (hmean : ∀ n x, ∫ y, y ∂μ n x = 0) :
    ∃ (E : Type) (_ : MeasurableSpace E) (_ : StandardBorelSpace E) (Q : Measure E)
      (𝓑 : Filtration ℝ≥0 ‹_›) (W : ℝ≥0 → E → ℝ) (T : ℕ → E → ℝ≥0)
      (K : ∀ n, Kernel (Finset.Iic n → ℝ) (ℝ≥0 × ℝ)),
      IsProbabilityMeasure Q ∧ IsBrownianWithOptionalTimes 𝓑 Q W T ∧ (∀ x, W 0 x = 0) ∧
      (∀ x, Continuous fun t ↦ W t x) ∧ (∀ n, Measurable (T n)) ∧
      (∀ n, Measurable fun x ↦ W (T n x) x) ∧ (∀ n, IsMarkovKernel (K n)) ∧
      (∀ n h, (K n h).map Prod.snd = μ n h) ∧
      (∀ n h, ∫⁻ p, (p.1 : ℝ≥0∞) ∂K n h = ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ n h) ∧
      (∀ n h, ∫⁻ p, (p.1 : ℝ≥0∞) ^ 2 ∂K n h ≤ 4 * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ n h) ∧
      ∀ n, Q.map (fun x ↦ ((fun k : Finset.Iic n ↦ (W (T k x) x, T k x)),
        (T (n+1) x - T n x, W (T (n+1) x) x - W (T n x) x))) =
        (Q.map fun x (k : Finset.Iic n) ↦ (W (T k x) x, T k x)) ⊗ₘ
          ((K n).comap (fun h k ↦ (h k).1) (by fun_prop)) := by
  have hsel (n : ℕ) := exists_measurable_selection (μ n) (hint n) (hmean n)
  choose f hf hμ using hsel
  obtain ⟨ν, hνprob, hν⟩ := exists_measure_goodPath
  have := isProbabilityMeasure_restMeasure ν
  have : StandardBorelSpace GoodPath := standardBorelSpace_goodPath
  have hB : IsBrownianReal (fun t (x : Rest) ↦ x.1.1 t) (restMeasure ν) :=
    isBrownianReal_comp_fst hν (fun t ↦ (measurable_pi_apply t).comp measurable_goodPath_eval) fun w ↦ w.1.continuous
  have h12 : IndepFun (Prod.fst : Rest → GoodPath) Prod.snd (restMeasure ν) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hindep : IndepFun (Prod.snd : Rest → ℕ → unitInterval)
      (fun x t ↦ x.1.1 t) (restMeasure ν) := h12.symm.comp measurable_id measurable_goodPath_eval
  have hBF : IsFiltrationBrownianReal canonFiltration (restMeasure ν) (fun t x ↦ x.1.1 t) :=
    isFiltrationBrownianReal_of_indepFun hB hindep fun t ↦ rfl
  refine ⟨Rest, inferInstance, inferInstance, restMeasure ν, canonFiltration,
    fun t x ↦ x.1.1 t, embedTime f, stepKernel ν f, inferInstance,
    ⟨hBF, isStoppingTime_embedTime f hf, embedTime_zero f, monotone_embedTime f⟩,
    fun x ↦ x.1.2.zero, fun x ↦ x.1.1.continuous, measurable_embedTime f hf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact measurable_eval_path (measurable_subtype_coe.comp measurable_fst) (measurable_embedTime f hf n)
  · intro n
    exact isMarkovKernel_stepKernel ν f hf n
  · intro n h
    rw [stepKernel_apply ν f hf]
    exact (stepLaw_moments hν (hf n).of_uncurry_left (hμ n h)).1
  · intro n h
    rw [stepKernel_apply ν f hf]
    exact (stepLaw_moments hν (hf n).of_uncurry_left (hμ n h)).2.1
  · intro n h
    rw [stepKernel_apply ν f hf]
    exact (stepLaw_moments hν (hf n).of_uncurry_left (hμ n h)).2.2
  · intro n
    have hpast : (fun x : Rest ↦ historyPast n (state f n x).1) =
        (fun x (k : Finset.Iic n) ↦ (x.1.1 (embedTime f k x), embedTime f k x)) := by
      funext x k
      exact state_history f n x (k : ℕ) (Finset.mem_Iic.mp k.property)
    have hnext : (fun x : Rest ↦ stateFirst f n (state f n x)) = fun x ↦
        (embedTime f (n + 1) x - embedTime f n x,
          x.1.1 (embedTime f (n + 1) x) - x.1.1 (embedTime f n x)) := by
      funext x
      apply Prod.ext
      · rw [embedTime_succ, add_tsub_cancel_left]
        rfl
      · rw [embedTime_succ]
        exact state_path f n x (stateHit f n (state f n x))
    have hjoint : (fun x : Rest ↦ (historyPast n (state f n x).1, stateFirst f n (state f n x))) =
        (fun x : Rest ↦ ((fun k : Finset.Iic n ↦ (x.1.1 (embedTime f k x), embedTime f k x)),
          (embedTime f (n + 1) x - embedTime f n x,
            x.1.1 (embedTime f (n + 1) x) - x.1.1 (embedTime f n x)))) := by
      funext x
      rw [congrFun hpast x, congrFun hnext x]
    change (restMeasure ν).map (fun x : Rest ↦
      ((fun k : Finset.Iic n ↦ (x.1.1 (embedTime f k x), embedTime f k x)),
        (embedTime f (n + 1) x - embedTime f n x,
          x.1.1 (embedTime f (n + 1) x) - x.1.1 (embedTime f n x)))) = _
    rw [← hjoint, ← hpast]
    exact map_past_next ν hν f hf n

end Kallenberg.Internal.FunctionalConvergence
