/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
import Kallenberg.Internal.StochasticEquations.WienerMeasure
import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.FunctionalConvergence.Independence

/-! # A solution that cannot be transferred without an extension

Used for the statements of `Kallenberg.StochasticEquations.FunctionalSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

/-- The law of a fair coin on `Bool`. -/
private noncomputable def fairCoin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The fair-coin law is a probability measure. -/
private local instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin :=
  ⟨by simp [fairCoin, ENNReal.inv_two_add_inv_two]⟩

/-- Each outcome has probability one half under the fair-coin law. -/
private lemma fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  cases b <;> simp [fairCoin]

/-- The path which is the identity for `true` and zero for `false`. -/
private noncomputable def coinPath (b : Bool) : C(ℝ≥0, Fin 1 → ℝ) :=
  if b then ⟨fun t _ ↦ (t : ℝ), continuous_pi fun _ ↦ NNReal.continuous_coe⟩ else 0

private lemma coinPath_true (t : ℝ≥0) (i : Fin 1) : coinPath true t i = (t : ℝ) := by
  simp [coinPath]

/-- The raw filtration on a fair coin and a canonical path, with the coin known at time zero. -/
private noncomputable def coinBrownianFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))) where
  seq t := MeasurableSpace.comap Prod.fst ⊤ ⊔
    MeasurableSpace.comap Prod.snd (evalFiltration (EuclideanSpace ℝ (Fin 1)) t)
  mono' _ _ hst := sup_le_sup_left (MeasurableSpace.comap_mono ((evalFiltration _).mono hst)) _
  le' t := sup_le
    ((MeasurableSpace.comap_mono le_top).trans measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono ((evalFiltration _).le t)).trans measurable_snd.comap_le)

/-- The second coordinate of the coin-path product is Brownian for its raw filtration. -/
private lemma isFiltrationBrownianVec_coinBrownianFiltration
    (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure W]
    (hW : IsBrownianVec (fun t w ↦ w t) W) :
    IsFiltrationBrownianVec coinBrownianFiltration (fairCoin.prod W) fun t ω ↦ ω.2 t := by
  let 𝓦 : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) :=
    evalFiltration (EuclideanSpace ℝ (Fin 1))
  let 𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))) := coinBrownianFiltration
  have hsnd : MeasurePreserving Prod.snd (fairCoin.prod W) W := measurePreserving_snd
  have hind : Indep (MeasurableSpace.comap (Prod.fst : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → Bool) ⊤)
      (MeasurableSpace.comap (Prod.snd : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → _)
        (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))) (fairCoin.prod W) :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  have hWi : HasIndepFutureIncrements (fun t (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) ↦ w t) 𝓦 W :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced (fun t ↦ measurable_eval t) hW
  have hFuture : HasIndepFutureIncrements
      (fun t (ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) ↦ ω.2 t) 𝓗 (fairCoin.prod W) := by
    refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
    · have h1 : Measurable[(𝓦 t).comap (Prod.snd : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → _)]
          fun ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦ ω.2 t :=
        (hWi.adapted t).comp (comap_measurable _)
      exact h1.mono le_sup_right le_rfl
    · have hF : MeasurableSpace.comap
          (fun w (t : ℝ≥0) ↦ w (s + t) - w s) inferInstance ≤
            (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) :=
        (Measurable.of_eval fun t ↦ (measurable_eval _).sub (measurable_eval _)).comap_le
      have h2 := Kallenberg.Internal.FunctionalConvergence.indep_comap_of_measurePreserving hsnd hF (𝓦.le s)
        (hWi.indep s)
      rw [MeasurableSpace.comap_comp] at h2
      have hF' : MeasurableSpace.comap
          (fun (ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (t : ℝ≥0) ↦ ω.2 (s + t) - ω.2 s)
            inferInstance ≤ MeasurableSpace.comap
              (Prod.snd : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → _) inferInstance :=
        MeasurableSpace.comap_comp.symm.le.trans (MeasurableSpace.comap_mono hF)
      refine (Kallenberg.Internal.FunctionalConvergence.indep_sup_left_of_indep_sup
        ((MeasurableSpace.comap_mono le_top).trans measurable_fst.comap_le)
        ((MeasurableSpace.comap_mono (𝓦.le s)).trans measurable_snd.comap_le)
        (hF'.trans measurable_snd.comap_le) ?_ h2.symm).symm
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind
        (sup_le (MeasurableSpace.comap_mono (𝓦.le s)) hF')) (MeasurableSpace.comap_mono le_top)
  exact ⟨Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving hsnd
    (fun t ↦ measurable_eval t) hW, hFuture⟩

/-- The completed canonical path space with its zero initial value is a basic triple. -/
private lemma isBasicTriple_wiener
    (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure W]
    (hW : IsBrownianVec (fun t w ↦ w t) W) :
    IsBasicTriple ((evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W) W.completion
      id (fun _ ↦ (0 : Fin 1 → ℝ)) := by
  have hraw : IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin 1))) W
      (fun t w ↦ w t) :=
    ⟨hW, Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced (fun t ↦ measurable_eval t) hW⟩
  have haug := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hraw
  obtain ⟨⟨hrc, hcomp, -⟩, -⟩ := Kallenberg.augmentation_isLeast
    (evalFiltration (EuclideanSpace ℝ (Fin 1))) W
  exact ⟨hrc, hcomp, haug, measurable_const⟩

/-- The randomized path is measurable on the raw product space. -/
private lemma measurable_coinPath :
    Measurable fun ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦ coinPath ω.1 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t ↦ measurable_pi_iff.2 fun i ↦ ?_
  exact (measurable_of_finite fun b ↦ coinPath b t i).comp measurable_fst

/-- The randomized path is adapted to the raw product filtration, including at time zero. -/
private lemma adapted_coinPath :
    Adapted coinBrownianFiltration fun t (ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) ↦
      coinPath ω.1 t := by
  intro t
  have hfst : Measurable[coinBrownianFiltration t]
      (Prod.fst : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → Bool) :=
    (comap_measurable _).mono le_sup_left le_rfl
  exact (measurable_pi_iff.2 fun i ↦ measurable_of_finite fun b ↦ coinPath b t i).comp hfst

open scoped Classical in
/-- The randomized path solves the scalar equation with zero diffusion and the drift which is zero
at zero and one elsewhere. -/
private lemma isSDESolution_coinPath
    (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure W]
    (hW : IsBrownianVec (fun t w ↦ w t) W) :
    IsSDESolution (scalarDiffusion fun _ ↦ 0) (scalarDrift fun x ↦ if x = 0 then 0 else 1)
      (coinBrownianFiltration.augmentation (fairCoin.prod W)) (fairCoin.prod W).completion Prod.snd
        (fun ω ↦ coinPath ω.1) := by
  let sourceProbability : IsProbabilityMeasure (fairCoin.prod W).completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion (fairCoin.prod W)
  have hraw := isFiltrationBrownianVec_coinBrownianFiltration W hW
  have hB := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hraw
  obtain ⟨⟨hrc, hcomp, -⟩, -⟩ := Kallenberg.augmentation_isLeast coinBrownianFiltration (fairCoin.prod W)
  have hσ : IsProgressiveFunctional (scalarDiffusion fun _ ↦ (0 : ℝ)) :=
    isProgressiveFunctional_stateFunctional stronglyMeasurable_const
  have hb : IsProgressiveFunctional (scalarDrift fun x ↦ if x = 0 then 0 else 1) := by
    apply isProgressiveFunctional_stateFunctional
    have hm : Measurable (fun x : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦
        if x 0 = 0 then (0 : ℝ) else 1) :=
      measurable_pi_iff.2 fun _ ↦ Measurable.ite
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
        measurable_const measurable_const
    exact hm.stronglyMeasurable
  have hadapted : Adapted (coinBrownianFiltration.augmentation (fairCoin.prod W))
      (fun t (ω : NullMeasurableSpace
        (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (fairCoin.prod W)) ↦ coinPath ω.1 t) := by
    intro t
    exact (adapted_coinPath t).mono ((Kallenberg.augmentation_isLeast
      coinBrownianFiltration (fairCoin.prod W)).1.2.2 t) le_rfl
  have hfin : ∀ᵐ ω ∂(fairCoin.prod W).completion, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖(scalarDiffusion fun _ ↦ (0 : ℝ)) s (coinPath ω.1) i j‖ₑ ^ 2 +
          ∑ i, ‖(scalarDrift fun x ↦ if x = 0 then 0 else 1) s (coinPath ω.1) i‖ₑ)
          ∂lebesgueNNReal < ∞ := by
    refine .of_forall fun ω t ↦ calc
      _ ≤ ∫⁻ _s in Set.Ioc 0 t, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
        refine lintegral_mono fun s ↦ ?_
        simp only [Fin.sum_univ_one, scalarDiffusion, scalarDrift, stateFunctional, Matrix.of_apply]
        split_ifs <;> simp
      _ = (t : ℝ≥0∞) := by
        rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      _ < ∞ := ENNReal.coe_lt_top
  refine (isSDESolution_iff hσ hb).2 ⟨hrc, hcomp, hB, hadapted, hfin, ?_⟩
  refine ⟨fun _ _ _ _ ↦ 0, ?_, ?_⟩
  · intro i j
    have hcoord := (Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced).1 hB j
    have hcont (ω : NullMeasurableSpace
        (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (fairCoin.prod W)) :
        Continuous fun t ↦ ω.2 t j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp ω.2.continuous
    have hI := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_brownian hcomp
      hcoord.isBrownianReal hcoord.hasIndepFutureIncrements hcont
    simpa [scalarDiffusion, stateFunctional] using
      Kallenberg.isStochasticIntegral_linear_integrand hcomp hI hI 0 0
  · refine .of_forall fun ω t i ↦ ?_
    cases hω : ω.1 with
    | false => simp [scalarDrift, stateFunctional, coinPath]
    | true =>
      have hint : ∫ s in Set.Ioc 0 t, (if (s : ℝ) = 0 then (0 : ℝ) else 1) ∂lebesgueNNReal =
          (t : ℝ) := by
        calc
          _ = ∫ _s in Set.Ioc 0 t, (1 : ℝ) ∂lebesgueNNReal := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            simp [hs.1.ne']
          _ = ∫ _x in (0 : ℝ)..(t : ℝ), (1 : ℝ) :=
            Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal (fun _ ↦ 1) t
          _ = (t : ℝ) := by simp
      simp only [scalarDrift, stateFunctional, coinPath_true, NNReal.coe_zero, zero_add,
        Finset.sum_const_zero]
      exact hint.symm

/-- The state paths whose value at time one is one. -/
private def unitAtOne : Set C(ℝ≥0, Fin 1 → ℝ) := {x | x 1 0 = 1}

/-- The time-one unit-value event is Borel measurable. -/
private lemma measurableSet_unitAtOne : MeasurableSet unitAtOne :=
  measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_eval 1)) measurable_const

/-- A rectangle with the time-one unit-value event is Borel measurable. -/
private lemma measurableSet_unitAtOne_prod {D : Set C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hD : MeasurableSet D) : MeasurableSet (unitAtOne ×ˢ D) :=
  measurableSet_unitAtOne.prod hD

/-- On the randomized product space, the joint law has mass one half of `W D` on the time-one
unit-value rectangle. -/
private lemma map_pair_coinPath_apply
    (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure W]
    {D : Set C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} (hD : MeasurableSet D) :
    ((fairCoin.prod W).completion.map fun ω ↦ (coinPath ω.1, ω.2)) (unitAtOne ×ˢ D) =
      2⁻¹ * W D := by
  have hpair : Measurable fun ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦
      (coinPath ω.1, ω.2) := measurable_coinPath.prodMk measurable_snd
  have hpre : (fun ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦ (coinPath ω.1, ω.2)) ⁻¹'
      (unitAtOne ×ˢ D) = {true} ×ˢ D := by
    ext ω
    cases h : ω.1 <;> simp [unitAtOne, h, coinPath]
  calc
    _ = ((fairCoin.prod W).map fun ω : Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) ↦
        (coinPath ω.1, ω.2)) (unitAtOne ×ˢ D) :=
      congrArg (fun μ : Measure (C(ℝ≥0, Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) ↦
        μ (unitAtOne ×ˢ D))
        (Kallenberg.Internal.BrownianCalculus.map_completion_eq (fairCoin.prod W) hpair.aemeasurable)
    _ = (fairCoin.prod W) ({true} ×ˢ D) := by
      rw [Measure.map_apply hpair (measurableSet_unitAtOne_prod hD), hpre]
    _ = _ := by rw [Measure.prod_prod, fairCoin_singleton]

/-- No completed-canonical process can have the joint law of the randomized path and the driver. -/
private lemma no_transfer_wiener
    (W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure W]
    (X' : NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W → C(ℝ≥0, Fin 1 → ℝ))
    (hX' : Measurable X') :
    (W.completion.map (fun ω ↦ (X' ω, (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))))) :
      Measure (C(ℝ≥0, Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))) ≠
      (fairCoin.prod W).completion.map (fun ω ↦ (coinPath ω.1, ω.2)) := by
  intro hlaw
  let A : Set C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) := X' ⁻¹' unitAtOne
  have hA : NullMeasurableSet A W := hX' measurableSet_unitAtOne
  obtain ⟨A', -, hA'm, hAeq⟩ := hA.exists_measurable_superset_ae_eq
  have hBid : @Measurable (NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W)
      C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) NullMeasurableSpace.instMeasurableSpace inferInstance id := by
    intro D hD
    change NullMeasurableSet D W
    exact hD.nullMeasurableSet
  have hpair : @Measurable (NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W)
      (C(ℝ≥0, Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
      NullMeasurableSpace.instMeasurableSpace inferInstance
      (fun ω ↦ (X' ω, (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))))) := hX'.prodMk hBid
  have htarget {D : Set C(ℝ≥0, EuclideanSpace ℝ (Fin 1))} (hD : MeasurableSet D) :
      W.completion (A ∩ D) = 2⁻¹ * W D := by
    have hm := @Measure.map_apply
      (NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W)
      (C(ℝ≥0, Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
      NullMeasurableSpace.instMeasurableSpace inferInstance W.completion
      (fun ω ↦ (X' ω, (ω : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))))) hpair
      (unitAtOne ×ˢ D) (measurableSet_unitAtOne_prod hD)
    rw [hlaw, map_pair_coinPath_apply W hD] at hm
    exact hm.symm
  have hAprob : W A = 2⁻¹ := by
    have h := htarget (D := Set.univ) MeasurableSet.univ
    change W (A ∩ Set.univ) = 2⁻¹ * W Set.univ at h
    simpa only [Set.inter_univ, measure_univ, mul_one] using h
  have hA'prob : W A' = 2⁻¹ := by
    rw [measure_congr hAeq]
    exact hAprob
  have hcontra := htarget hA'm
  have hinter : W (A ∩ A') = W A' := by
    apply measure_congr
    filter_upwards [hAeq] with w hw
    simp only [Set.mem_inter_iff]
    rw [← hw]
    simp
  change W (A ∩ A') = 2⁻¹ * W A' at hcontra
  rw [hinter, hA'prob] at hcontra
  have hr := congrArg ENNReal.toReal hcontra
  norm_num [ENNReal.toReal_inv, ENNReal.toReal_mul] at hr

open scoped Classical in
/-- [kallenberg2021], discussion after Lemma 32.16: a randomized solution of a scalar equation whose
joint law with its Brownian driver cannot be realized on the completed canonical driver space. -/
theorem exists_solution_not_transferable_without_extension :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
      (X : Ω → C(ℝ≥0, Fin 1 → ℝ)), IsProbabilityMeasure P ∧
        IsSDESolution (scalarDiffusion fun _ ↦ 0) (scalarDrift fun x ↦ if x = 0 then 0 else 1) 𝓕 P B X ∧
        ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓕' : Filtration ℝ≥0 m')
          (B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (ξ : Ω' → Fin 1 → ℝ), IsProbabilityMeasure P' ∧ IsBasicTriple 𝓕' P' B' ξ ∧
            P'.map ξ = P.map (fun ω ↦ X ω 0) ∧
              ∀ X' : Ω' → C(ℝ≥0, Fin 1 → ℝ), Measurable X' → P'.map (fun ω ↦ (X' ω, B' ω)) ≠ P.map fun ω ↦ (X ω, B ω) := by
  obtain ⟨W, ⟨hWprob, hW⟩, -⟩ := existsUnique_isBrownianVec_eval 1
  let wienerProbability : IsProbabilityMeasure W := hWprob
  let sourceProbability : IsProbabilityMeasure (fairCoin.prod W).completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion (fairCoin.prod W)
  let targetProbability : IsProbabilityMeasure W.completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion W
  refine ⟨NullMeasurableSpace (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (fairCoin.prod W),
    inferInstance, (fairCoin.prod W).completion, coinBrownianFiltration.augmentation (fairCoin.prod W),
    Prod.snd, (fun ω ↦ coinPath ω.1), sourceProbability, isSDESolution_coinPath W hW, ?_⟩
  refine ⟨NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W, inferInstance, W.completion,
    (evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W, id, (fun _ ↦ 0), targetProbability,
    isBasicTriple_wiener W hW, ?_, ?_⟩
  · have hzero : (fun ω : NullMeasurableSpace
        (Bool × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) (fairCoin.prod W) ↦ coinPath ω.1 0) =
        fun _ ↦ (0 : Fin 1 → ℝ) := by
      funext ω
      cases ω.1 <;> rfl
    rw [hzero]
    simp [Measure.map_const, measure_univ]
  · intro X' hX'
    exact no_transfer_wiener W X' hX'

end Kallenberg.Internal.StochasticEquations
