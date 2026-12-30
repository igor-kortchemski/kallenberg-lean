/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.LevyProcesses.ProcessCoupling
public import Kallenberg.Internal.LevyProcesses.ClockedSteps
public import Kallenberg.Internal.LevyProcesses.FullCoupling
public import Kallenberg.Internal.InfinitelyDivisible.Rows
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.InfinitelyDivisible.Rows

/-! # Auxiliary results: Poissonize the row sums and transfer

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.PoissonizedWalks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- For [kallenberg2021], Corollary 16.17, let `X` be a Lévy process in `ℝᵈ` with almost surely
right-continuous paths with left limits. Let `S^0, S^1, …` be random walks in `ℝᵈ` started at `0`,
such that `S^n_{k_n} → X_1` in distribution for natural numbers `k_n → ∞`. For each `n`, let `N^n`
be a rate-one Poisson counting process independent of `S^n`. On an extension of the probability
space of `X`, there are processes `W^n` with the respective laws of `t ↦ S^n (N^n (k_n t))`, and
`sup_{0 ≤ s ≤ t} |W^n_s - X_s| → 0` in probability for every `t`. Each `W^n` has almost surely
right-continuous paths with left limits. The same Poisson process may be used for all `n` when the
walks are on a common space and each is independent of it. For a counterexample without the
condition that the walks start at `0`, see
`exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup_comp_poissonCounting`. -/
theorem exists_tendstoInMeasure_runningSup_of_isRandomWalk_comp_poissonCounting {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {S : ∀ n, ℕ → Ωn n → EuclideanSpace ℝ (Fin d)} {N : ∀ n, ℝ≥0 → Ωn n → ℕ} {k : ℕ → ℕ} (hX : IsLevyProcess X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hS : ∀ n, IsRandomWalk (S n) (Pn n)) (hk : Tendsto k atTop atTop)
    (hlim : TendstoInDistribution (fun n ↦ S n (k n)) atTop (X 1) Pn P) (hN : ∀ n, IsPoissonCounting (N n) 1 (Pn n))
    (hSN : ∀ n, IndepFun (fun ω j ↦ S n j ω) (fun ω t ↦ N n t ω) (Pn n)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ S n (N n (k n * t) ω) ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  have hrow : ∀ n : ℕ, ∃ V : ℕ → Ωn n → E,
      (∀ j, Measurable (V j)) ∧ iIndepFun V (Pn n) ∧
      (∀ j, IdentDistrib (V j) (V 0) (Pn n) (Pn n)) ∧
      (∀ᵐ ω ∂Pn n, ∀ j, S n j ω = ∑ a ∈ Finset.range j, V a ω) ∧
      AEMeasurable (fun ω t ↦ S n (N n ((k n : ℝ≥0) * t) ω) ω) (Pn n) ∧
      IsCompoundPoissonProcess (fun t ω ↦ S n (N n ((k n : ℝ≥0) * t) ω) ω)
        ((k n : ℝ≥0) • (Pn n).map (V 0)) (Pn n) :=
    fun n ↦ ClockedSteps.exists_compoundPoisson_of_isRandomWalk (hS n) (hN n) (hSN n) (k n)
  choose V hVmeas hVind hVident hSsum hYm hYcp using hrow
  let Y : ∀ n, ℝ≥0 → Ωn n → E := fun n t ω ↦ S n (N n ((k n : ℝ≥0) * t) ω) ω
  let q : ℕ → Measure E := fun n ↦ (Pn n).map (V n 0)
  have hqprob : ∀ n, IsProbabilityMeasure (q n) := fun n ↦ inferInstance
  -- Product measure on the original spaces
  let PI : Measure ((n : ℕ) → Ωn n) := Measure.infinitePi (fun n ↦ Pn n)
  have hPI : IsProbabilityMeasure PI := inferInstance
  let ξ : (n : ℕ) → Fin (k n) → ((m : ℕ) → Ωn m) → E :=
    fun n j ω ↦ V n j (ω n)
  have hξ_meas : ∀ n j, Measurable (ξ n j) :=
    fun n j ↦ (hVmeas n j).comp (measurable_pi_apply n)
  have hEval : ∀ n, MeasurePreserving (Function.eval n) PI (Pn n) :=
    fun n ↦ measurePreserving_eval_infinitePi (fun m ↦ Pn m) n
  have hξ_indep : ∀ n, iIndepFun (ξ n) PI := by
    intro n
    have h1 : iIndepFun (fun j : ℕ ↦ fun ω : (m : ℕ) → Ωn m ↦ V n j (ω n)) PI :=
      Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving (hEval n) (hVmeas n) (hVind n)
    exact h1.precomp (g := Fin.val) (f := fun j : ℕ ↦ fun ω : (m : ℕ) → Ωn m ↦ V n j (ω n))
      Fin.val_injective
  have hcoordMap : ∀ n j, Measure.map (ξ n j) PI = q n := by
    intro n j
    change Measure.map (V n j ∘ Function.eval n) PI = q n
    rw [← Measure.map_map (hVmeas n j) (measurable_pi_apply (X := Ωn) n) (μ := PI),
      (hEval n).map_eq]
    exact (hVident n j).map_eq
  have hiid : IsIIDArray (m := k) ξ PI := {
    measurable := hξ_meas
    iIndepFun_row := hξ_indep
    identDistrib := by
      intro n i j
      exact ⟨(hξ_meas n i).aemeasurable, (hξ_meas n j).aemeasurable,
        (hcoordMap n i).trans (hcoordMap n j).symm⟩
    tendsto_length := hk }
  let μ : ℕ → ProbabilityMeasure E := fun n ↦ ⟨(Pn n).map (S n (k n)), inferInstance⟩
  have hSumEq : ∀ n, (fun ω : (m : ℕ) → Ωn m ↦ ∑ j : Fin (k n), ξ n j ω) =ᵐ[PI]
      fun ω ↦ S n (k n) (ω n) := by
    intro n
    filter_upwards [(hEval n).quasiMeasurePreserving.ae (hSsum n)] with ω hω
    calc
      ∑ j : Fin (k n), ξ n j ω = ∑ j : Fin (k n), V n j (ω n) := rfl
      _ = ∑ a ∈ Finset.range (k n), V n a (ω n) :=
            Fin.sum_univ_eq_sum_range (fun a ↦ V n a (ω n)) (k n)
      _ = S n (k n) (ω n) := (hω (k n)).symm
  have hEval_map (n : ℕ) {f : Ωn n → E} (hf : AEMeasurable f (Pn n)) :
      Measure.map (fun ω : (m : ℕ) → Ωn m ↦ f (ω n)) PI = (Pn n).map f := by
    have hcomp : (fun ω : (m : ℕ) → Ωn m ↦ f (ω n)) = f ∘ Function.eval n := rfl
    rw [hcomp]
    have hg : AEMeasurable f (Measure.map (Function.eval n) PI) := by
      rw [(hEval n).map_eq]
      exact hf
    have hf' : AEMeasurable (Function.eval n) PI :=
      (measurable_pi_apply (X := Ωn) n).aemeasurable
    rw [← AEMeasurable.map_map_of_aemeasurable hg hf', (hEval n).map_eq]
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j : Fin (k n), ξ n j ω) (μ n) PI := by
    intro n
    have hmeas_sum : Measurable (fun ω : (m : ℕ) → Ωn m ↦ ∑ j : Fin (k n), ξ n j ω) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ hξ_meas n j
    refine ⟨hmeas_sum.aemeasurable, ?_⟩
    rw [Measure.map_congr (hSumEq n), hEval_map n (hlim.forall_aemeasurable n)]
    rfl
  let ν : (n : ℕ) → Fin (k n) → Measure E := fun n _ ↦ q n
  have hν_fin : ∀ n j, IsFiniteMeasure (ν n j) := fun n j ↦ inferInstance
  let Pc : Measure ((n : ℕ) × Fin (k n) → E) :=
    Kallenberg.Internal.InfinitelyDivisible.rows_compoundPoissonSpace ν
  have hPc : IsProbabilityMeasure Pc :=
    Kallenberg.Internal.InfinitelyDivisible.rows_isProbabilityMeasure_compoundPoissonSpace ν
  let ξ' : (n : ℕ) → Fin (k n) → ((m : ℕ) × Fin (k m) → E) → E :=
    fun n ↦ Kallenberg.Internal.InfinitelyDivisible.rows_compoundPoissonArray (m := k) n
  have hindep' : ∀ n, iIndepFun (ξ' n) Pc :=
    fun n ↦ Kallenberg.Internal.InfinitelyDivisible.rows_iIndepFun_compoundPoissonArray ν n
  have hlaw' : ∀ n j, HasLaw (ξ' n j) ((q n).compoundPoisson) Pc := by
    intro n j
    simpa [ξ', ν] using Kallenberg.Internal.InfinitelyDivisible.rows_hasLaw_compoundPoissonArray ν n j
  let μ' : ℕ → ProbabilityMeasure E := fun n ↦
    (Pc.map (fun ω ↦ ∑ j : Fin (k n), ξ' n j ω)).toProbabilityMeasure
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j : Fin (k n), ξ' n j ω) (μ' n) Pc := by
    intro n
    have hmeas : Measurable (fun ω : (m : ℕ) × Fin (k m) → E ↦ ∑ j : Fin (k n), ξ' n j ω) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_pi_apply (⟨n, j⟩ : (m : ℕ) × Fin (k m))
    simpa [μ'] using hasLaw_map hmeas.aemeasurable
  have hlaw_eq : ∀ n j, HasLaw (ξ' n j) ((Measure.map (ξ n j) PI).compoundPoisson) Pc := by
    intro n j
    rw [hcoordMap n j]
    exact hlaw' n j
  have hsub : SubseqEquiv μ μ' :=
    Kallenberg.Internal.InfinitelyDivisible.subseqEquiv_compoundPoisson_of_iid (d := d) (m := k) (ξ := ξ) (ξ' := ξ')
      hiid hindep' hlaw_eq hμ hμ'
  let μ0 : ProbabilityMeasure E := ⟨P.map (X 1), inferInstance⟩
  have hμ_tendsto : Tendsto μ atTop (𝓝 μ0) := by
    simpa [μ, μ0, E] using hlim.tendsto
  have hμ'_tendsto : Tendsto μ' atTop (𝓝 μ0) := by
    have h := (hsub id strictMono_id μ0).mp (by simpa using hμ_tendsto)
    simpa using h
  have hchar : ∀ n (u : E), charFun (μ' n : Measure E) u =
      charFun ((Pn n).map (Y n 1)) u := by
    intro n u
    let F : E → ℂ := fun x ↦ Complex.exp (↑(inner ℝ u x) * Complex.I) - 1
    have hprod : charFun (μ' n : Measure E) u =
        ∏ j : Fin (k n), charFun (Pc.map (ξ' n j)) u :=
      Kallenberg.Internal.InfinitelyDivisible.rows_charFun_prod_of_hasLaw_sum
        (P := Pc) (X := ξ' n) (fun j ↦ (hlaw' n j).aemeasurable) (hindep' n) (hμ' n) u
    have hLHS : charFun (μ' n : Measure E) u =
        Complex.exp (↑(k n : ℕ) * ∫ x, F x ∂(q n)) := by
      calc
        charFun (μ' n : Measure E) u = ∏ j : Fin (k n), charFun (Pc.map (ξ' n j)) u := hprod
        _ = ∏ j : Fin (k n), charFun ((q n).compoundPoisson) u := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [(hlaw' n j).map_eq]
        _ = (charFun ((q n).compoundPoisson) u) ^ (k n) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (Complex.exp (∫ x, F x ∂(q n))) ^ (k n) := by
              rw [Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson (q n) u]
        _ = Complex.exp (↑(k n : ℕ) * ∫ x, F x ∂(q n)) := by
              exact (Complex.exp_nat_mul (∫ x, F x ∂(q n)) (k n)).symm
    have hRHS : charFun ((Pn n).map (Y n 1)) u =
        Complex.exp (∫ x, F x ∂((k n : ℝ≥0) • q n)) := by
      have hmap : (Pn n).map (Y n 1) = ((k n : ℝ≥0) • q n).compoundPoisson := by
        simpa [Y, q] using (hYcp n).hasLaw_one.map_eq
      rw [hmap]
      exact Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson ((k n : ℝ≥0) • q n) u
    have hsmul : (∫ x, F x ∂((k n : ℝ≥0) • q n)) =
        (↑(k n : ℕ) * ∫ x, F x ∂(q n)) := by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
      norm_cast
    rw [hLHS, hRHS, hsmul]
  have hμ'_eq (n : ℕ) : (μ' n : Measure E) = (Pn n).map (Y n 1) :=
    Measure.ext_of_charFun (funext (hchar n))
  have hY1_meas : ∀ n, AEMeasurable (fun ω ↦ Y n 1 ω) (Pn n) := by
    intro n
    have hg : Measurable (fun f : ℝ≥0 → E ↦ f 1) :=
      measurable_pi_apply (X := fun _ : ℝ≥0 ↦ E) 1
    have h : AEMeasurable ((fun f : ℝ≥0 → E ↦ f 1) ∘
        (fun (ω : Ωn n) (t : ℝ≥0) ↦ Y n t ω)) (Pn n) :=
      hg.comp_aemeasurable (hYm n)
    simpa [Function.comp_def, Y, mul_one] using h
  have hX1_meas : AEMeasurable (X 1) P :=
    (Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hX).2 1
  have hlimY : TendstoInDistribution (fun n ↦ Y n 1) atTop (X 1) Pn P := by
    refine ⟨hY1_meas, hX1_meas, ?_⟩
    have hfun : (fun n ↦ (⟨(Pn n).map (fun ω ↦ Y n 1 ω), inferInstance⟩ : ProbabilityMeasure E)) = μ' := by
      funext n
      exact (Subtype.ext (hμ'_eq n)).symm
    have hlim_sub : (⟨P.map (X 1), inferInstance⟩ : ProbabilityMeasure E) = μ0 :=
      Subtype.ext rfl
    rw [hfun, hlim_sub]
    exact hμ'_tendsto
  have hYlevy : ∀ n, IsLevyProcess (Y n) (Pn n) :=
    fun n ↦ (hYcp n).toIsLevyProcess
  have hYm_path : ∀ n, AEMeasurable (fun ω t ↦ Y n t ω) (Pn n) :=
    fun n ↦ hYm n
  obtain ⟨Ω', m', P', π, W, hP', hπ, hsurj, hWident, hWcad, hWconv⟩ :=
    FullCoupling.exists_tendstoInMeasure_runningSup_of_isLevyProcess hX hcadlag hYlevy hYm_path hlimY
  refine ⟨Ω', m', P', π, W, hP', hπ, hsurj, ?_, hWcad, hWconv⟩
  intro n
  simpa [Y] using hWident n

end Kallenberg.Internal.LevyProcesses
