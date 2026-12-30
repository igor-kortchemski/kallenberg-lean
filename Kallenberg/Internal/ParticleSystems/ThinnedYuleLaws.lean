/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsPopulations
import Kallenberg.Internal.PointProcesses.PointMeasure
-- `import all` for the private `restr`, `ae_finite`, `map_cond` and `yule`
import all Kallenberg.Internal.ParticleSystems.AncestralPaths

/-! # Auxiliary results: The ancestral law of one tree without conditioning

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BranchingPopulations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess

namespace Kallenberg.Internal.ParticleSystems

/-! ### Measurability in the starting point -/

/-- For the variables of a Brownian Yule tree, the law `x₀ ↦ thinnedYuleLaw t e W P x₀` is
measurable in the starting point. -/
theorem ThinnedYuleLaws.measurable_thinnedYuleLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {e : List Bool → Ω → ℝ} {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W P) (t : ℝ≥0) :
    Measurable fun x₀ : EuclideanSpace ℝ (Fin d) => thinnedYuleLaw t e W P x₀ := by
  classical
  have hP : IsProbabilityMeasure P := hY.iIndepFun_clock.isProbabilityMeasure
  let efun : Ω → (List Bool → ℝ) := fun ω u => e u ω
  let w : Ω → (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := fun ω u =>
    ⟨fun r => W u r ω, hY.isBrownianMotionFamily.continuous u ω⟩
  let T : Ω → Tree := fun ω u => (timeChangedLife (ancestralRate t) (efun ω) u, true)
  have hefun : Measurable efun := measurable_pi_iff.2 hY.measurable_clock
  have hw : Measurable w := by
    refine measurable_pi_iff.2 fun u => ?_
    exact ContinuousMap.measurable_iff_eval.2 fun r => hY.isBrownianMotionFamily.measurable u r
  have hT : Measurable T := by
    refine measurable_pi_iff.2 fun u => ?_
    have hcomp : Measurable fun ω : Ω => (t, efun ω) := measurable_const.prodMk hefun
    exact ((ClockChange.joint u).comp hcomp).prodMk measurable_const
  have hmap : Measurable fun x : EuclideanSpace ℝ (Fin d) =>
      P.map (fun ω (s : Set.Iic t) =>
        branchingTree x (fun u ω => timeChangedLife (ancestralRate t) (fun v => e v ω) u)
          (fun _ _ => true) W s ω) := by
    let G : EuclideanSpace ℝ (Fin d) × Ω → (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) :=
      fun p s => LabelPositions.X p.1 (s : ℝ≥0) (T p.2, w p.2)
    have hG : Measurable G := by
      refine measurable_pi_iff.2 fun s => ?_
      have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω =>
          (p.1, (s : ℝ≥0), (T p.2, w p.2)) :=
        measurable_fst.prodMk (measurable_const.prodMk
          ((hT.comp measurable_snd).prodMk (hw.comp measurable_snd)))
      convert (LabelPositions.measurable_branchingTree (d := d)).comp hm using 1
      funext p
      rfl
    have hcomp := (Measure.measurable_map G hG).comp
      (Measurable.map_prodMk_left (α := EuclideanSpace ℝ (Fin d)) (ν := P))
    convert hcomp using 1
    funext x
    rw [Function.comp_apply, Measure.map_map hG measurable_prodMk_left]
    rfl
  have hconst : Measurable fun _ : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) •
        Measure.dirac (0 : Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) := measurable_const
  have hsmul := (Kallenberg.Internal.PointProcesses.measurable_smul_measure (ENNReal.ofReal (splittingSurvivalProb t : ℝ))).comp hmap
  have hsum : Measurable fun x₀ : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) •
        Measure.dirac (0 : Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) +
      ENNReal.ofReal (splittingSurvivalProb t : ℝ) •
        P.map (fun ω (s : Set.Iic t) =>
          branchingTree x₀ (fun u ω => timeChangedLife (ancestralRate t) (fun v => e v ω) u)
            (fun _ _ => true) W s ω) := by
    exact hconst.add hsmul
  simpa only [thinnedYuleLaw] using hsum

/-! ### The law of the ancestral tree without conditioning -/

/-- Check of `thinnedYuleLaw`: for the variables of a Brownian Yule tree it is a probability
measure, and it does not depend on the choice of these variables. -/
theorem isProbabilityMeasure_thinnedYuleLaw {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {d : ℕ}
    {e : List Bool → Ω → ℝ} {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {e' : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W P) (hY' : IsBrownianYule e' W' P') (t : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (thinnedYuleLaw t e W P x₀) ∧
      thinnedYuleLaw t e W P x₀ = thinnedYuleLaw t e' W' P' x₀ := by
  have hP : IsProbabilityMeasure P := hY.iIndepFun_clock.isProbabilityMeasure
  refine ⟨?_, ?_⟩
  · unfold thinnedYuleLaw
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (splittingSurvivalProb t).2.2) (splittingSurvivalProb t).2.1]
    simp
  · unfold thinnedYuleLaw
    congr 1
    rw [(AncestralPaths.yule hY x₀ t).2, (AncestralPaths.yule hY' x₀ t).2]

/-- [kallenberg2021], Corollary 13.17 (iii), for one root and without conditioning: for fixed `t`,
the ancestral process `ζ_s^t`, `s ∈ [0, t]`, of the tree started from one particle at `x₀` is with
probability `1 - p_t` the process without particles, and with probability `p_t = (1 + t)⁻¹` a
Brownian Yule tree with rate function `s ↦ (1 + t - s)⁻¹`, started from one particle at `x₀`. The
law is that of the whole process, on the product space. -/
theorem hasLaw_ancestralTree_thinnedYuleLaw {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {d : ℕ}
    {L : List Bool → Ω → ℝ} {D : List Bool → Ω → Bool}
    {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {e : List Bool → Ω' → ℝ}
    {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hT : IsBrownianBranching L D W P) (hY : IsBrownianYule e W' P')
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    HasLaw (fun ω (s : Set.Iic t) ↦ ancestralTree x₀ L D W t s ω)
      (thinnedYuleLaw t e W' P' x₀) P := by
  classical
  have hP : IsProbabilityMeasure P := hT.isCriticalSplitting.iIndepFun_life.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d)
  let F := Tree × (List Bool → C(ℝ≥0, E))
  let f : Ω → (Set.Iic t → Measure E) := fun ω s => ancestralTree x₀ L D W t s ω
  let S : Set Ω := {ω | 0 < population L D t ω}
  let Sv : Set F := {z | (aliveAt (treeLife z.1) (treeSplit z.1) t).Nonempty}
  let T' : Set Ω := BrownianCuts.cfg hT ⁻¹' Sv
  let L' : Measure (Set.Iic t → Measure E) :=
    (TimedBirths.trajectoryLaw t 0 x₀).map (AncestralPaths.restr t)
  have hf : Measurable f := by
    refine measurable_pi_iff.2 fun s => ?_
    have hcfg : Measurable (BrownianCuts.cfg hT) := (BrownianCuts.law hT).1
    have hm : Measurable fun ω : Ω => (x₀, t, (s : ℝ≥0), BrownianCuts.cfg hT ω) :=
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk hcfg))
    have hcomp := (LabelPositions.measurable_ancestralTree (d := d)).comp hm
    convert hcomp using 1
    funext ω
    rfl
  have hSv : MeasurableSet Sv := by
    have h : Sv = ⋃ u : List Bool, {z : F | u ∈ aliveAt (treeLife z.1) (treeSplit z.1) t} := by
      ext z
      simp [Sv, Set.Nonempty]
    rw [h]
    exact MeasurableSet.iUnion fun u =>
      (LabelPositions.member u).preimage (measurable_const.prodMk measurable_fst)
  have hT'_meas : MeasurableSet T' := hSv.preimage (BrownianCuts.law hT).1
  have hS_eq : S =ᵐ[P] T' := by
    filter_upwards [AncestralPaths.ae_finite hT] with ω hω
    refine propext ?_
    change 0 < (aliveAt (fun u => L u ω) (fun u => D u ω) t).ncard ↔
      (aliveAt (treeLife (BrownianCuts.cfg hT ω).1) (treeSplit (BrownianCuts.cfg hT ω).1) t).Nonempty
    rw [Set.ncard_pos (hω t)]
    rfl
  have hfin_all : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite := by
    filter_upwards [ae_finite_born] with T hT t
    exact aliveAt_finite hT t
  have hfin_prod : ∀ᵐ z ∂BrownianCuts.H d,
      (aliveAt (treeLife z.1) (treeSplit z.1) t).Finite :=
    Measure.quasiMeasurePreserving_fst.ae (hfin_all.mono fun T hT => hT t)
  have hEqSv : Sv =ᵐ[BrownianCuts.H d] Prod.fst ⁻¹' {T : Tree | 0 < treePop T t} := by
    filter_upwards [hfin_prod] with z hz
    refine propext ?_
    change (aliveAt (treeLife z.1) (treeSplit z.1) t).Nonempty ↔ 0 < treePop z.1 t
    rw [treePop, Set.ncard_pos hz]
  have hPT' : P T' = ENNReal.ofReal (splittingSurvivalProb t : ℝ) := by
    have hm := (BrownianCuts.law hT).1
    have hl := (BrownianCuts.law hT).2
    change P (BrownianCuts.cfg hT ⁻¹' Sv) = _
    rw [← Measure.map_apply hm hSv, hl]
    rw [measure_congr hEqSv]
    have hpre : Prod.fst ⁻¹' ({T : Tree | 0 < treePop T t} : Set Tree) =
        {T : Tree | 0 < treePop T t} ×ˢ
          (Set.univ : Set (List Bool → C(ℝ≥0, E))) := by
      ext z
      simp
    rw [hpre]
    change (treeLaw.prod (Measure.infinitePi fun _ : List Bool => MotionInputs.β d))
      ({T : Tree | 0 < treePop T t} ×ˢ Set.univ) = _
    have hβ : IsProbabilityMeasure (MotionInputs.β d) := (MotionInputs.brown d).1
    have hUniv : (Measure.infinitePi fun _ : List Bool => MotionInputs.β d) Set.univ = 1 := by
      have : IsProbabilityMeasure (MotionInputs.β d) := hβ
      exact measure_univ
    rw [Measure.prod_prod, hUniv, mul_one]
    simpa [splittingSurvivalProb] using treeLaw_treePop_pos hfin_all t
  have hSMass : P S = P T' := measure_congr hS_eq
  have hp_pos : 0 < (splittingSurvivalProb t : ℝ) := by
    change 0 < (1 + (t : ℝ))⁻¹
    positivity
  have hPS0 : P S ≠ 0 := by
    rw [hSMass, hPT']
    exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hPStop : P S ≠ ∞ := by
    rw [hSMass, hPT']
    exact ENNReal.ofReal_ne_top
  have hrestrict : P.restrict S = (P S) • P[|S] := by
    rw [ProbabilityTheory.cond, smul_smul, mul_comm (P S) _,
      ENNReal.inv_mul_cancel hPS0 hPStop, one_smul]
  have hcond := AncestralPaths.map_cond hT x₀ t
  have hT'map : (P.restrict T').map f = (P T') • L' := by
    calc
      (P.restrict T').map f = (P.restrict S).map f := by
        rw [Measure.restrict_congr_set hS_eq]
      _ = ((P S) • P[|S]).map f := by rw [hrestrict]
      _ = (P S) • (P[|S]).map f := Measure.map_smul (P S) hf.aemeasurable
      _ = (P S) • L' := by
        rw [show (P[|S]).map f = L' from by simpa [S, f, L'] using hcond]
      _ = (P T') • L' := by rw [hSMass]
  have hpop_zero : ∀ ω ∈ T'ᶜ, population L D t ω = 0 := by
    intro ω hω
    have hnot : BrownianCuts.cfg hT ω ∉ Sv := by
      simpa [T'] using hω
    have hnot' : ¬ (aliveAt (treeLife (BrownianCuts.cfg hT ω).1)
        (treeSplit (BrownianCuts.cfg hT ω).1) t).Nonempty := hnot
    have hEq : aliveAt (treeLife (BrownianCuts.cfg hT ω).1)
        (treeSplit (BrownianCuts.cfg hT ω).1) t =
        aliveAt (fun u => L u ω) (fun u => D u ω) t := rfl
    rw [hEq] at hnot'
    rw [population, Set.not_nonempty_iff_eq_empty.mp hnot', Set.ncard_empty]
  have hf_zero_ae : f =ᵐ[P.restrict (T'ᶜ)] fun _ => (0 : Set.Iic t → Measure E) := by
    have hzero_all := (identDistrib_ancestralTree_yule hT x₀ t hY).2
    show ∀ᵐ ω ∂P.restrict (T'ᶜ), f ω = 0
    rw [ae_restrict_iff' hT'_meas.compl]
    filter_upwards [hzero_all] with ω hω hT'ω
    funext s
    exact hω (hpop_zero ω hT'ω) (s : ℝ≥0) s.2
  have hzero_map : (P.restrict (T'ᶜ)).map f = (P T'ᶜ) • Measure.dirac 0 := by
    calc
      (P.restrict (T'ᶜ)).map f =
          (P.restrict (T'ᶜ)).map (fun _ => (0 : Set.Iic t → Measure E)) :=
        Measure.map_congr hf_zero_ae
      _ = (P.restrict (T'ᶜ) Set.univ) • Measure.dirac 0 := Measure.map_const _ _
      _ = (P T'ᶜ) • Measure.dirac 0 := by rw [Measure.restrict_apply_univ]
  have hT'compl : P T'ᶜ = ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) := by
    rw [prob_compl_eq_one_sub hT'_meas, hPT', ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (splittingSurvivalProb t).2.1]
  have hylaw : P'.map (fun ω (s : Set.Iic t) =>
      branchingTree x₀ (fun u ω => timeChangedLife (ancestralRate t) (fun v => e v ω) u)
        (fun _ _ => true) W' s ω) = L' :=
    (AncestralPaths.yule hY x₀ t).2
  have hmap_eq : P.map f = thinnedYuleLaw t e W' P' x₀ := by
    calc
      P.map f = (P.restrict T' + P.restrict (T'ᶜ)).map f :=
        congrArg (fun μ : Measure Ω => μ.map f)
          (Measure.restrict_add_restrict_compl hT'_meas).symm
      _ = (P.restrict T').map f + (P.restrict (T'ᶜ)).map f := Measure.map_add _ _ hf
      _ = (P T') • L' + (P T'ᶜ) • Measure.dirac 0 := by rw [hT'map, hzero_map]
      _ = ENNReal.ofReal (splittingSurvivalProb t : ℝ) • L' +
            ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) •
              Measure.dirac (0 : Set.Iic t → Measure E) := by rw [hPT', hT'compl]
      _ = ENNReal.ofReal (1 - (splittingSurvivalProb t : ℝ)) •
              Measure.dirac (0 : Set.Iic t → Measure E) +
            ENNReal.ofReal (splittingSurvivalProb t : ℝ) • L' := by rw [add_comm]
      _ = thinnedYuleLaw t e W' P' x₀ := by
        unfold thinnedYuleLaw
        rw [hylaw]
  exact ⟨hf.aemeasurable, hmap_eq⟩

end Kallenberg.Internal.ParticleSystems
