/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.Renewal.LadderWalk
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.Shift
public import Kallenberg.Internal.Renewal.StationaryDelay
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.Internal.Renewal.LadderHeights
public import Kallenberg.Internal.Renewal.StationaryOccupation
public import Kallenberg.RandomWalk.Recurrence
public import Kallenberg.RandomWalk.RecurrenceCriteria
public import Kallenberg.RandomWalk.LadderTimes
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results ([kallenberg2021], 12.22)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false
set_option linter.style.longFile 0
set_option linter.style.haveILetI false

universe u

namespace Kallenberg.Internal.Renewal

/-! ### Overshoot of a stationary nonnegative walk -/

/-- For a walk with the stationary ladder delay, the overshoot at every level `t ≥ 0` has the
stationary ladder delay law. -/
private theorem overshoot_law_of_ladderDelay {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hZm : ∀ n, Measurable (Z n))
    (hZ : IsRandomWalkFrom Z μ μ.ladderHeightLaw.equilibriumDelay P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) (t : ℝ≥0) :
    P.map (fun ω => overshoot (fun n => Z n ω) (t : ℝ)) =
      μ.ladderHeightLaw.equilibriumDelay := by
  classical
  haveI : IsProbabilityMeasure μ := hZ.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨hlamprob, hlamIic, hlampos, hlamfin, hνprob, hνIio⟩ :=
    ladderHeightLaw_spec hint hpos
  let lam : Measure ℝ := μ.ladderHeightLaw
  let ν : Measure ℝ := lam.equilibriumDelay
  haveI : IsProbabilityMeasure lam := hlamprob
  have hlam0 : lam (Set.Iio 0) = 0 :=
    measure_mono_null (fun x hx => le_of_lt hx) hlamIic
  have hlamae : 0 ≤ᵐ[lam] (fun x : ℝ => x) := ae_nonneg_of_measure_Iio_eq_zero hlam0
  have hfm : AEStronglyMeasurable (fun x : ℝ => x) lam := measurable_id.aestronglyMeasurable
  have hlam_int : Integrable (fun x : ℝ => x) lam := by
    exact (lintegral_ofReal_ne_top_iff_integrable hfm hlamae).mp hlamfin.ne
  have hlam_mean : ∫ x, x ∂lam = (∫⁻ x, ENNReal.ofReal x ∂lam).toReal :=
    integral_eq_lintegral_of_nonneg_ae hlamae hfm
  have hlam_pos_real : 0 < ∫ x, x ∂lam := by
    rw [hlam_mean]
    exact ENNReal.toReal_pos hlampos.ne' hlamfin.ne
  let S : ℕ → Ω → ℝ := fun n ω => Z n ω - Z 0 ω
  have hSm : ∀ n, Measurable (S n) := fun n => (hZm n).sub (hZm 0)
  have hS0 : ∀ ω, S 0 ω = 0 := by intro ω; simp [S]
  have hSstep_eq : ∀ k, (fun ω => S (k + 1) ω - S k ω) =ᵐ[P]
      (fun ω => Z (k + 1) ω - Z 0 ω - (Z k ω - Z 0 ω)) := by
    intro k
    filter_upwards with ω
    simp [S]
  have hSstep_dist : ∀ k, IdentDistrib (fun ω => S (k + 1) ω - S k ω)
      (fun ω => S 1 ω - S 0 ω) P P := by
    intro k
    have h1 : IdentDistrib (fun ω => S (k + 1) ω - S k ω)
        (fun ω => Z (k + 1) ω - Z 0 ω - (Z k ω - Z 0 ω)) P P :=
      IdentDistrib.of_ae_eq ((hSm (k + 1)).sub (hSm k)).aemeasurable (hSstep_eq k)
    have h2 : IdentDistrib (fun ω => Z (k + 1) ω - Z 0 ω - (Z k ω - Z 0 ω))
        (fun ω => Z 1 ω - Z 0 ω - (Z 0 ω - Z 0 ω)) P P :=
      hZ.isRandomWalk_sub.identDistrib_step k
    have h3 : IdentDistrib (fun ω => Z 1 ω - Z 0 ω - (Z 0 ω - Z 0 ω))
        (fun ω => S 1 ω - S 0 ω) P P :=
      IdentDistrib.of_ae_eq h2.aemeasurable_snd (hSstep_eq 0).symm
    exact h1.trans (h2.trans h3)
  have hSrw : IsRandomWalk S P := by
    refine ⟨Eventually.of_forall hS0, ?_, hSstep_dist⟩
    refine hZ.isRandomWalk_sub.iIndepFun_step.congr ?_
    intro k
    exact (hSstep_eq k).symm
  have hSstep : HasLaw (S 1) μ P := by
    refine hZ.hasLaw_step.congr ?_
    filter_upwards with ω
    simp [S]
  have hSfrom : IsRandomWalkFrom S μ (Measure.dirac 0) P := by
    have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := S) (P := P)).1 hSrw
    simpa [hSstep.map_eq] using h
  have hStend : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop atTop :=
    ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hSfrom hint hpos
  let H : ℕ → Ω → ℝ := strictAscHeight S
  let Y : ℕ → Ω → ℝ := fun n ω => Z 0 ω + H n ω
  have hY : IsRandomWalkFrom Y lam ν P :=
    isRandomWalkFrom_add_strictAscHeight hZm hZ
  have hdelay_eq : lam.ladderHeightLaw.equilibriumDelay = lam.equilibriumDelay :=
    equilibriumDelay_ladderHeightLaw hlam0
  have hY' : IsRandomWalkFrom Y lam lam.ladderHeightLaw.equilibriumDelay P := by
    simpa [ν, hdelay_eq] using hY
  have hYst : IsStationaryOnHalfLine (occupationMeasure Y) P :=
    (isStationaryOnHalfLine_occupationMeasure hY' hlam_int hlam_pos_real).1
  haveI : IsProbabilityMeasure μ.ladderHeightLaw := hlamprob
  have hYlaw : P.map (fun ω => overshoot (fun n => Y n ω) (t : ℝ)) = ν :=
    map_overshoot_eq_of_isStationaryOnHalfLine hY hlam0 hνIio hlampos hYst t
  have hZeqY : ∀ᵐ ω ∂P,
      overshoot (fun n => Z n ω) (t : ℝ) = overshoot (fun n => Y n ω) (t : ℝ) := by
    have h := ae_overshoot_add_eq_overshoot_add_strictAscHeight (S := S) (μ := μ) hSm hS0 hSfrom hStend (fun ω => Z 0 ω)
    filter_upwards [h t] with ω hω
    have hZform : (fun n => Z n ω) = fun n => Z 0 ω + S n ω := by
      funext n
      simp [S]
    simpa [Y, H, hZform] using hω
  calc
    P.map (fun ω => overshoot (fun n => Z n ω) (t : ℝ))
        = P.map (fun ω => overshoot (fun n => Y n ω) (t : ℝ)) := by
          exact Measure.map_congr hZeqY
    _ = ν := hYlaw
    _ = μ.ladderHeightLaw.equilibriumDelay := rfl

/-! ### Maximum principle for the overshoot -/

/-- Shifting the walk by a constant shifts the level of the overshoot by the same constant. -/
private lemma overshoot_add_shift (x t : ℝ) (s : ℕ → ℝ) :
    overshoot (fun n ↦ x + s n) t = overshoot s (t - x) := by
  unfold overshoot
  have hset : {n : ℕ | t ≤ x + s n} = {n : ℕ | t - x ≤ s n} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hset]
  ring

/-- For a strictly positive level, the first entrance of a walk starting at `0` is that of the
walk shifted by one step. -/
private lemma overshoot_succ {s : ℕ → ℝ} {t : ℝ} (hs0 : s 0 = 0) (ht : 0 < t)
    (h : ∃ n, t ≤ s n) :
    overshoot s t = overshoot (fun n ↦ s (n + 1)) t := by
  have hne : {n : ℕ | t ≤ s n}.Nonempty := h
  have hκmem : sInf {n : ℕ | t ≤ s n} ∈ {n : ℕ | t ≤ s n} := Nat.sInf_mem hne
  have hκpos : 0 < sInf {n : ℕ | t ≤ s n} := by
    by_contra hle
    have h0 : sInf {n : ℕ | t ≤ s n} = 0 := by omega
    rw [h0] at hκmem
    have hle' : t ≤ s 0 := hκmem
    rw [hs0] at hle'
    linarith
  set κ := sInf {n : ℕ | t ≤ s n}
  have hshift : sInf {n : ℕ | t ≤ s (n + 1)} = κ - 1 := by
    have hmem0 : κ - 1 ∈ {n : ℕ | t ≤ s (n + 1)} := by
      have hκ : (κ - 1) + 1 = κ := Nat.sub_add_cancel hκpos
      show t ≤ s (κ - 1 + 1)
      rw [hκ]
      exact hκmem
    have hS'ne : ({n : ℕ | t ≤ s (n + 1)}).Nonempty := ⟨κ - 1, hmem0⟩
    apply le_antisymm
    · exact Nat.sInf_le hmem0
    · by_contra hlt
      have hmem' : sInf {n : ℕ | t ≤ s (n + 1)} ∈ {n : ℕ | t ≤ s (n + 1)} :=
        Nat.sInf_mem hS'ne
      have hmemS : sInf {n : ℕ | t ≤ s (n + 1)} + 1 ∈ {n : ℕ | t ≤ s n} := hmem'
      have := Nat.sInf_le hmemS
      omega
  unfold overshoot
  have hκeq : sInf {n : ℕ | t ≤ s (n + 1)} + 1 = κ := by
    rw [hshift]
    omega
  simp only [hκeq, κ]

/-- Above its current overshoot, the first entrance occurs at the same index. -/
private lemma overshoot_add_of_le_overshoot {s : ℕ → ℝ} {t u : ℝ} (hu : 0 ≤ u)
    (h : ∃ n, t ≤ s n) (hle : u ≤ overshoot s t) :
    overshoot s (t + u) = overshoot s t - u := by
  have hne : {n : ℕ | t ≤ s n}.Nonempty := h
  set κ := sInf {n : ℕ | t ≤ s n}
  have hκmem : t ≤ s κ := Nat.sInf_mem hne
  have hmin : ∀ j < κ, s j < t := fun j hj =>
    not_le.mp (Nat.notMem_of_lt_sInf hj)
  have hmem0 : κ ∈ {n : ℕ | t + u ≤ s n} := by
    unfold overshoot at hle
    show t + u ≤ s κ
    linarith
  have hne' : ({n : ℕ | t + u ≤ s n}).Nonempty := ⟨κ, hmem0⟩
  have hκ' : sInf {n : ℕ | t + u ≤ s n} = κ := by
    apply le_antisymm
    · exact Nat.sInf_le hmem0
    · by_contra hlt
      have hmem : sInf {n : ℕ | t + u ≤ s n} ∈ {n : ℕ | t + u ≤ s n} :=
        Nat.sInf_mem hne'
      have hsm : s (sInf {n : ℕ | t + u ≤ s n}) < t := hmin _ (by omega)
      have := hmem
      simp only [Set.mem_ofPred_eq] at this
      linarith
  unfold overshoot
  rw [hκ']
  ring

/-- The overshoot is jointly measurable in the walk and the level. -/
private lemma measurable_overshoot_joint :
    Measurable (fun p : ℝ × (ℕ → ℝ) => overshoot p.2 p.1) := by
  let κ : ℝ × (ℕ → ℝ) → ℕ := fun p => sInf {n : ℕ | p.1 ≤ p.2 n}
  have hmemN : ∀ p : ℝ × (ℕ → ℝ), κ p = sInf {n : ℕ | p.1 ≤ p.2 n} := fun _ => rfl
  have hκ : Measurable κ := by
    apply measurable_to_countable'
    intro N
    have hset : κ ⁻¹' {N} =
        (if N = 0 then
          ({p : ℝ × (ℕ → ℝ) | p.1 ≤ p.2 0} ∪ ⋂ n : ℕ, {p : ℝ × (ℕ → ℝ) | p.2 n < p.1})
        else
          ({p : ℝ × (ℕ → ℝ) | p.1 ≤ p.2 N} ∩ ⋂ j ∈ Finset.range N, {p | p.2 j < p.1})) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hN0 : N = 0
      · subst hN0
        simp only [↓reduceIte, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h
          by_cases hS : ({n : ℕ | p.1 ≤ p.2 n}).Nonempty
          · left
            have hmem := Nat.sInf_mem hS
            have hzero : sInf {n : ℕ | p.1 ≤ p.2 n} = 0 := by
              have hh : κ p = 0 := h
              simpa [κ] using hh
            have hmem' : p.1 ≤ p.2 (sInf {n : ℕ | p.1 ≤ p.2 n}) := hmem
            rw [hzero] at hmem'
            exact hmem'
          · right
            intro n
            exact not_le.mp (fun hn => hS ⟨n, hn⟩)
        · rintro (h0 | hlt)
          · have hne : ({n : ℕ | p.1 ≤ p.2 n}).Nonempty := ⟨0, h0⟩
            have hle : sInf {n : ℕ | p.1 ≤ p.2 n} ≤ 0 := Nat.sInf_le h0
            have hzero : sInf {n : ℕ | p.1 ≤ p.2 n} = 0 := le_antisymm hle (Nat.zero_le _)
            simp [κ, hzero]
          · have hemp : {n : ℕ | p.1 ≤ p.2 n} = ∅ := by
              ext n
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              exact not_le.mpr (hlt n)
            simp [κ, hemp]
      · simp only [hN0, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter,
          Finset.mem_range]
        constructor
        · intro h
          by_cases hS : ({n : ℕ | p.1 ≤ p.2 n}).Nonempty
          · have hmem := Nat.sInf_mem hS
            refine ⟨by simpa [κ, h] using hmem, fun j hj => ?_⟩
            have hj' : j < κ p := by rw [h]; exact hj
            have hnot : j ∉ {n : ℕ | p.1 ≤ p.2 n} := Nat.notMem_of_lt_sInf hj'
            exact not_le.mp hnot
          · exfalso
            have hemp : {n : ℕ | p.1 ≤ p.2 n} = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
            have : N = 0 := by rw [← h]; simp [κ, hemp]
            exact hN0 this
        · rintro ⟨hN, hlt⟩
          have hne : ({n : ℕ | p.1 ≤ p.2 n}).Nonempty := ⟨N, hN⟩
          have hle : sInf {n : ℕ | p.1 ≤ p.2 n} ≤ N :=
            Nat.sInf_le (show N ∈ {n : ℕ | p.1 ≤ p.2 n} from hN)
          have hge : ¬ sInf {n : ℕ | p.1 ≤ p.2 n} < N := by
            intro hlt'
            have hmemS := Nat.sInf_mem hne
            exact not_le.mpr (hlt (sInf {n : ℕ | p.1 ≤ p.2 n}) hlt') hmemS
          have heq : sInf {n : ℕ | p.1 ≤ p.2 n} = N := le_antisymm hle (not_lt.mp hge)
          simp [κ, heq]
    rw [hset]
    by_cases hN0 : N = 0
    · simp only [hN0, ↓reduceIte]
      refine MeasurableSet.union ?_ ?_
      · exact measurableSet_le measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
      · exact MeasurableSet.iInter fun n =>
          measurableSet_lt ((measurable_pi_apply n).comp measurable_snd) measurable_fst
    · simp only [hN0, ↓reduceIte]
      refine MeasurableSet.inter
        (measurableSet_le measurable_fst ((measurable_pi_apply N).comp measurable_snd)) ?_
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun j _ => ?_
      exact measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst
  have hval : Measurable (fun p : ℝ × (ℕ → ℝ) => p.2 (κ p)) := by
    intro B hB
    have hpre : (fun p : ℝ × (ℕ → ℝ) => p.2 (κ p)) ⁻¹' B =
        ⋃ N : ℕ, ({p | κ p = N} ∩ (fun p : ℝ × (ℕ → ℝ) => p.2 N) ⁻¹' B) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨κ p, rfl, h⟩
      · rintro ⟨N, hN, hB'⟩
        rw [hN]
        exact hB'
    rw [hpre]
    exact MeasurableSet.iUnion fun N =>
      (hκ (measurableSet_singleton N)).inter
        (((measurable_pi_apply N).comp measurable_snd) hB)
  have hfun : (fun p : ℝ × (ℕ → ℝ) => overshoot p.2 p.1) =
      fun p => p.2 (κ p) - p.1 := rfl
  rw [hfun]
  exact hval.sub measurable_fst

/-- The overshoot at a fixed level is measurable in the walk. -/
private lemma measurable_overshoot_fun (t : ℝ) :
    Measurable (fun x : ℕ → ℝ => overshoot x t) := by
  have h : Measurable (fun x : ℕ → ℝ => ((t, x) : ℝ × (ℕ → ℝ))) :=
    measurable_const.prodMk measurable_id
  exact measurable_overshoot_joint.comp h

/-- For an almost everywhere measurable walk, the overshoot at a fixed level is almost everywhere
measurable. -/
private lemma aemeasurable_overshoot_of_aemeasurable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) (t : ℝ) :
    AEMeasurable (fun ω => overshoot (fun n => X n ω) t) P := by
  classical
  let X' : ℕ → Ω → ℝ := fun n => (hX n).mk (X n)
  have hX'm : ∀ n, Measurable (X' n) := fun n => (hX n).measurable_mk
  have hX'_ae : ∀ᵐ ω ∂P, ∀ n, X' n ω = X n ω :=
    (ae_all_iff).mpr fun n => (hX n).ae_eq_mk.symm
  have hmeas : Measurable (fun ω => overshoot (fun n => X' n ω) t) :=
    (measurable_overshoot_fun t).comp (measurable_pi_iff.mpr hX'm)
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hX'_ae] with ω hω
  simp only [hω]

/-! ### The canonical walk on the space of steps -/

/-- The partial-sum walk on the space of steps is a random walk from `0` with step law `μ`. -/
private lemma isRandomWalkFrom_nodePathWalk (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsRandomWalkFrom (fun (n : ℕ) (w : ℕ → ℝ) => nodePathWalk n w) μ (Measure.dirac 0)
      (nodeStepLaw μ) := by
  have h0 : HasLaw (fun _ : ℕ → ℝ => (0 : ℝ)) (Measure.dirac 0) (nodeStepLaw μ) := by
    refine ⟨measurable_const.aemeasurable, ?_⟩
    rw [Measure.map_const]
    simp
  have hX0 : HasLaw (fun w : ℕ → ℝ => nodePathWalk 0 w) (Measure.dirac 0) (nodeStepLaw μ) :=
    h0.congr (Eventually.of_forall fun w => by simp [nodePathWalk])
  have hconst : IndepFun (fun w : ℕ → ℝ => nodePathWalk 0 w) (fun w k => w k) (nodeStepLaw μ) := by
    have hc : IndepFun (fun _ : ℕ → ℝ => (0 : ℝ)) (fun w k => w k) (nodeStepLaw μ) :=
      indepFun_const_left 0 _
    refine hc.congr ?_ (EventuallyEq.refl _ _)
    filter_upwards with w
    simp [nodePathWalk]
  refine (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ)).2
    ⟨hX0, fun k w => w k, iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id), fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).hasLaw,
      hconst, ?_⟩
  filter_upwards with w n
  simp [nodePathWalk]

/-- Two random walks from `0` with the same step law have the same path law. -/
private lemma identDistrib_nodePathWalk_of_isRandomWalkFrom_dirac
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hY : IsRandomWalkFrom Y μ (Measure.dirac 0) P) :
    IdentDistrib (fun ω n => Y n ω) (fun (w : ℕ → ℝ) (n : ℕ) => nodePathWalk n w) P
      (nodeStepLaw μ) := by
  obtain ⟨h0, ξ, hξi, hξlaw, _hind, hsum⟩ := (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ)).1 hY
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω = (0 : ℝ) := by
    rw [MeasureTheory.ae_iff]
    have hpre : {ω | ¬ Y 0 ω = 0} = (Y 0) ⁻¹' ({0} : Set ℝ)ᶜ := by
      ext ω
      simp
    rw [hpre, ← Measure.map_apply_of_aemeasurable h0.aemeasurable
      (measurableSet_singleton 0).compl, h0.map_eq]
    simp
  have hYsum : ∀ᵐ ω ∂P, ∀ n, Y n ω = ∑ k ∈ Finset.range n, ξ k ω := by
    filter_upwards [hY0, hsum] with ω hω0 hω n
    rw [hω n, hω0, zero_add]
  have hξdist : ∀ k, IdentDistrib (fun ω => ξ k ω) (fun w : ℕ → ℝ => w k) P (nodeStepLaw μ) :=
    fun k => ⟨(hξlaw k).aemeasurable, ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).hasLaw).aemeasurable,
      (hξlaw k).map_eq.trans ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).hasLaw).map_eq.symm⟩
  have hpi := IdentDistrib.pi hξdist hξi (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
  let pathSum : (ℕ → ℝ) → (ℕ → ℝ) := fun x n => ∑ k ∈ Finset.range n, x k
  have hpathSum : Measurable pathSum :=
    measurable_pi_iff.mpr fun n => Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)
  have hcomp := hpi.comp (u := pathSum) hpathSum
  have hYae : (fun ω n => ∑ k ∈ Finset.range n, ξ k ω) =ᵐ[P] fun ω n => Y n ω := by
    filter_upwards [hYsum] with ω hω
    funext n
    exact (hω n).symm
  refine ⟨hcomp.aemeasurable_fst.congr ?_, hcomp.aemeasurable_snd, ?_⟩
  · simpa [Function.comp_def, pathSum] using hYae
  · calc Measure.map (fun ω n => Y n ω) P
        = Measure.map (fun ω n => ∑ k ∈ Finset.range n, ξ k ω) P :=
          Measure.map_congr hYae.symm
      _ = Measure.map (fun w n => ∑ k ∈ Finset.range n, w k) (nodeStepLaw μ) := by
          simpa [Function.comp_def, pathSum] using hcomp.map_eq
      _ = Measure.map (fun w n => nodePathWalk n w) (nodeStepLaw μ) := rfl

/-- The walk shifted by one step is a random walk with initial and step law `μ`. -/
private lemma isRandomWalkFrom_shifted_nodePathWalk (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsRandomWalkFrom (fun (n : ℕ) (w : ℕ → ℝ) => nodePathWalk (n + 1) w) μ μ
      (nodeStepLaw μ) := by
  have h1 : HasLaw (fun w : ℕ → ℝ => nodePathWalk 1 w) μ (nodeStepLaw μ) := by
    have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).hasLaw
    refine h.congr (Eventually.of_forall fun w => ?_)
    simp [nodePathWalk]
  have htail_i : iIndepFun (fun (k : ℕ) (w : ℕ → ℝ) => w (k + 1)) (nodeStepLaw μ) :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).precomp Nat.succ_injective
  have htail_law : ∀ k, HasLaw (fun w : ℕ → ℝ => w (k + 1)) μ (nodeStepLaw μ) :=
    fun k => (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) (k + 1)).hasLaw
  have htail_indep : IndepFun (fun w : ℕ → ℝ => nodePathWalk 1 w)
      (fun (w : ℕ → ℝ) (k : ℕ) => w (k + 1)) (nodeStepLaw μ) := by
    have hsetind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)).indepFun_set ({0} : Set ℕ) (Set.Ioi 0)
      (by simp) (fun k => measurable_pi_apply k)
    have hg1 : Measurable (fun x : ({0} : Set ℕ) → ℝ => x ⟨0, by simp⟩) :=
      measurable_pi_apply _
    have hg2 : Measurable (fun (x : (Set.Ioi 0 : Set ℕ) → ℝ) (k : ℕ) => x ⟨k + 1, by simp⟩) :=
      measurable_pi_iff.mpr fun k => measurable_pi_apply _
    have hcomp := hsetind.comp hg1 hg2
    refine hcomp.congr ?_ ?_
    · filter_upwards with w
      simp [nodePathWalk]
    · exact EventuallyEq.refl _ _
  refine (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ)).2
    ⟨h1, fun k w => w (k + 1), htail_i, htail_law, htail_indep, ?_⟩
  filter_upwards with w n
  rw [nodePathWalk, nodePathWalk, Finset.sum_range_succ']
  simp [add_comm]

/-- The product walk `(x, w) ↦ x + S w` is a random walk with initial law `ν` and step law `μ`. -/
private lemma isRandomWalkFrom_prodWalk (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsRandomWalkFrom (fun (n : ℕ) (p : ℝ × (ℕ → ℝ)) => p.1 + nodePathWalk n p.2) μ ν
      (ν.prod (nodeStepLaw μ)) := by
  let P : Measure (ℝ × (ℕ → ℝ)) := ν.prod (nodeStepLaw μ)
  have hmap_snd : P.map Prod.snd = nodeStepLaw μ := by
    change (ν.prod (nodeStepLaw μ)).map Prod.snd = nodeStepLaw μ
    rw [Measure.map_snd_prod]
    simp
  have hlaw_coord (k : ℕ) : HasLaw (fun p : ℝ × (ℕ → ℝ) => p.2 k) μ P := by
    refine ⟨((measurable_pi_apply k).comp measurable_snd).aemeasurable, ?_⟩
    have hcomp : (fun p : ℝ × (ℕ → ℝ) => p.2 k) = (fun f : ℕ → ℝ => f k) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply k) measurable_snd, hmap_snd,
      Measure.infinitePi_map_eval]
  have hcoord : iIndepFun (fun (k : ℕ) (p : ℝ × (ℕ → ℝ)) => p.2 k) P := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map₀'
      (X := fun (k : ℕ) (p : ℝ × (ℕ → ℝ)) => p.2 k)
      (fun k => ((measurable_pi_apply k).comp measurable_snd).aemeasurable)).2 ?_
    simp_rw [fun i => (hlaw_coord i).map_eq]
    change Measure.map Prod.snd P = nodeStepLaw μ
    exact hmap_snd
  have h0 : HasLaw (fun p : ℝ × (ℕ → ℝ) => p.1 + nodePathWalk 0 p.2) ν P := by
    have hfst : HasLaw (fun p : ℝ × (ℕ → ℝ) => p.1) ν P := by
      refine ⟨measurable_fst.aemeasurable, ?_⟩
      change (ν.prod (nodeStepLaw μ)).map Prod.fst = ν
      rw [Measure.map_fst_prod]
      simp
    refine hfst.congr (Eventually.of_forall fun p => ?_)
    simp [nodePathWalk]
  have hind : IndepFun (fun p : ℝ × (ℕ → ℝ) => p.1 + nodePathWalk 0 p.2)
      (fun (p : ℝ × (ℕ → ℝ)) (k : ℕ) => p.2 k) P := by
    have hprod : IndepFun (fun p : ℝ × (ℕ → ℝ) => p.1) (fun p : ℝ × (ℕ → ℝ) => p.2) P :=
      indepFun_prod (μ := ν) (ν := nodeStepLaw μ) measurable_id measurable_id
    have hcomp := hprod.comp measurable_id
      (measurable_pi_iff.mpr fun k => measurable_pi_apply k)
    refine hcomp.congr ?_ ?_
    · filter_upwards with p
      simp [nodePathWalk]
    · exact EventuallyEq.refl _ _
  refine (isRandomWalkFrom_iff_exists_iid_sum (E := ℝ)).2
    ⟨h0, fun k p => p.2 k, hcoord, hlaw_coord, hind, ?_⟩
  filter_upwards with p n
  simp [nodePathWalk]

/-! ### The function `overG` and its identities -/

/-- The expected value of a test function at the overshoot of the canonical walk at level `t`. -/
private noncomputable def overG (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ w, f (overshoot (fun n => nodePathWalk n w) t) ∂(nodeStepLaw μ)

/-- `overG` is bounded by the sup norm of the test function. -/
private lemma overG_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hfm : Measurable f)
    {C : ℝ} (hfb : ∀ x, |f x| ≤ C) (t : ℝ) : |overG μ f t| ≤ C := by
  have hint : Integrable (fun w : ℕ → ℝ => f (overshoot (fun n => nodePathWalk n w) t))
      (nodeStepLaw μ) :=
    Integrable.of_bound
      ((hfm.comp (measurable_overshoot_fun t)).comp
        (measurable_pi_iff.mpr fun n => Finset.measurable_sum _ fun k _ => measurable_pi_apply k)
        |>.aestronglyMeasurable) C (by
      filter_upwards with w
      rw [Real.norm_eq_abs]
      exact hfb _)
  unfold overG
  calc |∫ w, f (overshoot (fun n => nodePathWalk n w) t) ∂(nodeStepLaw μ)|
      ≤ ∫ w, |f (overshoot (fun n => nodePathWalk n w) t)| ∂(nodeStepLaw μ) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _w : ℕ → ℝ, C ∂(nodeStepLaw μ) := by
        refine integral_mono hint.abs (integrable_const C) ?_
        exact fun w => hfb _
    _ = C := by simp

/-- `overG` is measurable as a function of the level. -/
private lemma overG_measurable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) : Measurable (overG μ f) := by
  have hjoint : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) p.1)) := by
    have hwalk : Measurable (fun p : ℝ × (ℕ → ℝ) => (fun n => nodePathWalk n p.2)) :=
      measurable_pi_iff.mpr fun n =>
        (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).comp measurable_snd
    exact hfm.comp (measurable_overshoot_joint.comp (measurable_fst.prodMk hwalk))
  have hsm : StronglyMeasurable (fun t : ℝ =>
      ∫ w, f (overshoot (fun n => nodePathWalk n w) t) ∂(nodeStepLaw μ)) :=
    hjoint.stronglyMeasurable.integral_prod_right'
  exact hsm.measurable

/-- Fact (a): for any walk based on `μ` and `ν`, the integral of a test function at the overshoot
is the convolution of `overG` with `ν`. -/
private lemma integral_overshoot_eq_integral_overG
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hX : IsRandomWalkFrom X μ ν P) {f : ℝ → ℝ} (hfm : Measurable f)
    {C : ℝ} (hfb : ∀ x, |f x| ≤ C) (t : ℝ) :
    ∫ ω, f (overshoot (fun n => X n ω) t) ∂P = ∫ x, overG μ f (t - x) ∂ν := by
  let Y : ℕ → Ω → ℝ := fun n ω => X n ω - X 0 ω
  have hYrw : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hYfrom : IsRandomWalkFrom Y μ (Measure.dirac 0) P := by
    have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := Y) (P := P)).1 hYrw
    rwa [show P.map (Y 1) = μ from hX.hasLaw_step.map_eq] at h
  have hdist := identDistrib_nodePathWalk_of_isRandomWalkFrom_dirac hYfrom
  let path : (ℕ → ℝ) → (ℕ → ℝ) := fun w n => nodePathWalk n w
  have hpath : Measurable path :=
    measurable_pi_iff.mpr fun n =>
      Finset.measurable_sum _ fun k _ => (measurable_pi_apply k : Measurable fun (x : ℕ → ℝ) => x k)
  let Φ : ℝ × (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun p => (p.1, path p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk (hpath.comp measurable_snd)
  have hpair : P.map (fun ω => (X 0 ω, fun n => Y n ω)) = (ν.prod (nodeStepLaw μ)).map Φ := by
    have hind := IndepFun.map_prod_eq_prod_map_map hX.hasLaw_zero.aemeasurable
      hdist.aemeasurable_fst hX.indepFun
    rw [hind, hX.hasLaw_zero.map_eq, hdist.map_eq]
    have hmapΦ : (ν.prod (nodeStepLaw μ)).map Φ =
        ν.prod ((nodeStepLaw μ).map path) := by
      have h1 : Φ = Prod.map id path := by
        funext p
        cases p with
        | mk a w => rfl
      rw [h1]
      simpa using (Measure.map_prod_map ν (nodeStepLaw μ) measurable_id hpath).symm
    exact hmapΦ.symm
  let H : ℝ × (ℕ → ℝ) → ℝ := fun q => f (overshoot q.2 (t - q.1))
  have hHmeas : Measurable H := by
    have hov : Measurable (fun q : ℝ × (ℕ → ℝ) => overshoot q.2 (t - q.1)) :=
      measurable_overshoot_joint.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    exact hfm.comp hov
  have hHbound : ∀ q, |H q| ≤ C := fun q => hfb _
  have hHint : Integrable H (ν.prod (nodeStepLaw μ)) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable C (by
      filter_upwards with q
      rw [Real.norm_eq_abs]
      exact hHbound q)
  have hHΦint : Integrable (H ∘ Φ) (ν.prod (nodeStepLaw μ)) :=
    Integrable.of_bound (hHmeas.comp hΦ).aestronglyMeasurable C (by
      filter_upwards with q
      rw [Real.norm_eq_abs]
      exact hHbound (Φ q))
  have hHeq : ∀ ω, f (overshoot (fun n => X n ω) t) = H (X 0 ω, fun n => Y n ω) := by
    intro ω
    have hXdecomp : (fun n => X n ω) = fun n => X 0 ω + Y n ω := by
      funext n
      simp [Y]
    change f (overshoot (fun n => X n ω) t) = f (overshoot (fun n => Y n ω) (t - X 0 ω))
    rw [hXdecomp, overshoot_add_shift]
  have hpair_meas : AEMeasurable (fun ω => (X 0 ω, fun n => Y n ω)) P :=
    hX.hasLaw_zero.aemeasurable.prodMk hdist.aemeasurable_fst
  calc ∫ ω, f (overshoot (fun n => X n ω) t) ∂P
      = ∫ ω, H (X 0 ω, fun n => Y n ω) ∂P := integral_congr_ae (Eventually.of_forall hHeq)
    _ = ∫ q : ℝ × (ℕ → ℝ), H q ∂(P.map (fun ω => (X 0 ω, fun n => Y n ω))) := by
        rw [integral_map hpair_meas hHmeas.aestronglyMeasurable]
    _ = ∫ q : ℝ × (ℕ → ℝ), H q ∂((ν.prod (nodeStepLaw μ)).map Φ) := by rw [hpair]
    _ = ∫ p : ℝ × (ℕ → ℝ), H (Φ p) ∂(ν.prod (nodeStepLaw μ)) :=
        integral_map hΦ.aemeasurable hHmeas.aestronglyMeasurable
    _ = ∫ p : ℝ × (ℕ → ℝ), (H ∘ Φ) p ∂(ν.prod (nodeStepLaw μ)) := rfl
    _ = ∫ x, ∫ w, (H ∘ Φ) (x, w) ∂(nodeStepLaw μ) ∂ν := by
        rw [integral_prod (H ∘ Φ) hHΦint]
    _ = ∫ x, overG μ f (t - x) ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        rfl

/-- Fact (b): for a positive level, `overG` satisfies the convolution equation with step law
`μ`. -/
private lemma overG_conv {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {t : ℝ} (ht : 0 < t) :
    overG μ f t = ∫ y, overG μ f (t - y) ∂μ := by
  let ρ : Measure (ℕ → ℝ) := nodeStepLaw μ
  have hSfrom : IsRandomWalkFrom (fun (n : ℕ) (w : ℕ → ℝ) => nodePathWalk n w) μ
      (Measure.dirac 0) ρ := isRandomWalkFrom_nodePathWalk μ
  have hhit : ∀ᵐ w ∂ρ, ∃ n, t ≤ nodePathWalk n w :=
    ae_exists_ge_of_isRandomWalkFrom_of_integral_pos hSfrom hint hpos t
  have hS0 : ∀ w : ℕ → ℝ, nodePathWalk 0 w = 0 := fun w => by simp [nodePathWalk]
  have hsucc : ∀ᵐ w ∂ρ, overshoot (fun n => nodePathWalk n w) t =
      overshoot (fun n => nodePathWalk (n + 1) w) t := by
    filter_upwards [hhit] with w hw
    exact overshoot_succ (hS0 w) ht hw
  have hshift_from : IsRandomWalkFrom (fun (n : ℕ) (w : ℕ → ℝ) => nodePathWalk (n + 1) w) μ μ ρ :=
    isRandomWalkFrom_shifted_nodePathWalk μ
  have heq : overG μ f t = ∫ w, f (overshoot (fun n => nodePathWalk (n + 1) w) t) ∂ρ := by
    unfold overG
    refine integral_congr_ae ?_
    filter_upwards [hsucc] with w hw
    rw [hw]
  rw [heq]
  exact integral_overshoot_eq_integral_overG hshift_from hfm hfb t

/-- Fact (c): for a nonnegative level, the convolution of `overG` with the ladder delay law is
constant. -/
private lemma overG_delay {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, overG μ f (t - x) ∂(μ.ladderHeightLaw.equilibriumDelay) =
      ∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay) := by
  obtain ⟨hlamprob, -, -, -, hνprob, -⟩ := ladderHeightLaw_spec hint hpos
  haveI : IsProbabilityMeasure μ.ladderHeightLaw := hlamprob
  haveI : IsProbabilityMeasure (μ.ladderHeightLaw.equilibriumDelay) := hνprob
  let ν : Measure ℝ := μ.ladderHeightLaw.equilibriumDelay
  let ρ : Measure (ℕ → ℝ) := nodeStepLaw μ
  let tNN : ℝ≥0 := ⟨t, ht⟩
  have hwalkm : ∀ n, Measurable (fun (w : ℕ → ℝ) => nodePathWalk n w) := fun n =>
    Finset.measurable_sum _ fun k _ => (measurable_pi_apply k : Measurable fun (x : ℕ → ℝ) => x k)
  have hZm : ∀ n, Measurable (fun p : ℝ × (ℕ → ℝ) => p.1 + nodePathWalk n p.2) := fun n =>
    measurable_fst.add ((hwalkm n).comp measurable_snd)
  have hprodwalk : IsRandomWalkFrom (fun (n : ℕ) (p : ℝ × (ℕ → ℝ)) => p.1 + nodePathWalk n p.2)
      μ ν (ν.prod ρ) := isRandomWalkFrom_prodWalk μ ν
  have hlaw : (ν.prod ρ).map (fun p : ℝ × (ℕ → ℝ) =>
      overshoot (fun n => p.1 + nodePathWalk n p.2) (tNN : ℝ)) = ν :=
    overshoot_law_of_ladderDelay (μ := μ)
      (Z := fun (n : ℕ) (p : ℝ × (ℕ → ℝ)) => p.1 + nodePathWalk n p.2) hZm hprodwalk hint hpos tNN
  have hHmeas : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) (t - p.1))) := by
    have hwalk : Measurable (fun p : ℝ × (ℕ → ℝ) => (fun n => nodePathWalk n p.2)) :=
      measurable_pi_iff.mpr fun n => (hwalkm n).comp measurable_snd
    have hpair : Measurable (fun p : ℝ × (ℕ → ℝ) =>
        ((t - p.1, fun n => nodePathWalk n p.2) : ℝ × (ℕ → ℝ))) :=
      (measurable_const.sub measurable_fst).prodMk hwalk
    have hov : Measurable (fun p : ℝ × (ℕ → ℝ) =>
        overshoot (fun n => nodePathWalk n p.2) (t - p.1)) := by
      have hcomp := measurable_overshoot_joint.comp hpair
      convert hcomp using 1
      funext p
      simp
    exact hfm.comp hov
  have hHint : Integrable (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) (t - p.1))) (ν.prod ρ) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable C (by
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hfb _)
  have hprod := integral_prod (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) (t - p.1))) hHint
  have hfun : (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) (t - p.1))) =
      fun (p : ℝ × (ℕ → ℝ)) => f (overshoot (fun n => p.1 + nodePathWalk n p.2) (tNN : ℝ)) := by
    funext p
    rw [overshoot_add_shift]
    rfl
  have hZm' : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      overshoot (fun n => p.1 + nodePathWalk n p.2) (tNN : ℝ)) := by
    have hwalk : Measurable (fun p : ℝ × (ℕ → ℝ) => (fun n => p.1 + nodePathWalk n p.2)) :=
      measurable_pi_iff.mpr fun n => measurable_fst.add ((hwalkm n).comp measurable_snd)
    have hpair : Measurable (fun p : ℝ × (ℕ → ℝ) =>
        ((tNN : ℝ), fun n => p.1 + nodePathWalk n p.2)) :=
      (measurable_const : Measurable fun _ : ℝ × (ℕ → ℝ) => (tNN : ℝ)).prodMk hwalk
    have hcomp := measurable_overshoot_joint.comp hpair
    convert hcomp using 1
    funext p
    simp
  calc ∫ x, overG μ f (t - x) ∂ν
      = ∫ p : ℝ × (ℕ → ℝ), f (overshoot (fun n => nodePathWalk n p.2) (t - p.1))
          ∂(ν.prod ρ) := hprod.symm
    _ = ∫ p : ℝ × (ℕ → ℝ), f (overshoot (fun n => p.1 + nodePathWalk n p.2) (tNN : ℝ))
          ∂(ν.prod ρ) := by rw [hfun]
    _ = ∫ x, f x ∂((ν.prod ρ).map (fun p : ℝ × (ℕ → ℝ) =>
          overshoot (fun n => p.1 + nodePathWalk n p.2) (tNN : ℝ))) := by
        rw [integral_map hZm'.aemeasurable hfm.aestronglyMeasurable]
    _ = ∫ x, f x ∂ν := by rw [hlaw]

/-! ### The averaged function `overA` -/

/-- The average of `overG μ f` over the window `(t, t + ε)`. -/
private noncomputable def overA (μ : Measure ℝ) (f : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  ε⁻¹ * ∫ u in (0 : ℝ)..ε, overG μ f (t + u)

/-- The primitive `v ↦ ∫_0^v overG μ f`. -/
private noncomputable def overPrim (μ : Measure ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..v, overG μ f u

/-- A bounded measurable function is interval integrable on every bounded interval. -/
private lemma intervalIntegrable_of_bound {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ}
    (hfb : ∀ x, |f x| ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  have hfin : volume (Set.uIoc a b) ≠ ∞ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    isFiniteMeasure_restrict.mpr hfin
  exact Integrable.of_bound hfm.aestronglyMeasurable C (by
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact hfb x)

/-- `overA` is represented through the primitive of `overG`. -/
private lemma overA_eq_prim {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) {ε : ℝ} (_hε : 0 < ε) (t : ℝ) :
    overA μ f ε t = ε⁻¹ * (overPrim μ f (t + ε) - overPrim μ f t) := by
  have hInt : ∀ a b, IntervalIntegrable (overG μ f) volume a b :=
    fun a b => intervalIntegrable_of_bound (overG_measurable hfm) (fun u => overG_bound hfm hfb u) a b
  unfold overA overPrim
  congr 1
  have hshift : ∫ u in (0 : ℝ)..ε, overG μ f (t + u) =
      ∫ v in t..(t + ε), overG μ f v := by
    have h := intervalIntegral.integral_comp_add_right (f := overG μ f) (a := 0) (b := ε) t
    simp [add_comm]
  rw [hshift]
  exact (intervalIntegral.integral_interval_sub_left (hInt 0 (t + ε)) (hInt 0 t)).symm

/-- `overA` is bounded by the sup norm of the test function. -/
private lemma overA_bound {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |overA μ f ε t| ≤ C := by
  have hGbnd : ∀ u, |overG μ f u| ≤ C := fun u => overG_bound hfm hfb u
  unfold overA
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  have hbound : |∫ u in (0 : ℝ)..ε, overG μ f (t + u)| ≤ C * ε := by
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) ε, ‖overG μ f (t + u)‖ ≤ C := by
      intro u _
      rw [Real.norm_eq_abs]
      exact hGbnd (t + u)
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at h
    simpa [abs_of_pos hε] using h
  calc ε⁻¹ * |∫ u in (0 : ℝ)..ε, overG μ f (t + u)|
      ≤ ε⁻¹ * (C * ε) := by gcongr
    _ = C := by field_simp

/-- `overA` is Lipschitz with constant `2 C / ε`. -/
private lemma overA_lipschitz {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) (s t : ℝ) :
    |overA μ f ε s - overA μ f ε t| ≤ (2 * C / ε) * |s - t| := by
  have hGbnd : ∀ u, |overG μ f u| ≤ C := fun u => overG_bound hfm hfb u
  have hInt : ∀ a b, IntervalIntegrable (overG μ f) volume a b :=
    fun a b => intervalIntegrable_of_bound (overG_measurable hfm) hGbnd a b
  have hpre1 : overPrim μ f (s + ε) - overPrim μ f (t + ε) =
      ∫ v in (t + ε)..(s + ε), overG μ f v := by
    unfold overPrim
    exact intervalIntegral.integral_interval_sub_left (hInt 0 (s + ε)) (hInt 0 (t + ε))
  have hpre2 : overPrim μ f s - overPrim μ f t = ∫ v in t..s, overG μ f v := by
    unfold overPrim
    exact intervalIntegral.integral_interval_sub_left (hInt 0 s) (hInt 0 t)
  have hint1 : |∫ v in (t + ε)..(s + ε), overG μ f v| ≤ C * |s - t| := by
    have hb : ∀ v ∈ Set.uIoc (t + ε) (s + ε), ‖overG μ f v‖ ≤ C := by
      intro v _
      rw [Real.norm_eq_abs]
      exact hGbnd v
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at h
    have hd : |(s + ε) - (t + ε)| = |s - t| := by ring_nf
    rwa [hd] at h
  have hint2 : |∫ v in t..s, overG μ f v| ≤ C * |s - t| := by
    have hb : ∀ v ∈ Set.uIoc t s, ‖overG μ f v‖ ≤ C := by
      intro v _
      rw [Real.norm_eq_abs]
      exact hGbnd v
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rwa [Real.norm_eq_abs] at h
  have hdiff : overA μ f ε s - overA μ f ε t =
      ε⁻¹ * ((overPrim μ f (s + ε) - overPrim μ f (t + ε)) -
        (overPrim μ f s - overPrim μ f t)) := by
    rw [overA_eq_prim hfm hfb hε s, overA_eq_prim hfm hfb hε t]
    ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  have htri : |(overPrim μ f (s + ε) - overPrim μ f (t + ε)) -
      (overPrim μ f s - overPrim μ f t)| ≤ 2 * C * |s - t| := by
    rw [hpre1, hpre2]
    exact (abs_sub _ _).trans (by linarith)
  calc ε⁻¹ * |(overPrim μ f (s + ε) - overPrim μ f (t + ε)) -
        (overPrim μ f s - overPrim μ f t)|
      ≤ ε⁻¹ * (2 * C * |s - t|) := by gcongr
    _ = (2 * C / ε) * |s - t| := by field_simp

/-- `overA` is measurable. -/
private lemma overA_measurable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    Measurable (overA μ f ε) := by
  have hGbnd : ∀ u, |overG μ f u| ≤ C := fun u => overG_bound hfm hfb u
  have hInt : ∀ a b, IntervalIntegrable (overG μ f) volume a b :=
    fun a b => intervalIntegrable_of_bound (overG_measurable hfm) hGbnd a b
  have hcont : Continuous (overPrim μ f) := intervalIntegral.continuous_primitive hInt 0
  have hfun : overA μ f ε = fun t => ε⁻¹ * (overPrim μ f (t + ε) - overPrim μ f t) := by
    funext t
    exact overA_eq_prim hfm hfb hε t
  rw [hfun]
  exact measurable_const.mul
    ((hcont.measurable.comp (measurable_id.add measurable_const)).sub hcont.measurable)

/-- The averaged function satisfies the same convolution equation as `overG`. -/
private lemma overA_conv {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    overA μ f ε t = ∫ y, overA μ f ε (t - y) ∂μ := by
  have hGbnd : ∀ u, |overG μ f u| ≤ C := fun u => overG_bound hfm hfb u
  have hGmeas : Measurable (overG μ f) := overG_measurable hfm
  have h1 : ∫ u in (0 : ℝ)..ε, overG μ f (t + u) =
      ∫ u in (0 : ℝ)..ε, (∫ y, overG μ f (t + u - y) ∂μ) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [← ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    have hu0 : (0 : ℝ) < u := by
      rw [Set.uIoc_of_le hε.le] at hu
      exact hu.1
    have htu : 0 < t + u := by linarith
    exact overG_conv hfm hfb hint hpos htu
  have h2 : ∫ u in (0 : ℝ)..ε, (∫ y, overG μ f (t + u - y) ∂μ) =
      ∫ y, (∫ u in (0 : ℝ)..ε, overG μ f (t + u - y)) ∂μ := by
    refine intervalIntegral_integral_swap (μ := μ)
      (f := fun u y => overG μ f (t + u - y)) ?_
    have hfin : volume (Set.uIoc (0 : ℝ) ε) ≠ ∞ := by
      rw [Real.volume_uIoc]
      exact ENNReal.ofReal_ne_top
    haveI : IsFiniteMeasure ((volume.restrict (Set.uIoc (0 : ℝ) ε)).prod μ) := by
      constructor
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,
        mul_one]
      exact lt_top_iff_ne_top.mpr hfin
    have hmeas : Measurable (Function.uncurry fun u y : ℝ => overG μ f (t + u - y)) := by
      have hf : Measurable (fun p : ℝ × ℝ => overG μ f (t + p.1 - p.2)) :=
        hGmeas.comp ((measurable_const.add measurable_fst).sub measurable_snd)
      exact hf
    exact Integrable.of_bound hmeas.aestronglyMeasurable C (by
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hGbnd _)
  have h3 : ∀ y : ℝ, (∫ u in (0 : ℝ)..ε, overG μ f (t + u - y)) =
      ε * overA μ f ε (t - y) := by
    intro y
    unfold overA
    have h1 : (∫ u in (0 : ℝ)..ε, overG μ f (t + u - y)) =
        ∫ u in (0 : ℝ)..ε, overG μ f ((t - y) + u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      congr 1
      ring
    rw [h1]
    field_simp
  calc overA μ f ε t = ε⁻¹ * ∫ u in (0 : ℝ)..ε, overG μ f (t + u) := rfl
    _ = ε⁻¹ * ∫ u in (0 : ℝ)..ε, (∫ y, overG μ f (t + u - y) ∂μ) := by rw [h1]
    _ = ε⁻¹ * ∫ y, (∫ u in (0 : ℝ)..ε, overG μ f (t + u - y)) ∂μ := by rw [h2]
    _ = ε⁻¹ * ∫ y, ε * overA μ f ε (t - y) ∂μ := by simp_rw [h3]
    _ = ε⁻¹ * (ε * ∫ y, overA μ f ε (t - y) ∂μ) := by rw [integral_const_mul]
    _ = ∫ y, overA μ f ε (t - y) ∂μ := by field_simp

/-- The averaged function has constant convolution with the ladder delay law. -/
private lemma overA_delay {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, overA μ f ε (t - x) ∂(μ.ladderHeightLaw.equilibriumDelay) =
      ∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay) := by
  obtain ⟨hlamprob, -, -, -, hνprob, -⟩ := ladderHeightLaw_spec hint hpos
  haveI : IsProbabilityMeasure μ.ladderHeightLaw := hlamprob
  haveI : IsProbabilityMeasure (μ.ladderHeightLaw.equilibriumDelay) := hνprob
  let ν : Measure ℝ := μ.ladderHeightLaw.equilibriumDelay
  have hGbnd : ∀ u, |overG μ f u| ≤ C := fun u => overG_bound hfm hfb u
  have hGmeas : Measurable (overG μ f) := overG_measurable hfm
  have h1 : ∫ x, overA μ f ε (t - x) ∂ν =
      ε⁻¹ * ∫ x, (∫ u in (0 : ℝ)..ε, overG μ f (t - x + u)) ∂ν := by
    unfold overA
    rw [integral_const_mul]
  have h_congr : (fun x : ℝ => ∫ u in (0 : ℝ)..ε, overG μ f (t - x + u)) =
      fun x => ∫ u in (0 : ℝ)..ε, overG μ f (t + u - x) := by
    funext x
    refine intervalIntegral.integral_congr fun u _ => ?_
    congr 1
    ring
  have h2 : ∫ x, (∫ u in (0 : ℝ)..ε, overG μ f (t + u - x)) ∂ν =
      ∫ u in (0 : ℝ)..ε, (∫ x, overG μ f (t + u - x) ∂ν) := by
    refine (intervalIntegral_integral_swap (μ := ν)
      (f := fun u x => overG μ f (t + u - x)) ?_).symm
    have hfin : volume (Set.uIoc (0 : ℝ) ε) ≠ ∞ := by
      rw [Real.volume_uIoc]
      exact ENNReal.ofReal_ne_top
    haveI : IsFiniteMeasure ((volume.restrict (Set.uIoc (0 : ℝ) ε)).prod ν) := by
      constructor
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,
        mul_one]
      exact lt_top_iff_ne_top.mpr hfin
    have hmeas : Measurable (Function.uncurry fun u x : ℝ => overG μ f (t + u - x)) := by
      exact hGmeas.comp ((measurable_const.add measurable_fst).sub measurable_snd)
    exact Integrable.of_bound hmeas.aestronglyMeasurable C (by
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hGbnd _)
  have h3 : ∫ u in (0 : ℝ)..ε, (∫ x, overG μ f (t + u - x) ∂ν) =
      ε * ∫ x, f x ∂ν := by
    have hcongr : Set.EqOn (fun u : ℝ => ∫ x, overG μ f (t + u - x) ∂ν)
        (fun _ => ∫ x, f x ∂ν) (Set.uIcc (0 : ℝ) ε) := by
      intro u hu
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le hε.le] at hu
        exact hu.1
      have htun : 0 ≤ t + u := by linarith
      simpa [ν] using overG_delay (μ := μ) hfm hfb hint hpos (t := t + u) htun
    rw [intervalIntegral.integral_congr hcongr]
    simp [intervalIntegral.integral_const]
  calc ∫ x, overA μ f ε (t - x) ∂ν
      = ε⁻¹ * ∫ x, (∫ u in (0 : ℝ)..ε, overG μ f (t - x + u)) ∂ν := h1
    _ = ε⁻¹ * ∫ x, (∫ u in (0 : ℝ)..ε, overG μ f (t + u - x)) ∂ν := by rw [h_congr]
    _ = ε⁻¹ * ∫ u in (0 : ℝ)..ε, (∫ x, overG μ f (t + u - x) ∂ν) := by rw [h2]
    _ = ε⁻¹ * (ε * ∫ x, f x ∂ν) := by rw [h3]
    _ = ∫ x, f x ∂ν := by field_simp

/-! ### Asymptotic density of the support submonoid -/

/-! ### The maximum principle -/

/-- The maximum principle: if a bounded Lipschitz function satisfies the convolution equation
with `μ` and has constant convolution `c` with the nonnegative law `ν`, then its limit at
infinity is `c`. -/
private lemma limsup_eq_of_average_identities
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : ℝ → ℝ} {C L c : ℝ}
    (hL : 0 ≤ L) (hbound : ∀ t, |A t| ≤ C)
    (hlip : ∀ s t, |A s - A t| ≤ L * |s - t|)
    (hmeas : Measurable A)
    (hconv : ∀ t > 0, A t = ∫ y, A (t - y) ∂μ)
    (hna : μ.IsNonArithmetic) (hpos : 0 < ∫ x, x ∂μ)
    (hν0 : ν (Set.Iio 0) = 0)
    (hc : ∀ t ≥ 0, ∫ x, A (t - x) ∂ν = c) :
    limsup A atTop = c := by
  have hC : 0 ≤ C := le_trans (abs_nonneg (A 0)) (hbound 0)
  have hleC : ∀ t, A t ≤ C := fun t => (abs_le.mp (hbound t)).2
  have hgeC : ∀ t, -C ≤ A t := fun t => (abs_le.mp (hbound t)).1
  have hbdd : IsBoundedUnder (· ≤ ·) atTop A :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hleC)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop A :=
    isCoboundedUnder_le_of_le atTop hgeC
  set M : ℝ := limsup A atTop with hMdef
  have hMle : M ≤ C := by
    rw [hMdef]
    exact limsup_le_of_le hcobdd (Eventually.of_forall hleC)
  have hMge : -C ≤ M := by
    rw [hMdef, le_limsup_iff hcobdd hbdd]
    intro y hy
    exact Frequently.of_forall fun t => lt_of_lt_of_le hy (hgeC t)
  have hMabs : |M| ≤ C := abs_le.mpr ⟨hMge, hMle⟩
  obtain ⟨t, ht_lim, ht_top⟩ := exists_seq_tendsto_limsup (u := A) (f := atTop) hcobdd hbdd
  have hAt : Tendsto (fun n => A (t n)) atTop (𝓝 M) := ht_lim
  have hlimsup_upper : ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      ∀ w : ℝ, limsup (fun n => A (s n - w)) atTop ≤ M := by
    intro s hs w
    have htop_w : Tendsto (fun n => s n - w) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-w) hs
      simpa [sub_eq_add_neg] using h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ a in atTop, A a ≤ M + ε :=
      (limsup_le_iff' (f := atTop) (u := A) (x := M) hcobdd hbdd).1 le_rfl (M + ε)
        (by linarith)
    have hcov := htop_w.eventually hev
    have hcobdd_w : IsCoboundedUnder (· ≤ ·) atTop (fun n => A (s n - w)) :=
      isCoboundedUnder_le_of_le atTop fun n => hgeC _
    exact limsup_le_of_le hcobdd_w hcov
  let D : Set ℝ := {y | Tendsto (fun n => A (t n - y)) atTop (𝓝 M)}
  have hD0 : (0 : ℝ) ∈ D := by
    have hfun : (fun n => A (t n - 0)) = fun n => A (t n) := by funext n; simp
    show Tendsto (fun n => A (t n - 0)) atTop (𝓝 M)
    rw [hfun]
    exact hAt
  have hDadd : ∀ y ∈ D, ∀ z ∈ μ.support, y + z ∈ D := by
    intro y hy z hz
    have hs_top : Tendsto (fun n => t n - y) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-y) ht_top
      simpa [sub_eq_add_neg] using h
    have hAs : Tendsto (fun n => A (t n - y)) atTop (𝓝 M) := hy
    have hupper_z : limsup (fun n => A (t n - (y + z))) atTop ≤ M := by
      have h := hlimsup_upper (fun n => t n - y) hs_top z
      have hfun : (fun n => A ((fun n => t n - y) n - z)) =
          fun n => A (t n - (y + z)) := by funext n; congr 1; ring
      rwa [hfun] at h
    have hlow : ∀ δ > 0, ∀ᶠ n in atTop, M - 3 * δ ≤ A (t n - (y + z)) := by
      intro δ hδ
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq : ∃ᶠ n in atTop, A (t n - (y + z)) ≤ M - 3 * δ :=
        hnot.mono fun n hn => le_of_lt (not_le.mp hn)
      obtain ⟨u, hu_top, hu_le⟩ := Filter.subseq_forall_of_frequently
        (x := id) (p := fun n : ℕ => A (t n - (y + z)) ≤ M - 3 * δ)
        tendsto_id hfreq
      let s' : ℕ → ℝ := fun k => t (u k) - y
      have hs'_top : Tendsto s' atTop atTop := hs_top.comp hu_top
      have hA_s' : Tendsto (fun k => A (s' k)) atTop (𝓝 M) := hAs.comp hu_top
      have hA_s'z : ∀ k, A (s' k - z) ≤ M - 3 * δ := by
        intro k
        have hk := hu_le k
        have hfun : s' k - z = t (u k) - (y + z) := by dsimp [s']; ring
        rwa [hfun]
      have hupper_s' : ∀ w : ℝ, limsup (fun k => A (s' k - w)) atTop ≤ M :=
        fun w => hlimsup_upper s' hs'_top w
      have hspos : ∀ᶠ k in atTop, 0 < s' k :=
        hs'_top.eventually (eventually_gt_atTop 0)
      set r : ℝ := δ / (L + 1) with hrdef
      have hr : 0 < r := div_pos hδ (by linarith)
      let B : Set ℝ := Metric.ball z r
      have hBopen : IsOpen B := Metric.isOpen_ball
      have hzB : z ∈ B := Metric.mem_ball_self hr
      have hμB : 0 < μ B :=
        (Measure.mem_support_iff_forall z).1 hz B (hBopen.mem_nhds hzB)
      have hBmeas : MeasurableSet B := hBopen.measurableSet
      let cB : ℝ := 2 * δ * (μ B).toReal
      have hcB : 0 < cB := by
        have hμBreal : 0 < (μ B).toReal :=
          ENNReal.toReal_pos hμB.ne' (measure_ne_top μ B)
        dsimp [cB]
        positivity
      let φ : ℕ → ℝ → ℝ := fun k w => max (A (s' k - w) - M) 0
      let ψ : ℕ → ℝ → ℝ := fun k w => max (M - A (s' k - w)) 0
      have hAcomp : ∀ k, Measurable (fun w : ℝ => A (s' k - w)) := fun k =>
        hmeas.comp (measurable_const.sub measurable_id)
      have hφmeas : ∀ k, Measurable (φ k) := fun k =>
        ((hAcomp k).sub measurable_const).max measurable_const
      have hψmeas : ∀ k, Measurable (ψ k) := fun k =>
        (measurable_const.sub (hAcomp k)).max measurable_const
      have hφnn : ∀ k w, 0 ≤ φ k w := fun k w => le_max_right _ _
      have hψnn : ∀ k w, 0 ≤ ψ k w := fun k w => le_max_right _ _
      have hφle : ∀ k w, φ k w ≤ C + |M| := by
        intro k w
        have h1 : A (s' k - w) - M ≤ C + |M| := by
          have := hleC (s' k - w)
          have h2 : -M ≤ |M| := neg_le_abs M
          linarith
        exact max_le h1 (by linarith [abs_nonneg M])
      have hψle : ∀ k w, ψ k w ≤ C + |M| := by
        intro k w
        have h1 : M - A (s' k - w) ≤ C + |M| := by
          have := hgeC (s' k - w)
          have h2 : M ≤ |M| := le_abs_self M
          linarith
        exact max_le h1 (by linarith [abs_nonneg M])
      have hlimφ : ∀ w, limsup (fun k => φ k w) atTop ≤ 0 := by
        intro w
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hbdd_s' : IsBoundedUnder (· ≤ ·) atTop (fun k => A (s' k - w)) :=
          isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => hleC _)
        have hcobdd_s' : IsCoboundedUnder (· ≤ ·) atTop (fun k => A (s' k - w)) :=
          isCoboundedUnder_le_of_le atTop fun k => hgeC _
        have hev : ∀ᶠ k in atTop, A (s' k - w) - M ≤ ε := by
          have h1 := (limsup_le_iff' (f := atTop) (u := fun k => A (s' k - w))
            (x := M) hcobdd_s' hbdd_s').1 (hupper_s' w) (M + ε) (by linarith)
          filter_upwards [h1] with k hk
          linarith
        have hcobdd_phi : IsCoboundedUnder (· ≤ ·) atTop (fun k => φ k w) :=
          isCoboundedUnder_le_of_le atTop fun k => hφnn k w
        refine limsup_le_of_le hcobdd_phi ?_
        filter_upwards [hev] with k hk
        exact max_le (by linarith : A (s' k - w) - M ≤ 0 + ε) (by linarith : (0 : ℝ) ≤ 0 + ε)
      have hlim_int_phi : limsup (fun k => ∫ w, φ k w ∂μ) atTop ≤ 0 := by
        refine (limsup_integral_le_integral_limsup hφmeas hφnn hφle).trans ?_
        exact integral_nonpos fun w => hlimφ w
      have hψB : ∀ k, ∀ w ∈ B, 2 * δ ≤ ψ k w := by
        intro k w hw
        have hwabs : |w - z| < r := by
          simpa [B, Metric.mem_ball, Real.dist_eq] using hw
        have hdiff : |A (s' k - w) - A (s' k - z)| ≤ L * |w - z| := by
          have h1 := hlip (s' k - w) (s' k - z)
          have heq : (s' k - w) - (s' k - z) = -(w - z) := by ring
          rw [heq, abs_neg] at h1
          exact h1
        have hLr : L * |w - z| ≤ δ := by
          have h1 : |w - z| ≤ r := le_of_lt hwabs
          have h2 : L * |w - z| ≤ L * r := mul_le_mul_of_nonneg_left h1 hL
          have h3 : L * r = L * δ / (L + 1) := by dsimp [r]; ring
          have h4 : L * δ / (L + 1) ≤ δ := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < L + 1)]
            nlinarith
          linarith
        have hx : 2 * δ ≤ M - A (s' k - w) := by
          have h1 : A (s' k - w) - A (s' k - z) ≤ |A (s' k - w) - A (s' k - z)| :=
            le_abs_self _
          have h2 := hA_s'z k
          linarith
        exact le_trans hx (le_max_left _ _)
      have hψint_lower : ∀ k, cB ≤ ∫ w, ψ k w ∂μ := by
        intro k
        have hint_ψ : Integrable (ψ k) μ :=
          Integrable.of_bound (hψmeas k).aestronglyMeasurable (C + |M|) (by
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (hψnn k w)]
            exact hψle k w)
        have hint_ind : Integrable (B.indicator (fun _ => 2 * δ)) μ :=
          (integrable_const (2 * δ)).indicator hBmeas
        have hle_ae : (B.indicator fun _ => 2 * δ) ≤ᵐ[μ] ψ k := by
          filter_upwards with w
          by_cases hw : w ∈ B
          · rw [Set.indicator_of_mem hw]
            exact hψB k w hw
          · rw [Set.indicator_of_notMem hw]
            exact hψnn k w
        have hmono := integral_mono_ae hint_ind hint_ψ hle_ae
        have hind_val : ∫ w, (B.indicator fun _ => 2 * δ) w ∂μ = cB := by
          rw [integral_indicator_const (2 * δ) hBmeas]
          dsimp [cB, Measure.real]
          ring
        rwa [hind_val] at hmono
      have hint_φ : ∀ k, Integrable (φ k) μ := fun k =>
        Integrable.of_bound (hφmeas k).aestronglyMeasurable (C + |M|) (by
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hφnn k w)]
          exact hφle k w)
      have hint_ψ : ∀ k, Integrable (ψ k) μ := fun k =>
        Integrable.of_bound (hψmeas k).aestronglyMeasurable (C + |M|) (by
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hψnn k w)]
          exact hψle k w)
      have hineq : ∀ᶠ k in atTop, A (s' k) - M ≤ (∫ w, φ k w ∂μ) - cB := by
        filter_upwards [hspos] with k hkpos
        have hconv_k : A (s' k) = ∫ w, A (s' k - w) ∂μ := hconv (s' k) hkpos
        have hint_A : Integrable (fun w : ℝ => A (s' k - w)) μ :=
          Integrable.of_bound (hAcomp k).aestronglyMeasurable C (by
            filter_upwards with w
            rw [Real.norm_eq_abs]
            exact hbound _)
        have hsplit : A (s' k) - M = (∫ w, φ k w ∂μ) - (∫ w, ψ k w ∂μ) := by
          have h1 : A (s' k) - M = ∫ w, (A (s' k - w) - M) ∂μ := by
            rw [hconv_k, integral_sub hint_A (integrable_const M)]
            simp
          have h2 : (fun w : ℝ => A (s' k - w) - M) = fun w => φ k w - ψ k w := by
            funext w
            dsimp [φ, ψ]
            rcases le_total M (A (s' k - w)) with h | h
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
              ring
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
              ring
          rw [h1, h2, integral_sub (hint_φ k) (hint_ψ k)]
        have hlow := hψint_lower k
        linarith
      have hlim_low : Tendsto (fun k => A (s' k) - M) atTop (𝓝 0) := by
        have h := hA_s'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => M) atTop (𝓝 M))
        simpa using h
      have hev_low : ∀ η > 0, ∀ᶠ k in atTop, cB - η ≤ ∫ w, φ k w ∂μ := by
        intro η hη
        have hev_neg : ∀ᶠ k in atTop, -η ≤ A (s' k) - M := by
          have hnhd : ∀ᶠ y in 𝓝 (0 : ℝ), -η ≤ y := by
            have hmem : Set.Ioi (-η) ∈ 𝓝 (0 : ℝ) :=
              isOpen_Ioi.mem_nhds (by simp only [Set.mem_Ioi]; linarith)
            exact Filter.mem_of_superset hmem (fun y hy => le_of_lt hy)
          filter_upwards [hlim_low.eventually hnhd] with k hk
          exact hk
        filter_upwards [hineq, hev_neg] with k hk1 hk2
        linarith
      have hbdd_phi_int : IsBoundedUnder (· ≤ ·) atTop (fun k => ∫ w, φ k w ∂μ) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => by
          calc ∫ w, φ k w ∂μ ≤ ∫ _w : ℝ, (C + |M|) ∂μ :=
                integral_mono (hint_φ k) (integrable_const _) fun w => hφle k w
            _ = C + |M| := by simp)
      have hcobdd_phi_int : IsBoundedUnder (· ≥ ·) atTop (fun k => ∫ w, φ k w ∂μ) :=
        isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => by
          have h := integral_mono (integrable_const (0 : ℝ)) (hint_φ k) (fun w => hφnn k w)
          simpa using h)
      have hliminf_ge : cB ≤ liminf (fun k => ∫ w, φ k w ∂μ) atTop := by
        refine le_of_forall_pos_le_add fun η hη => ?_
        have h1 : cB - η ≤ liminf (fun k => ∫ w, φ k w ∂μ) atTop :=
          le_liminf_of_le hbdd_phi_int.isCoboundedUnder_ge (hev_low η hη)
        linarith
      have hcontr : cB ≤ 0 :=
        le_trans hliminf_ge (le_trans (liminf_le_limsup hbdd_phi_int hcobdd_phi_int) hlim_int_phi)
      linarith
    -- conclude y + z ∈ D from hlow and hupper_z
    have hbdd_z : IsBoundedUnder (· ≤ ·) atTop (fun n => A (t n - (y + z))) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => hleC _)
    have hcobdd_z : IsCoboundedUnder (· ≤ ·) atTop (fun n => A (t n - (y + z))) :=
      isCoboundedUnder_le_of_le atTop fun n => hgeC _
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      have hδ : 0 < (M - a) / 6 := by linarith
      filter_upwards [hlow ((M - a) / 6) hδ] with n hn
      linarith
    · intro b hb
      exact (limsup_le_iff hcobdd_z hbdd_z).1 hupper_z b hb
  have hSigD : ∀ s ∈ AddSubmonoid.closure (μ.support : Set ℝ), s ∈ D := by
    intro s hs
    refine AddSubmonoid.closure_induction_left (motive := fun s _ => s ∈ D) hD0 ?_ hs
    intro x hx y _ hyD
    simpa [add_comm] using hDadd y hyD x hx
  -- endgame: M = c
  have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := by
    rw [MeasureTheory.ae_iff]
    have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hset]
    exact hν0
  have hMc_abs : ∀ δ > 0, |M - c| ≤ L * δ := by
    intro δ hδ
    have hIoi : 0 < μ (Set.Ioi 0) := by
      refine pos_iff_ne_zero.mpr fun h0 => hpos.not_ge (integral_nonpos_of_ae ?_)
      rw [Filter.EventuallyLE, MeasureTheory.ae_iff]
      convert h0 using 2
      ext x
      simp
    obtain ⟨K, hK⟩ := exists_forall_ge_exists_mem_closure_support_abs_sub_lt hna
      (exists_pos_mem_closure_support hIoi) hδ
    have hx_bound : ∀ x : ℝ, K ≤ x → limsup (fun n => |A (t n - x) - M|) atTop ≤ L * δ := by
      intro x hxK
      obtain ⟨s, hsS, hxs⟩ := hK x hxK
      have hsD : s ∈ D := hSigD s hsS
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hA_conv : Tendsto (fun n => A (t n - s)) atTop (𝓝 M) := hsD
      have hconv_sub : Tendsto (fun n => A (t n - s) - M) atTop (𝓝 0) := by
        simpa using hA_conv.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => M) atTop (𝓝 M))
      have hev : ∀ᶠ n in atTop, |A (t n - s) - M| ≤ ε := by
        have h1 : ∀ᶠ n in atTop, A (t n - s) - M < ε :=
          (tendsto_order.1 hconv_sub).2 ε hε
        have h2 : ∀ᶠ n in atTop, -ε < A (t n - s) - M :=
          (tendsto_order.1 hconv_sub).1 (-ε) (by linarith)
        filter_upwards [h1, h2] with n hn1 hn2
        rw [abs_le]
        constructor <;> linarith
      have hbdd_abs : IsBoundedUnder (· ≤ ·) atTop (fun n => |A (t n - x) - M|) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => by
          have h1 : |A (t n - x)| ≤ C := hbound (t n - x)
          calc |A (t n - x) - M| ≤ |A (t n - x)| + |M| := abs_sub _ _
            _ ≤ C + |M| := by linarith)
      have hcobdd_abs : IsCoboundedUnder (· ≤ ·) atTop (fun n => |A (t n - x) - M|) :=
        isCoboundedUnder_le_of_le atTop fun n => abs_nonneg _
      refine limsup_le_of_le hcobdd_abs ?_
      filter_upwards [hev] with n hnε
      have hdiff : |A (t n - x) - A (t n - s)| ≤ L * |x - s| := by
        have h1 := hlip (t n - x) (t n - s)
        have heq : (t n - x) - (t n - s) = -(x - s) := by ring
        rw [heq, abs_neg] at h1
        exact h1
      have hLxs : L * |x - s| ≤ L * δ := mul_le_mul_of_nonneg_left hxs.le hL
      calc |A (t n - x) - M|
          ≤ |A (t n - x) - A (t n - s)| + |A (t n - s) - M| := abs_sub_le _ _ _
        _ ≤ L * |x - s| + ε := by linarith
        _ ≤ L * δ + ε := by linarith
    let g : ℕ → ℝ → ℝ := fun n x => |A (t n - K - x) - M|
    have hg_meas : ∀ n, Measurable (g n) := fun n => by
      have h1 : Measurable (fun x : ℝ => A (t n - K - x)) :=
        hmeas.comp (measurable_const.sub measurable_id)
      exact continuous_abs.measurable.comp (h1.sub measurable_const)
    have hg_nn : ∀ n x, 0 ≤ g n x := fun n x => abs_nonneg _
    have hg_le : ∀ n x, g n x ≤ C + |M| := by
      intro n x
      have h1 : |A (t n - K - x)| ≤ C := hbound _
      exact (abs_sub _ _).trans (by linarith [hMabs])
    have hg_int : ∀ n, Integrable (g n) ν := fun n =>
      Integrable.of_bound (hg_meas n).aestronglyMeasurable (C + |M|) (by
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn n x)]
        exact hg_le n x)
    have hlimg_le : ∀ᵐ x ∂ν, limsup (fun n => g n x) atTop ≤ L * δ := by
      filter_upwards [hν_ae] with x hx
      have hxK : K ≤ K + x := by linarith
      have h1 := hx_bound (K + x) hxK
      have hfun : (fun n => g n x) = fun n => |A (t n - (K + x)) - M| := by
        funext n
        dsimp [g]
        rw [show t n - K - x = t n - (K + x) by ring]
      rw [hfun]
      exact h1
    have hlimg_int : Integrable (fun x => limsup (fun n => g n x) atTop) ν := by
      refine Integrable.of_bound (Measurable.limsup hg_meas).aestronglyMeasurable (C + |M|) ?_
      filter_upwards with x
      have hnn : 0 ≤ limsup (fun n => g n x) atTop :=
        le_limsup_of_frequently_le (Frequently.of_forall fun n => hg_nn n x)
          (isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => hg_le n x))
      have hle : limsup (fun n => g n x) atTop ≤ C + |M| :=
        limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => hg_nn n x)
          (Eventually.of_forall fun n => hg_le n x)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hlim_int : limsup (fun n => ∫ x, g n x ∂ν) atTop ≤ L * δ := by
      refine (limsup_integral_le_integral_limsup hg_meas hg_nn hg_le).trans ?_
      calc ∫ x, limsup (fun n => g n x) atTop ∂ν
          ≤ ∫ _x : ℝ, (L * δ) ∂ν :=
            integral_mono_ae hlimg_int (integrable_const (L * δ)) hlimg_le
        _ = L * δ := by simp
    have hle_lim : |M - c| ≤ limsup (fun n => ∫ x, g n x ∂ν) atTop := by
      have hbdd_int : IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ x, g n x ∂ν) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => by
          calc ∫ x, g n x ∂ν ≤ ∫ _x : ℝ, (C + |M|) ∂ν :=
                integral_mono (hg_int n) (integrable_const _) fun x => hg_le n x
            _ = C + |M| := by simp)
      have hev : ∀ᶠ n in atTop, |M - c| ≤ ∫ x, g n x ∂ν := by
        filter_upwards [ht_top.eventually (eventually_ge_atTop K)] with n hn
        have htnK : 0 ≤ t n - K := by linarith
        have hc_n := hc (t n - K) htnK
        have hint_A : Integrable (fun x : ℝ => A (t n - K - x)) ν :=
          Integrable.of_bound
            ((hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) C (by
              filter_upwards with x
              rw [Real.norm_eq_abs]
              exact hbound _)
        have hdiff : c - M = ∫ x, (A (t n - K - x) - M) ∂ν := by
          rw [← hc_n, show M = ∫ _x : ℝ, M ∂ν by simp,
            ← integral_sub hint_A (integrable_const M)]
          simp
        rw [abs_sub_comm, hdiff]
        calc |∫ x, (A (t n - K - x) - M) ∂ν|
            ≤ ∫ x, |A (t n - K - x) - M| ∂ν := abs_integral_le_integral_abs
          _ = ∫ x, g n x ∂ν := rfl
      exact le_limsup_of_frequently_le hev.frequently hbdd_int
    exact hle_lim.trans hlim_int
  have hMc : M = c := by
    have h0 : |M - c| ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hδ : 0 < |M - c| / (2 * (L + 1)) := by positivity
      have h1 := hMc_abs _ hδ
      have h2 : L * (|M - c| / (2 * (L + 1))) < |M - c| := by
        rw [mul_div_assoc']
        have hden : 0 < 2 * (L + 1) := by positivity
        rw [div_lt_iff₀ hden]
        nlinarith [abs_nonneg (M - c)]
      linarith
    have := le_antisymm h0 (abs_nonneg (M - c))
    exact sub_eq_zero.mp (abs_eq_zero.mp this)
  exact hMc

/-! ### Convergence of the averages and removal of the average -/

/-- `overG` is odd in the test function. -/
private lemma overG_neg (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    overG μ (-f) t = - overG μ f t := by
  unfold overG
  simp only [Pi.neg_apply]
  rw [integral_neg]

/-- `overA` is odd in the test function. -/
private lemma overA_neg (μ : Measure ℝ) (f : ℝ → ℝ) (ε t : ℝ) :
    overA μ (-f) ε t = - overA μ f ε t := by
  unfold overA
  simp_rw [overG_neg, intervalIntegral.integral_neg, mul_neg]

/-- Negation exchanges `limsup` and `liminf`. -/
private lemma limsup_neg_eq_neg_liminf {A : ℝ → ℝ} {C : ℝ}
    (hbound : ∀ t, |A t| ≤ C) :
    limsup (fun t => -A t) atTop = - liminf A atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t => -A t) :=
    isBoundedUnder_of_eventually_le (a := C) (Eventually.of_forall fun t => by
      have h1 : -C ≤ A t := (abs_le.mp (hbound t)).1
      linarith)
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t => -A t) :=
    isCoboundedUnder_le_of_le atTop (x := -C) (fun t => by
      have h2 : A t ≤ C := (abs_le.mp (hbound t)).2
      linarith)
  have h := Antitone.map_limsup_of_continuousAt (f := fun x : ℝ => -x)
    (fun a b hab => neg_le_neg hab) (fun t => -A t) continuous_neg.continuousAt hbdd hcobdd
  have hcomp : (fun x : ℝ => -x) ∘ (fun t => -A t) = fun t => A t := by
    funext t
    simp
  rw [hcomp] at h
  linarith

/-- The averages converge at infinity to the integral against the ladder delay law. -/
private lemma overA_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hfm : Measurable f) {C : ℝ≥0} (hCb : ∀ x, |f x| ≤ (C : ℝ))
    (hna : μ.IsNonArithmetic) (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (overA μ f ε) atTop
      (𝓝 (∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay))) := by
  obtain ⟨hlamprob, -, -, -, hνprob, hν0⟩ := ladderHeightLaw_spec hint hpos
  haveI : IsProbabilityMeasure μ.ladderHeightLaw := hlamprob
  haveI : IsProbabilityMeasure (μ.ladderHeightLaw.equilibriumDelay) := hνprob
  let ν : Measure ℝ := μ.ladderHeightLaw.equilibriumDelay
  let Cf : ℝ := (C : ℝ)
  let L : ℝ := 2 * Cf / ε
  let c : ℝ := ∫ x, f x ∂ν
  have hCf : 0 ≤ Cf := by dsimp [Cf]; exact C.coe_nonneg
  have hLnn : 0 ≤ L := by dsimp [L]; positivity
  have hbound : ∀ t, |overA μ f ε t| ≤ Cf := fun t => overA_bound (μ := μ) hfm hCb hε t
  have hlip : ∀ s t, |overA μ f ε s - overA μ f ε t| ≤ L * |s - t| := by
    intro s t
    have h := overA_lipschitz (μ := μ) hfm hCb hε s t
    simpa [L, Cf] using h
  have hmeas : Measurable (overA μ f ε) := overA_measurable (μ := μ) hfm hCb hε
  have hconv : ∀ t > 0, overA μ f ε t = ∫ y, overA μ f ε (t - y) ∂μ :=
    fun t ht => overA_conv (μ := μ) hfm hCb hint hpos hε ht
  have hdelay : ∀ t ≥ 0, ∫ x, overA μ f ε (t - x) ∂ν = c := by
    intro t ht
    simpa [ν, c] using overA_delay (μ := μ) (f := f) hfm hCb hint hpos hε ht
  have hν0' : ν (Set.Iio 0) = 0 := by simpa [ν] using hν0
  have hlimsup : limsup (overA μ f ε) atTop = c :=
    limsup_eq_of_average_identities (μ := μ) (ν := ν) (A := overA μ f ε) (C := Cf) (L := L)
      (c := c) hLnn hbound hlip hmeas hconv hna hpos hν0' hdelay
  -- apply the same to -f
  have hbound_neg : ∀ t, |overA μ (-f) ε t| ≤ Cf := by
    intro t
    rw [overA_neg, abs_neg]
    exact hbound t
  have hlip_neg : ∀ s t, |overA μ (-f) ε s - overA μ (-f) ε t| ≤ L * |s - t| := by
    intro s t
    rw [overA_neg μ f ε s, overA_neg μ f ε t]
    have hneg : (- overA μ f ε s) - (- overA μ f ε t) =
        -(overA μ f ε s - overA μ f ε t) := by ring
    rw [hneg, abs_neg]
    exact hlip s t
  have hmeas_neg : Measurable (overA μ (-f) ε) := by
    have h : overA μ (-f) ε = fun t => - overA μ f ε t := by funext t; exact overA_neg μ f ε t
    rw [h]
    exact hmeas.neg
  have hconv_neg : ∀ t > 0, overA μ (-f) ε t = ∫ y, overA μ (-f) ε (t - y) ∂μ := by
    intro t ht
    have h := hconv t ht
    rw [overA_neg, h, ← integral_neg]
    congr 1
    funext y
    rw [overA_neg]
  have hdelay_neg : ∀ t ≥ 0, ∫ x, overA μ (-f) ε (t - x) ∂ν = -c := by
    intro t ht
    have h := hdelay t ht
    have : (fun x => overA μ (-f) ε (t - x)) = fun x => - overA μ f ε (t - x) := by
      funext x; rw [overA_neg]
    rw [this, integral_neg, h]
  have hlimsup_neg : limsup (overA μ (-f) ε) atTop = -c :=
    limsup_eq_of_average_identities (μ := μ) (ν := ν) (A := overA μ (-f) ε) (C := Cf) (L := L)
      (c := -c) hLnn hbound_neg hlip_neg hmeas_neg hconv_neg hna hpos hν0' hdelay_neg
  have hlimsup_neg' : limsup (fun t => - overA μ f ε t) atTop = -c := by
    have h : (fun t => - overA μ f ε t) = overA μ (-f) ε := by
      funext t; exact (overA_neg μ f ε t).symm
    rw [h]
    exact hlimsup_neg
  have hlinf : liminf (overA μ f ε) atTop = c := by
    have h1 := limsup_neg_eq_neg_liminf hbound
    rw [hlimsup_neg'] at h1
    linarith
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (overA μ f ε) :=
    isBoundedUnder_of_eventually_ge (a := -Cf) (Eventually.of_forall fun t => by
      have h1 : -Cf ≤ overA μ f ε t := (abs_le.mp (hbound t)).1
      exact h1)
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (overA μ f ε) :=
    isBoundedUnder_of_eventually_le (a := Cf) (Eventually.of_forall fun t =>
      (abs_le.mp (hbound t)).2)
  exact tendsto_of_liminf_eq_limsup hlinf hlimsup hbdd_le hbdd_ge

/-- If the overshoot at `t` is smaller than `ε`, then the overshoot at `t - u`, for `0 ≤ u ≤ ε`
and `u ≤ t`, is smaller than `2 ε`. -/
private lemma overshoot_sub_lt_of_lt {s : ℕ → ℝ} {t u ε : ℝ}
    (hu0 : 0 ≤ u) (huε : u ≤ ε) (hhit : ∃ n, t ≤ s n)
    (hlt : overshoot s t < ε) :
    overshoot s (t - u) < 2 * ε := by
  have hne : ({n : ℕ | t ≤ s n}).Nonempty := hhit
  set κ := sInf {n : ℕ | t ≤ s n}
  have hκmem : t ≤ s κ := Nat.sInf_mem hne
  have hmin : ∀ j < κ, s j < t := fun j hj => not_le.mp (Nat.notMem_of_lt_sInf hj)
  have hle : t - u ≤ s κ := (sub_le_self t hu0).trans hκmem
  have hne' : ({n : ℕ | t - u ≤ s n}).Nonempty := ⟨κ, hle⟩
  set m := sInf {n : ℕ | t - u ≤ s n}
  have hmmem : t - u ≤ s m := Nat.sInf_mem hne'
  have hmle : m ≤ κ := Nat.sInf_le (show κ ∈ {n : ℕ | t - u ≤ s n} from hle)
  rcases lt_or_eq_of_le hmle with hmlt | hmeq
  · have hsm : s m < t := hmin m hmlt
    unfold overshoot
    change s m - (t - u) < 2 * ε
    have h1 : s m - (t - u) < u := by linarith
    have h2 : u ≤ 2 * ε := by linarith
    linarith
  · have hmeq' : m = κ := hmeq
    unfold overshoot at hlt ⊢
    change s m - (t - u) < 2 * ε
    rw [hmeq']
    have h1 : s κ - (t - u) < ε + u := by linarith
    have h2 : ε + u ≤ 2 * ε := by linarith
    linarith

/-- The average `overA` as an integral over the step space of the pointwise time-average of `f` at
the overshoot. -/
private lemma overA_eq_integral_pointwise {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    {ε : ℝ} (t : ℝ) :
    overA μ f ε t = ∫ w : ℕ → ℝ, ε⁻¹ * (∫ u in (0 : ℝ)..ε,
      f (overshoot (fun n => nodePathWalk n w) (t + u))) ∂(nodeStepLaw μ) := by
  have hfin : volume (Set.uIoc (0 : ℝ) ε) ≠ ∞ := by
    rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  haveI : IsFiniteMeasure ((volume.restrict (Set.uIoc (0 : ℝ) ε)).prod (nodeStepLaw μ)) := by
    constructor
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, measure_univ,
      mul_one]
    exact lt_top_iff_ne_top.mpr hfin
  have hwalk : Measurable (fun p : ℝ × (ℕ → ℝ) => (fun n => nodePathWalk n p.2)) :=
    measurable_pi_iff.mpr fun n =>
      (Finset.measurable_sum _ fun k _ => measurable_pi_apply k).comp measurable_snd
  have hov : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      overshoot (fun n => nodePathWalk n p.2) (t + p.1)) := by
    have hpair : Measurable (fun p : ℝ × (ℕ → ℝ) =>
        ((t + p.1, fun n => nodePathWalk n p.2) : ℝ × (ℕ → ℝ))) :=
      (measurable_const.add measurable_fst).prodMk hwalk
    have hcomp := measurable_overshoot_joint.comp hpair
    convert hcomp using 1
    funext p
    simp
  have hmeas : Measurable (Function.uncurry fun u (w : ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n w) (t + u))) := hfm.comp hov
  have hint : Integrable (Function.uncurry fun u (w : ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n w) (t + u)))
      ((volume.restrict (Set.uIoc (0 : ℝ) ε)).prod (nodeStepLaw μ)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable C (by
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact hfb _)
  unfold overA overG
  rw [intervalIntegral_integral_swap (μ := nodeStepLaw μ)
    (f := fun u (w : ℕ → ℝ) => f (overshoot (fun n => nodePathWalk n w) (t + u))) hint]
  rw [← integral_const_mul]

/-- The overshoot is measurable in the level. -/
private lemma measurable_overshoot_level (s : ℕ → ℝ) (t : ℝ) :
    Measurable (fun u : ℝ => overshoot s (t + u)) := by
  have hpair : Measurable (fun u : ℝ => ((t + u, s) : ℝ × (ℕ → ℝ))) :=
    (measurable_const.add measurable_id).prodMk measurable_const
  exact measurable_overshoot_joint.comp hpair

/-- The canonical walk is measurable as a function of its steps. -/
private lemma measurable_path_nodePathWalk :
    Measurable (fun (w : ℕ → ℝ) (n : ℕ) => nodePathWalk n w) :=
  measurable_pi_iff.mpr fun _ => Finset.measurable_sum _ fun k _ => measurable_pi_apply k

/-- A bounded measurable function of the overshoot of the canonical walk is integrable. -/
private lemma integrable_overshoot_nodePathWalk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) (t : ℝ) :
    Integrable (fun w : ℕ → ℝ => f (overshoot (fun n => nodePathWalk n w) t))
      (nodeStepLaw μ) :=
  Integrable.of_bound
    ((hfm.comp (measurable_overshoot_fun t)).comp measurable_path_nodePathWalk).aestronglyMeasurable
    C (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hfb _)

/-- The time average of a bounded measurable function of the overshoot is bounded. -/
private lemma abs_average_le {s : ℕ → ℝ} {f : ℝ → ℝ} {C : ℝ} (hfb : ∀ x, |f x| ≤ C)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |ε⁻¹ * ∫ u in (0 : ℝ)..ε, f (overshoot s (t + u))| ≤ C := by
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) ε, ‖f (overshoot s (t + u))‖ ≤ C := fun u _ => by
    rw [Real.norm_eq_abs]
    exact hfb _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at h
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc ε⁻¹ * |∫ u in (0 : ℝ)..ε, f (overshoot s (t + u))| ≤ ε⁻¹ * (C * ε) := by gcongr
    _ = C := by field_simp

/-- The time average of a bounded measurable function of the overshoot of the canonical walk is
integrable. -/
private lemma integrable_average_nodePathWalk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} (hfm : Measurable f) {C : ℝ} (hfb : ∀ x, |f x| ≤ C) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ) :
    Integrable (fun w : ℕ → ℝ => ε⁻¹ * ∫ u in (0 : ℝ)..ε,
      f (overshoot (fun n => nodePathWalk n w) (t + u))) (nodeStepLaw μ) := by
  have hpair : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      ((t + p.1, fun n => nodePathWalk n p.2) : ℝ × (ℕ → ℝ))) :=
    (measurable_const.add measurable_fst).prodMk (measurable_path_nodePathWalk.comp measurable_snd)
  have hjoint : Measurable (fun p : ℝ × (ℕ → ℝ) =>
      f (overshoot (fun n => nodePathWalk n p.2) (t + p.1))) :=
    hfm.comp (measurable_overshoot_joint.comp hpair)
  have hsm : StronglyMeasurable (fun w : ℕ → ℝ => ∫ u in Set.Ioc (0 : ℝ) ε,
      f (overshoot (fun n => nodePathWalk n w) (t + u))) :=
    hjoint.stronglyMeasurable.integral_prod_left'
  have hsm' : StronglyMeasurable (fun w : ℕ → ℝ => ε⁻¹ * ∫ u in (0 : ℝ)..ε,
      f (overshoot (fun n => nodePathWalk n w) (t + u))) := by
    simp_rw [intervalIntegral.integral_of_le hε.le]
    exact hsm.const_mul ε⁻¹
  exact Integrable.of_bound hsm'.aestronglyMeasurable C (Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact abs_average_le hfb hε t)

/-- The indicator of a half-line is bounded by `1`. -/
private lemma abs_indicator_Iio_le (a x : ℝ) : |(Set.Iio a).indicator (1 : ℝ → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ Set.Iio a
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

/-- The indicator of a half-line is measurable. -/
private lemma measurable_indicator_Iio (a : ℝ) :
    Measurable ((Set.Iio a).indicator (1 : ℝ → ℝ)) :=
  measurable_one.indicator measurableSet_Iio

/-- For a Lipschitz test function, the time average over a window of length `ε` is close to the
value at the current level, unless the overshoot is smaller than `ε`. -/
private lemma abs_sub_average_le {s : ℕ → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hfb : ∀ x, |f x| ≤ C) {L : ℝ≥0} (hL : LipschitzWith L f) {ε t : ℝ} (hε : 0 < ε)
    (hhit : ∃ n, t ≤ s n) :
    |f (overshoot s t) - ε⁻¹ * ∫ u in (0 : ℝ)..ε, f (overshoot s (t + u))| ≤
      L * ε + 2 * C * (Set.Iio ε).indicator (1 : ℝ → ℝ) (overshoot s t) := by
  have hm : Measurable (fun u : ℝ => f (overshoot s (t + u))) :=
    hL.continuous.measurable.comp (measurable_overshoot_level s t)
  have hI : IntervalIntegrable (fun u : ℝ => f (overshoot s (t + u))) volume 0 ε :=
    intervalIntegrable_of_bound hm (fun u => hfb _) 0 ε
  have hrew : f (overshoot s t) - ε⁻¹ * ∫ u in (0 : ℝ)..ε, f (overshoot s (t + u)) =
      ε⁻¹ * ∫ u in (0 : ℝ)..ε, (f (overshoot s t) - f (overshoot s (t + u))) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hI, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hε.ne']
  have hb : ∀ u ∈ Set.uIoc (0 : ℝ) ε, ‖f (overshoot s t) - f (overshoot s (t + u))‖ ≤
      L * ε + 2 * C * (Set.Iio ε).indicator (1 : ℝ → ℝ) (overshoot s t) := by
    intro u hu
    rw [Set.uIoc_of_le hε.le] at hu
    rw [Real.norm_eq_abs]
    by_cases hO : overshoot s t < ε
    · rw [Set.indicator_of_mem (show overshoot s t ∈ Set.Iio ε from hO), Pi.one_apply]
      have h1 := abs_sub (f (overshoot s t)) (f (overshoot s (t + u)))
      have h2 := hfb (overshoot s t)
      have h3 := hfb (overshoot s (t + u))
      have h4 : 0 ≤ (L : ℝ) * ε := by positivity
      linarith
    · rw [Set.indicator_of_notMem (show overshoot s t ∉ Set.Iio ε from hO), mul_zero, add_zero,
        overshoot_add_of_le_overshoot hu.1.le hhit (hu.2.trans (not_lt.mp hO))]
      have h := hL.dist_le_mul (overshoot s t) (overshoot s t - u)
      rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_pos hu.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left hu.2 L.coe_nonneg)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at h
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.mpr hε).le).trans_eq ?_
  rw [mul_comm _ ε, inv_mul_cancel_left₀ hε.ne']

/-- For a bounded Lipschitz test function, `overG` differs from its average by at most `L ε` plus
the probability of an overshoot smaller than `ε`. -/
private lemma abs_overG_sub_overA_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ} {C : ℝ}
    (hfb : ∀ x, |f x| ≤ C) {L : ℝ≥0} (hL : LipschitzWith L f)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |overG μ f t - overA μ f ε t| ≤
      L * ε + 2 * C * overG μ ((Set.Iio ε).indicator (1 : ℝ → ℝ)) t := by
  have hfm : Measurable f := hL.continuous.measurable
  have hhit : ∀ᵐ w ∂(nodeStepLaw μ), ∃ n, t ≤ nodePathWalk n w :=
    ae_exists_ge_of_isRandomWalkFrom_of_integral_pos (isRandomWalkFrom_nodePathWalk μ) hint hpos t
  have hind := integrable_overshoot_nodePathWalk (μ := μ) (measurable_indicator_Iio ε)
    (abs_indicator_Iio_le ε) t
  rw [overA_eq_integral_pointwise hfm hfb t]
  unfold overG
  rw [← integral_sub (integrable_overshoot_nodePathWalk hfm hfb t)
    (integrable_average_nodePathWalk hfm hfb hε t), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_const ((L : ℝ) * ε)).add
    (hind.const_mul (2 * C))) ?_).trans_eq ?_
  · filter_upwards [hhit] with w hw
    rw [Real.norm_eq_abs]
    exact abs_sub_average_le hfb hL hε hw
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hind.const_mul (2 * C)), integral_const_mul (2 * C),
      integral_const, probReal_univ, one_smul]

/-- The probability of an overshoot smaller than `ε` at level `t` is at most the average, over the
window `(t - ε, t)`, of the probability of an overshoot smaller than `2 ε`. -/
private lemma overG_indicator_le_overA {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    overG μ ((Set.Iio ε).indicator (1 : ℝ → ℝ)) t ≤
      overA μ ((Set.Iio (2 * ε)).indicator (1 : ℝ → ℝ)) ε (t - ε) := by
  have hhit : ∀ᵐ w ∂(nodeStepLaw μ), ∃ n, t ≤ nodePathWalk n w :=
    ae_exists_ge_of_isRandomWalkFrom_of_integral_pos (isRandomWalkFrom_nodePathWalk μ) hint hpos t
  rw [overA_eq_integral_pointwise (measurable_indicator_Iio (2 * ε)) (abs_indicator_Iio_le (2 * ε))
    (t - ε)]
  unfold overG
  refine integral_mono_ae (integrable_overshoot_nodePathWalk (measurable_indicator_Iio ε)
    (abs_indicator_Iio_le ε) t) (integrable_average_nodePathWalk (measurable_indicator_Iio (2 * ε))
    (abs_indicator_Iio_le (2 * ε)) hε (t - ε)) ?_
  filter_upwards [hhit] with w hw
  by_cases hO : overshoot (fun n => nodePathWalk n w) t < ε
  · have hcongr : Set.EqOn (fun u : ℝ => (Set.Iio (2 * ε)).indicator (1 : ℝ → ℝ)
        (overshoot (fun n => nodePathWalk n w) (t - ε + u))) (fun _ => (1 : ℝ))
        (Set.uIcc (0 : ℝ) ε) := by
      intro u hu
      rw [Set.uIcc_of_le hε.le] at hu
      have hlt := overshoot_sub_lt_of_lt (s := fun n => nodePathWalk n w) (t := t) (u := ε - u)
        (ε := ε) (by linarith [hu.2]) (by linarith [hu.1]) hw hO
      have hlev : t - (ε - u) = t - ε + u := by ring
      rw [hlev] at hlt
      exact Set.indicator_of_mem (show _ ∈ Set.Iio (2 * ε) from hlt) _
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
      Set.indicator_of_mem (show _ ∈ Set.Iio ε from hO)]
    simp [hε.ne']
  · rw [Set.indicator_of_notMem (show _ ∉ Set.Iio ε from hO)]
    refine mul_nonneg (inv_pos.mpr hε).le (intervalIntegral.integral_nonneg hε.le fun u _ => ?_)
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- An equilibrium delay law puts no mass on `(-∞, 0]`. -/
private lemma equilibriumDelay_Iic_zero (lam : Measure ℝ) :
    lam.equilibriumDelay (Set.Iic 0) = 0 := by
  have hvol : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Iic 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ici, Set.Icc_self]
    exact Real.volume_singleton
  unfold Measure.equilibriumDelay
  rw [Measure.smul_apply, withDensity_absolutelyContinuous _ _ hvol, smul_zero]

/-- The mass that a finite equilibrium delay law puts on `(-∞, 2 ε)` vanishes with `ε`. -/
private lemma tendsto_equilibriumDelay_Iio (lam : Measure ℝ)
    [IsProbabilityMeasure lam.equilibriumDelay] :
    Tendsto (fun ε : ℝ => lam.equilibriumDelay.real (Set.Iio (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_measure_biInter_gt (μ := lam.equilibriumDelay)
    (s := fun ε : ℝ => Set.Iio (2 * ε)) (a := 0)
    (fun _ _ => measurableSet_Iio.nullMeasurableSet)
    (fun i j _ hij => Set.Iio_subset_Iio (by linarith))
    ⟨1, one_pos, measure_ne_top _ _⟩
  have hset : (⋂ r : ℝ, ⋂ _ : r > 0, Set.Iio (2 * r)) = Set.Iic (0 : ℝ) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iio, Set.mem_Iic]
    constructor
    · intro hx
      by_contra hx0
      have := hx (x / 2) (by linarith [not_le.mp hx0])
      linarith
    · intro hx r hr
      linarith
  rw [hset, equilibriumDelay_Iic_zero] at h
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using h'

/-- For a bounded Lipschitz test function, `overG` converges at infinity to the integral against
the ladder delay law. -/
private lemma overG_tendsto {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    {C : ℝ≥0} (hfb : ∀ x, |f x| ≤ (C : ℝ)) {L : ℝ≥0} (hL : LipschitzWith L f)
    (hna : μ.IsNonArithmetic) (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    Tendsto (overG μ f) atTop (𝓝 (∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay))) := by
  obtain ⟨-, -, -, -, hνprob, -⟩ := ladderHeightLaw_spec hint hpos
  haveI : IsProbabilityMeasure (μ.ladderHeightLaw.equilibriumDelay) := hνprob
  rw [Metric.tendsto_atTop']
  intro δ hδ
  have hsmall : Tendsto (fun ε : ℝ => (L : ℝ) * ε + 2 * (C : ℝ) *
      μ.ladderHeightLaw.equilibriumDelay.real (Set.Iio (2 * ε))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (L : ℝ) * ε) (𝓝[>] 0) (𝓝 ((L : ℝ) * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
    have h2 := (tendsto_equilibriumDelay_Iio μ.ladderHeightLaw).const_mul (2 * (C : ℝ))
    simpa using h1.add h2
  obtain ⟨ε, hεδ, hε⟩ :=
    ((hsmall.eventually_lt_const (half_pos hδ)).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hA := overA_tendsto hL.continuous.measurable hfb hna hint hpos hε0
  have hB : Tendsto (fun t => (L : ℝ) * ε + 2 * (C : ℝ) *
      overA μ ((Set.Iio (2 * ε)).indicator (1 : ℝ → ℝ)) ε (t - ε)) atTop
      (𝓝 ((L : ℝ) * ε + 2 * (C : ℝ) *
        μ.ladderHeightLaw.equilibriumDelay.real (Set.Iio (2 * ε)))) := by
    have h := overA_tendsto (C := 1) (measurable_indicator_Iio (2 * ε))
      (fun x => by simpa using abs_indicator_Iio_le (2 * ε) x) hna hint hpos hε0
    rw [integral_indicator_one measurableSet_Iio] at h
    exact ((h.comp (tendsto_atTop_add_const_right atTop (-ε) tendsto_id)).const_mul _).const_add _
  have hev : ∀ᶠ t in atTop, dist (overG μ f t)
      (∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay)) < δ := by
    filter_upwards [hB.eventually_lt_const hεδ, (Metric.tendsto_nhds.mp hA) (δ / 2) (half_pos hδ)]
      with t h1 h2
    have h3 := abs_overG_sub_overA_le hfb hL hint hpos hε0 t
    have h4 := mul_le_mul_of_nonneg_left (overG_indicator_le_overA hint hpos hε0 t)
      (show 0 ≤ 2 * (C : ℝ) by positivity)
    have h5 := dist_triangle (overG μ f t) (overA μ f ε t)
      (∫ x, f x ∂(μ.ladderHeightLaw.equilibriumDelay))
    rw [Real.dist_eq (overG μ f t) (overA μ f ε t)] at h5
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp hev
  exact ⟨T, fun t ht => hT t ht.le⟩

/-! ### The target -/

/-- [kallenberg2021], Lemma 12.22: a walk with a non-arithmetic step law `μ` of mean `m ∈ (0, ∞)`
and any initial law almost surely reaches every level `t`, and as `t → ∞` the law of its overshoot
at `t` converges weakly to the stationary delay law of 12.20. -/
theorem tendstoInDistribution_overshoot {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    (∀ t : ℝ, ∀ᵐ ω ∂P, ∃ n, t ≤ X n ω) ∧
      ∃ _ : IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay,
        TendstoInDistribution (fun (t : ℝ) ω ↦ overshoot (fun n ↦ X n ω) t) atTop (fun x : ℝ ↦ x) (fun _ ↦ P)
          μ.ladderHeightLaw.equilibriumDelay := by
  haveI : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  haveI : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨-, -, -, -, hνprob, -⟩ := ladderHeightLaw_spec hint hpos
  have hOm : ∀ t : ℝ, AEMeasurable (fun ω => overshoot (fun n => X n ω) t) P :=
    aemeasurable_overshoot_of_aemeasurable fun n => aemeasurable_of_isRandomWalkFrom hX n
  refine ⟨fun t => ae_exists_ge_of_isRandomWalkFrom_of_integral_pos hX hint hpos t, hνprob, hOm,
    measurable_id.aemeasurable, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have hfm : Measurable f := hL.continuous.measurable
  let K : ℝ≥0 := ⟨|f 0| + |C|, by positivity⟩
  have hfb : ∀ x, |f x| ≤ (K : ℝ) := by
    intro x
    have h1 := hC x 0
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    have h3 := le_abs_self C
    change |f x| ≤ |f 0| + |C|
    linarith
  have hG := overG_tendsto hfb hL hna hint hpos
  have hlim : Tendsto (fun t : ℝ => ∫ x, overG μ f (t - x) ∂ν) atTop
      (𝓝 (∫ _x, (∫ y, f y ∂(μ.ladderHeightLaw.equilibriumDelay)) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun t =>
        ((overG_measurable hfm).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact overG_bound hfm hfb _
    · exact Eventually.of_forall fun x =>
        hG.comp (tendsto_atTop_add_const_right atTop (-x) tendsto_id)
  rw [integral_const, probReal_univ, one_smul] at hlim
  simp only [ProbabilityMeasure.coe_mk, integral_map (hOm _) hfm.aestronglyMeasurable,
    integral_map measurable_id'.aemeasurable hfm.aestronglyMeasurable]
  simpa only [integral_overshoot_eq_integral_overG hX hfm hfb] using hlim

end Kallenberg.Internal.Renewal
