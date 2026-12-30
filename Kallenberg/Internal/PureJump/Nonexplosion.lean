/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PureJump.BackwardDerivative
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.JumpProcess.Yaglom
public import Kallenberg.Internal.PureJump.OptionalRates
public import Kallenberg.Internal.PureJump.ClockFamilies
public import Kallenberg.Internal.JumpProcess.Synthesis
public import Kallenberg.Internal.JumpProcess.ReturnTimes
import all Kallenberg.Internal.PureJump.OptionalRates
import all Kallenberg.Internal.PureJump.BackwardDerivative
import all Kallenberg.Internal.PureJump.ClockFamilies
import all Kallenberg.Internal.JumpProcess.Synthesis
import all Kallenberg.Internal.JumpProcess.ReturnTimes

/-! # Nonexplosion of pure-jump laws from the backward equation Lemmas for [kallenberg2021], Theorem 13.4, converse direction: a pure-jump family with pointwise finite rate kernel and zero self-mass has nonexploding clock sums under every initial distribution.
-/

set_option linter.style.longFile 1700

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PureJump

/-! ### Exit times on the canonical path space -/

/-- The exit time from a fixed state is a stopping time for the filtration induced by the
coordinate process on `PureJumpPath S`, assuming measurable singletons. -/
private lemma isStoppingTime_exitTime {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] (j : S) :
    IsStoppingTime
      (Filtration.induced (fun (t : ℝ≥0) (y : PureJumpPath S) ↦ y.1 t)
        Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply)
      (fun y : PureJumpPath S ↦ exitTime j y.1) := by
  intro t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (PureJumpPath S)) :=
    Filtration.induced (fun (s : ℝ≥0) (y : PureJumpPath S) ↦ y.1 s)
      Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply
  have hXad : Adapted 𝓕 (fun (s : ℝ≥0) (y : PureJumpPath S) ↦ y.1 s) :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff
      (fun s => Kallenberg.Internal.JumpProcess.measurable_pureJumpPath_apply (S := S) s)).1 le_rfl
  let Dset : Set ℝ≥0 := {u | u ∈ insert t rationalTimes ∧ 0 < u ∧ u ≤ t}
  have hSc : Dset.Countable := (countable_rationalTimes.insert t).mono fun _ h => h.1
  let U : Set (PureJumpPath S) := ⋃ u : Dset, {y : PureJumpPath S | y.1 u.1 ≠ j}
  have hset : {y : PureJumpPath S | exitTime j y.1 ≤ (t : WithTop ℝ≥0)} =
      {y : PureJumpPath S | y.1 0 ≠ j} ∪ U := by
    ext y
    constructor
    · intro hy
      change exitTime j y.1 ≤ (t : WithTop ℝ≥0) at hy
      rw [exitTime_le_coe_iff y.2 (j := j) dense_rationalTimes t] at hy
      rcases hy with h | ⟨u, hu, hpos, hle, hne⟩
      · exact Or.inl h
      · refine Or.inr ?_
        exact Set.mem_iUnion.2 ⟨⟨u, hu, hpos, hle⟩, hne⟩
    · intro hy
      change exitTime j y.1 ≤ (t : WithTop ℝ≥0)
      rw [exitTime_le_coe_iff y.2 (j := j) dense_rationalTimes t]
      rcases hy with h | hu
      · exact Or.inl h
      · rw [Set.mem_iUnion] at hu
        rcases hu with ⟨u, hne⟩
        exact Or.inr ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, hne⟩
  change MeasurableSet[𝓕 t] {y : PureJumpPath S | exitTime j y.1 ≤ (t : WithTop ℝ≥0)}
  rw [hset]
  have h0 : MeasurableSet[𝓕 t] {y : PureJumpPath S | y.1 0 ≠ j} := by
    have h := (hXad 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t)) le_rfl
    exact (measurableSet_singleton j).compl.preimage h
  have hU : MeasurableSet[𝓕 t] U := by
    have : Countable Dset := Set.countable_coe_iff.2 hSc
    refine MeasurableSet.iUnion fun u => ?_
    have h := (hXad u.1).mono (𝓕.mono u.2.2.2) le_rfl
    exact (measurableSet_singleton j).compl.preimage h
  exact h0.union hU

/-! ### Optional rate kernel from a pure-jump family and the exit-time rate formula -/

/-- A pure-jump family whose rate kernel is computed from the exit time of the initial state
supplies an optional rate kernel, with the exit time as the optional first jump. -/
private theorem hasOptionalRateKernel_of_isPureJumpFamily_exitTime
    {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} {α : Kernel S S}
    (hQ : IsPureJumpFamily μ Q)
    (hα : ∀ x B, MeasurableSet B →
      α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
        Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B}) :
    HasOptionalRateKernel.{v, v} μ α := by
  have : IsMarkovKernel Q := Kallenberg.Internal.JumpProcess.isMarkovKernel_of_isPureJumpFamily hQ
  refine ⟨hQ.isTransitionSemigroup, fun x => ?_⟩
  let Ω := PureJumpPath S
  let m : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Q x
  let 𝓕 : Filtration ℝ≥0 m := coordinateFiltration S
  let X : ℝ≥0 → Ω → S := fun t y => y.1 t
  let τ : Ω → WithTop ℝ≥0 := fun y => exitTime x y.1
  refine ⟨Ω, m, P, 𝓕, X, τ, inferInstance, ?_, ?_, ?_, ?_⟩
  · exact hasTransitionKernels_coordinateFiltration hQ x
  · filter_upwards [ae_apply_zero_eq_of_isPureJumpFamily hQ x] with y hy
    exact ⟨hy, y.2, Kallenberg.Internal.JumpProcess.exitTime_eq_jumpTime_one_of_eq y.2 hy⟩
  · exact isStoppingTime_exitTime x
  · intro B hB
    rw [hα x B hB]
    have hset : {y : PureJumpPath S | τ y ≠ ⊤ ∧ X ((τ y).untopD 0) y ∈ B} =
        {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} := by
      ext y
      constructor
      · rintro ⟨hne, hmem⟩
        change exitTime x y.1 ≠ ⊤ at hne
        change y.1 ((exitTime x y.1).untopD 0) ∈ B at hmem
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
        refine ⟨t, ht.symm, ?_⟩
        have hun : (exitTime x y.1).untopD (0 : ℝ≥0) = t := by
          rw [← ht]
          exact WithTop.untopD_coe (0 : ℝ≥0) t
        rwa [hun] at hmem
      · rintro ⟨t, ht, hmem⟩
        refine ⟨?_, ?_⟩
        · change exitTime x y.1 ≠ ⊤
          rw [ht]
          exact WithTop.coe_ne_top
        · change y.1 ((exitTime x y.1).untopD 0) ∈ B
          have hun : (exitTime x y.1).untopD (0 : ℝ≥0) = t := by
            rw [ht]
            exact WithTop.untopD_coe (0 : ℝ≥0) t
          rwa [hun]
    change (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
      Q x {y : PureJumpPath S | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B} =
      (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
        Q x {y : PureJumpPath S | τ y ≠ ⊤ ∧ X ((τ y).untopD 0) y ∈ B}
    rw [hset]

/-! ### The Laplace transform of the total holding sum -/

section FixedPoint

variable {S : Type*} [MeasurableSpace S] {α : Kernel S S}

/-- The clock sequence shifted by one step. -/
private abbrev tailClock (g : ℕ → ℝ) : ℕ → ℝ := fun k ↦ g (k + 1)

private lemma measurable_tailClock : Measurable (tailClock : (ℕ → ℝ) → ℕ → ℝ) :=
  measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1)

/-- The total holding sum of a chain-clock pair. -/
private noncomputable def holdingTotal (α : Kernel S S) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ

/-- The function `u ↦ e^{-u}` on `[0, ∞]`, with `e^{-∞} = 0`. -/
private noncomputable def expNegTime (u : ℝ≥0∞) : ℝ≥0∞ :=
  if u = ⊤ then 0 else ENNReal.ofReal (Real.exp (-u.toReal))

/-- The exponential of minus the total holding sum. -/
private noncomputable def expHolding (α : Kernel S S) (p : (ℕ → S) × (ℕ → ℝ)) : ℝ≥0∞ :=
  expNegTime (holdingTotal α p)

private lemma measurable_holdingTotal (α : Kernel S S) : Measurable (holdingTotal α) := by
  unfold holdingTotal
  refine Measurable.tsum fun n => ?_
  have hg : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => ENNReal.ofReal (p.2 n) :=
    ((measurable_pi_apply n).comp measurable_snd).ennreal_ofReal
  have hr : Measurable fun p : (ℕ → S) × (ℕ → ℝ) => α (p.1 n) Set.univ :=
    (α.measurable_coe MeasurableSet.univ).comp ((measurable_pi_apply n).comp measurable_fst)
  exact hg.div hr

private lemma measurable_expNegTime : Measurable expNegTime := by
  unfold expNegTime
  refine Measurable.ite (measurableSet_singleton ⊤) measurable_const ?_
  exact (Real.measurable_exp.comp (measurable_neg.comp measurable_id.ennreal_toReal)).ennreal_ofReal

private lemma measurable_expHolding (α : Kernel S S) : Measurable (expHolding α) :=
  measurable_expNegTime.comp (measurable_holdingTotal α)

private lemma expNegTime_add (u v : ℝ≥0∞) :
    expNegTime (u + v) = expNegTime u * expNegTime v := by
  unfold expNegTime
  by_cases hu : u = ⊤
  · subst hu
    simp
  · by_cases hv : v = ⊤
    · subst hv
      simp
    · have huv : u + v ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hu, hv⟩
      simp only [hu, hv, huv, ↓reduceIte, ENNReal.toReal_add hu hv, neg_add,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private lemma expNegTime_le_one (u : ℝ≥0∞) : expNegTime u ≤ 1 := by
  unfold expNegTime
  split_ifs with hu
  · exact zero_le
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr ENNReal.toReal_nonneg

private lemma expHolding_le_one (α : Kernel S S) (p : (ℕ → S) × (ℕ → ℝ)) :
    expHolding α p ≤ 1 :=
  expNegTime_le_one _

private lemma holdingTotal_zero_add (α : Kernel S S) (p : (ℕ → S) × (ℕ → ℝ)) :
    holdingTotal α p =
      ENNReal.ofReal (p.2 0) / α (p.1 0) Set.univ +
        holdingTotal α (shiftPath 1 p.1, tailClock p.2) := by
  unfold holdingTotal
  rw [tsum_eq_zero_add' ENNReal.summable]
  rfl

private lemma expHolding_shift_eq (α : Kernel S S) (p : (ℕ → S) × (ℕ → ℝ)) {x : S}
    (hp0 : p.1 0 = x) :
    expHolding α p =
      expNegTime (ENNReal.ofReal (p.2 0) / α x Set.univ) *
        expHolding α (shiftPath 1 p.1, tailClock p.2) := by
  unfold expHolding
  rw [holdingTotal_zero_add α p, expNegTime_add, hp0]

private lemma chainClockLaw_dirac_eq_prod (α : Kernel S S) (x : S) :
    chainClockLaw α (Measure.dirac x) = (α.jumpKernel.pathKernel x).prod Kallenberg.Internal.JumpProcess.clockExpLaw := by
  rw [chainClockLaw, Measure.dirac_bind (Kernel.measurable _)]
  rfl

private lemma ae_pathKernel_zero [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ]
    (x : S) : ∀ᵐ w ∂κ.pathKernel x, w 0 = x := by
  have hmap : (κ.pathKernel x).map (fun w ↦ w 0) = Measure.dirac x := by
    rw [Kallenberg.Internal.Markov.map_eval_pathKernel κ 0 x, pow_zero]
    exact Kernel.id_apply x
  have hae : ∀ᵐ z ∂((κ.pathKernel x).map (fun w ↦ w 0)), z = x := by
    rw [hmap]
    have hset : MeasurableSet {z : S | z = x} := by
      have : {z : S | z = x} = {x} := by ext z; simp
      rw [this]
      exact measurableSet_singleton x
    exact (ae_dirac_iff hset).2 rfl
  exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable hae

private lemma measurable_shiftPath_one {S : Type*} [MeasurableSpace S] :
    Measurable (shiftPath 1 : (ℕ → S) → ℕ → S) :=
  Measurable.of_eval fun s => measurable_pi_apply (s + 1)

private lemma map_shiftPath_pathKernel {κ : Kernel S S} [IsMarkovKernel κ] (x : S) :
    (κ.pathKernel x).map (shiftPath 1) = (κ x).bind κ.pathKernel := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_shiftPath_one hA,
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  simpa using Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage (κ := κ) x 1 hA

private lemma map_tailClock_clockExpLaw : Kallenberg.Internal.JumpProcess.clockExpLaw.map tailClock = Kallenberg.Internal.JumpProcess.clockExpLaw := by
  have hm := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => (expMeasure (1 : ℝ) : Measure ℝ))
    (f := fun k : ℕ => k + 1) Nat.succ_injective
  simpa [Kallenberg.Internal.JumpProcess.clockExpLaw, tailClock] using hm

private lemma map_splitClock_clockExpLaw :
    Kallenberg.Internal.JumpProcess.clockExpLaw.map (fun g : ℕ → ℝ ↦ (g 0, tailClock g)) =
      (expMeasure (1 : ℝ)).prod Kallenberg.Internal.JumpProcess.clockExpLaw := by
  let S0 : Set ℕ := {0}
  let T : Set ℕ := {k : ℕ | 0 < k}
  have hdisj : Disjoint S0 T := by
    rw [Set.disjoint_left]
    intro a haS haT
    simp only [S0, T, Set.mem_singleton_iff, Set.mem_ofPred_eq] at haS haT
    omega
  have hbase : iIndepFun (fun (k : ℕ) (g : ℕ → ℝ) ↦ g k) Kallenberg.Internal.JumpProcess.clockExpLaw :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x)
      (P := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) (fun _ ↦ measurable_id)
  have h := hbase.indepFun_set S0 T hdisj (fun k ↦ measurable_pi_apply k)
  have hleft : Measurable fun t : S0 → ℝ ↦ t ⟨0, by simp [S0]⟩ := measurable_pi_apply _
  have hright : Measurable fun t : T → ℝ ↦ fun k : ℕ ↦ t ⟨k + 1, by simp [T]⟩ :=
    measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have h0 : Kallenberg.Internal.JumpProcess.clockExpLaw.map (fun g : ℕ → ℝ ↦ g 0) = expMeasure (1 : ℝ) := by
    simpa [Kallenberg.Internal.JumpProcess.clockExpLaw] using Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ (expMeasure (1 : ℝ) : Measure ℝ)) 0
  have hind' : IndepFun (fun g : ℕ → ℝ ↦ g 0) tailClock Kallenberg.Internal.JumpProcess.clockExpLaw := by
    simpa [Function.comp_def, tailClock] using h.comp hleft hright
  have hmap' := hind'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_tailClock.aemeasurable
  rw [hmap', h0, map_tailClock_clockExpLaw]

/-- First-step decomposition of the Laplace transform of the total holding sum along the
chain-clock law, in terms of the jump kernel. -/
private lemma chainLaplace_step [MeasurableSingletonClass S] (α : Kernel S S) (x : S) :
    (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))) =
      (∫⁻ a, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) *
        ∫⁻ y, (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y))) ∂(α.jumpKernel x) := by
  let K := α.jumpKernel
  have : IsMarkovKernel K := inferInstance
  let ymap : (ℕ → S) → (ℕ → S) := shiftPath 1
  let gmap : (ℕ → ℝ) → ℝ × (ℕ → ℝ) := fun g ↦ (g 0, tailClock g)
  let pMap : (ℕ → S) × (ℕ → ℝ) → (ℕ → S) × (ℝ × (ℕ → ℝ)) := Prod.map ymap gmap
  let F : (ℕ → S) × (ℝ × (ℕ → ℝ)) → ℝ≥0∞ :=
    fun q ↦ expNegTime (ENNReal.ofReal q.2.1 / α x Set.univ) * expHolding α (q.1, q.2.2)
  have hF_meas : Measurable F := by
    have h1 : Measurable fun q : (ℕ → S) × (ℝ × (ℕ → ℝ)) => ENNReal.ofReal q.2.1 :=
      (measurable_fst.comp measurable_snd).ennreal_ofReal
    have h2 : Measurable fun q : (ℕ → S) × (ℝ × (ℕ → ℝ)) => expHolding α (q.1, q.2.2) :=
      (measurable_expHolding α).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact (measurable_expNegTime.comp (h1.div measurable_const)).mul h2
  have hymap_meas : Measurable ymap := measurable_shiftPath_one
  have hgmap_meas : Measurable gmap :=
    (measurable_pi_apply 0).prodMk measurable_tailClock
  have hpMap_meas : Measurable pMap := hymap_meas.prodMap hgmap_meas
  have hcongr : (fun p ↦ expHolding α p) =ᵐ[chainClockLaw α (Measure.dirac x)]
      fun p ↦ F (pMap p) := by
    rw [chainClockLaw_dirac_eq_prod]
    have hae0 : ∀ᵐ w ∂(K.pathKernel x), w 0 = x := ae_pathKernel_zero x
    have hfst : ((K.pathKernel x).prod Kallenberg.Internal.JumpProcess.clockExpLaw).map Prod.fst = K.pathKernel x := by
      rw [Measure.map_fst_prod]
      simp
    have hae_prod : ∀ᵐ p ∂((K.pathKernel x).prod Kallenberg.Internal.JumpProcess.clockExpLaw), p.1 0 = x := by
      refine ae_of_ae_map (μ := ((K.pathKernel x).prod Kallenberg.Internal.JumpProcess.clockExpLaw)) (f := Prod.fst)
        (p := fun w => w 0 = x) measurable_fst.aemeasurable ?_
      rwa [hfst]
    filter_upwards [hae_prod] with p hp0
    rw [expHolding_shift_eq α p hp0]
    rfl
  have ha_meas : Measurable fun a : ℝ => expNegTime (ENNReal.ofReal a / α x Set.univ) :=
    measurable_expNegTime.comp (measurable_id.ennreal_ofReal.div measurable_const)
  have hinner_meas : Measurable fun w : ℕ → S =>
      ∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw :=
    (measurable_expHolding α).lintegral_prod_right' (ν := Kallenberg.Internal.JumpProcess.clockExpLaw)
  calc
    ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))
        = ∫⁻ p, F (pMap p) ∂(chainClockLaw α (Measure.dirac x)) :=
          lintegral_congr_ae hcongr
    _ = ∫⁻ q, F q ∂((chainClockLaw α (Measure.dirac x)).map pMap) :=
          (lintegral_map hF_meas hpMap_meas).symm
    _ = ∫⁻ q, F q ∂(((K.pathKernel x).map ymap).prod (Kallenberg.Internal.JumpProcess.clockExpLaw.map gmap)) := by
          rw [chainClockLaw_dirac_eq_prod,
            Measure.map_prod_map _ _ hymap_meas hgmap_meas]
    _ = ∫⁻ w, ∫⁻ r, F (w, r) ∂(Kallenberg.Internal.JumpProcess.clockExpLaw.map gmap) ∂((K.pathKernel x).map ymap) := by
          rw [lintegral_prod F hF_meas.aemeasurable]
    _ = ∫⁻ w, ∫⁻ r, F (w, r) ∂((expMeasure (1 : ℝ)).prod Kallenberg.Internal.JumpProcess.clockExpLaw)
          ∂((K x).bind K.pathKernel) := by
          rw [map_shiftPath_pathKernel, map_splitClock_clockExpLaw]
    _ = ∫⁻ w, (∫⁻ a, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) *
          (∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw) ∂((K x).bind K.pathKernel) := by
          refine lintegral_congr fun w => ?_
          exact lintegral_prod_mul (μ := expMeasure (1 : ℝ)) (ν := Kallenberg.Internal.JumpProcess.clockExpLaw)
            (f := fun a : ℝ => expNegTime (ENNReal.ofReal a / α x Set.univ))
            (g := fun g : ℕ → ℝ => expHolding α (w, g))
            ha_meas.aemeasurable
            ((measurable_expHolding α).comp (measurable_const.prodMk measurable_id)).aemeasurable
    _ = (∫⁻ a, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) *
          ∫⁻ w, (∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw) ∂((K x).bind K.pathKernel) := by
          rw [lintegral_const_mul _ hinner_meas]
    _ = (∫⁻ a, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) *
          ∫⁻ y, (∫⁻ w, ∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw ∂(K.pathKernel y)) ∂(K x) := by
          rw [Measure.lintegral_bind (μ := K.pathKernel)
            (f := fun w => ∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw)
            (Kernel.aemeasurable K.pathKernel) hinner_meas.aemeasurable]
    _ = (∫⁻ a, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) *
          ∫⁻ y, (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y))) ∂(K x) := by
          congr 1
          refine lintegral_congr fun y => ?_
          rw [chainClockLaw_dirac_eq_prod,
            ← lintegral_prod (f := expHolding α) (μ := K.pathKernel y) (ν := Kallenberg.Internal.JumpProcess.clockExpLaw)
              (measurable_expHolding α).aemeasurable]

private lemma lintegral_expNeg_div {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    ∫⁻ a : ℝ, expNegTime (ENNReal.ofReal a / c) ∂(expMeasure (1 : ℝ)) =
      ENNReal.ofReal (c.toReal / (1 + c.toReal)) := by
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0 hctop
  have hae : ∀ᵐ a ∂(expMeasure (1 : ℝ)), 0 ≤ a :=
    Kallenberg.Internal.JumpProcess.ae_nonneg_expMeasure 1
  have hcongr : (fun a : ℝ => expNegTime (ENNReal.ofReal a / c)) =ᵐ[expMeasure (1 : ℝ)]
      fun a : ℝ => ENNReal.ofReal (Real.exp (-((c.toReal)⁻¹ * a))) := by
    filter_upwards [hae] with a ha
    have hdiv : ENNReal.ofReal a / c = ENNReal.ofReal (a / c.toReal) := by
      have hc : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hctop).symm
      conv_lhs => rw [hc]
      rw [← ENNReal.ofReal_div_of_pos hcpos]
    have hto : (ENNReal.ofReal (a / c.toReal)).toReal = a / c.toReal :=
      ENNReal.toReal_ofReal (div_nonneg ha hcpos.le)
    rw [hdiv]
    simp only [expNegTime, ENNReal.ofReal_ne_top, ↓reduceIte, hto]
    congr 1
    rw [div_eq_inv_mul]
  rw [lintegral_congr_ae hcongr]
  have hb : 0 < (c.toReal)⁻¹ := inv_pos.2 hcpos
  have hint : Integrable (fun a : ℝ => Real.exp (-((c.toReal)⁻¹ * a))) (expMeasure (1 : ℝ)) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hae] with a ha
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb.le ha))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (hae.mono fun a _ => (Real.exp_pos _).le)]
  rw [Kallenberg.Internal.JumpProcess.integral_exp_neg_expMeasure one_pos hb.le]
  congr 1
  field_simp
  ring

private lemma lintegral_jumpKernel {α : Kernel S S} (hfin : α.IsPointwiseFinite) {x : S}
    (hc0 : α x Set.univ ≠ 0) (f : S → ℝ≥0∞) :
    ∫⁻ y, f y ∂(α.jumpKernel x) = (α x Set.univ)⁻¹ * ∫⁻ y, f y ∂α x := by
  have hK : α.jumpKernel x = (α x Set.univ)⁻¹ • α x := by
    unfold Kernel.jumpKernel
    simp [hc0, ne_of_lt (hfin x)]
  rw [hK, lintegral_smul_measure, smul_eq_mul]

private lemma measurable_lintegral_expHolding (α : Kernel S S) :
    Measurable fun y : S => ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y)) := by
  have hinner : Measurable fun w : ℕ → S =>
      ∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw :=
    (measurable_expHolding α).lintegral_prod_right' (ν := Kallenberg.Internal.JumpProcess.clockExpLaw)
  have h := hinner.lintegral_kernel (κ := α.jumpKernel.pathKernel)
  have hfun : (fun y : S => ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y)))
      = fun y : S => ∫⁻ w, (∫⁻ g, expHolding α (w, g) ∂Kallenberg.Internal.JumpProcess.clockExpLaw)
          ∂(α.jumpKernel.pathKernel y) := by
    funext y
    rw [chainClockLaw_dirac_eq_prod,
      lintegral_prod (f := expHolding α) (μ := α.jumpKernel.pathKernel y) (ν := Kallenberg.Internal.JumpProcess.clockExpLaw)
        (measurable_expHolding α).aemeasurable]
  rw [hfun]
  exact h

private lemma expMeasure_one_Iic_zero : expMeasure (1 : ℝ) (Set.Iic (0 : ℝ)) = 0 := by
  have h := ofReal_cdf (expMeasure (1 : ℝ)) (0 : ℝ)
  rw [cdf_expMeasure_eq one_pos (0 : ℝ)] at h
  simpa using h.symm

private lemma ae_pos_expMeasure_one : ∀ᵐ a : ℝ ∂(expMeasure (1 : ℝ)), 0 < a := by
  have hbad : expMeasure (1 : ℝ) {a : ℝ | a ≤ 0} = 0 := by
    simpa [Set.Iic_def] using expMeasure_one_Iic_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with a ha
  exact not_le.1 ha

private lemma chainLaplace_fixed [MeasurableSingletonClass S] (α : Kernel S S)
    (hfin : α.IsPointwiseFinite) (x : S) :
    (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))) =
      (1 + α x Set.univ)⁻¹ *
        ∫⁻ y, (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y))) ∂α x := by
  rw [chainLaplace_step α x]
  have hI_meas : Measurable fun y : S =>
      ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y)) :=
    measurable_lintegral_expHolding α
  by_cases hc0 : α x Set.univ = 0
  · have hαx : α x = 0 := Measure.measure_univ_eq_zero.1 hc0
    have hfac : (∫⁻ a : ℝ, expNegTime (ENNReal.ofReal a / α x Set.univ) ∂(expMeasure (1 : ℝ))) = 0 := by
      rw [hc0]
      have hae : ∀ᵐ a ∂(expMeasure (1 : ℝ)), 0 ≤ a :=
        Kallenberg.Internal.JumpProcess.ae_nonneg_expMeasure 1
      have hzero : (fun a : ℝ => expNegTime (ENNReal.ofReal a / (0 : ℝ≥0∞))) =ᵐ[expMeasure (1 : ℝ)] 0 := by
        filter_upwards [ae_pos_expMeasure_one] with a ha
        have htop : ENNReal.ofReal a / (0 : ℝ≥0∞) = ⊤ :=
          ENNReal.div_zero (ENNReal.ofReal_pos.2 ha).ne'
        simp [expNegTime, htop]
      rw [lintegral_congr_ae hzero]
      simp
    rw [hfac, zero_mul, hαx]
    simp
  · have hctop : α x Set.univ ≠ ⊤ := ne_of_lt (hfin x)
    rw [lintegral_expNeg_div hc0 hctop,
      lintegral_jumpKernel hfin hc0 _]
    have hmul : ENNReal.ofReal ((α x Set.univ).toReal / (1 + (α x Set.univ).toReal)) *
        (α x Set.univ)⁻¹ = (1 + α x Set.univ)⁻¹ := by
      have h1 : ENNReal.ofReal (α x Set.univ).toReal = α x Set.univ := ENNReal.ofReal_toReal hctop
      have h2 : ENNReal.ofReal (1 + (α x Set.univ).toReal) = 1 + α x Set.univ := by
        rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hctop]
      have hpos : (0 : ℝ) < 1 + (α x Set.univ).toReal := by
        linarith [ENNReal.toReal_nonneg (a := α x Set.univ)]
      have h3 : ENNReal.ofReal ((α x Set.univ).toReal / (1 + (α x Set.univ).toReal)) =
          α x Set.univ * (1 + α x Set.univ)⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos hpos, h1, h2, div_eq_mul_inv]
      calc
        ENNReal.ofReal ((α x Set.univ).toReal / (1 + (α x Set.univ).toReal)) *
            (α x Set.univ)⁻¹
            = (α x Set.univ * (1 + α x Set.univ)⁻¹) * (α x Set.univ)⁻¹ := by rw [h3]
        _ = α x Set.univ * (α x Set.univ)⁻¹ * (1 + α x Set.univ)⁻¹ := by rw [mul_right_comm]
        _ = 1 * (1 + α x Set.univ)⁻¹ := by rw [ENNReal.mul_inv_cancel hc0 hctop]
        _ = (1 + α x Set.univ)⁻¹ := one_mul _
    rw [← mul_assoc, hmul]

/-- The Laplace transform of the total holding sum started from a state, as a real number. -/
private noncomputable def chainLaplaceReal (α : Kernel S S) (x : S) : ℝ :=
  (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))).toReal

private lemma measurable_chainLaplaceReal (α : Kernel S S) :
    Measurable (chainLaplaceReal α) :=
  (measurable_lintegral_expHolding α).ennreal_toReal

private lemma chainLaplaceReal_nonneg (α : Kernel S S) (x : S) :
    0 ≤ chainLaplaceReal α x :=
  ENNReal.toReal_nonneg

private lemma chainLaplaceReal_le_one (α : Kernel S S) (x : S) :
    chainLaplaceReal α x ≤ 1 := by
  unfold chainLaplaceReal
  have hprob : IsProbabilityMeasure (chainClockLaw α (Measure.dirac x)) := by
    rw [chainClockLaw_dirac_eq_prod]
    infer_instance
  have h : ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x)) ≤ 1 := by
    calc ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))
        ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂(chainClockLaw α (Measure.dirac x)) :=
          lintegral_mono fun p => expHolding_le_one α p
      _ = 1 := by simp
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)

private lemma chainLaplaceReal_fixed [MeasurableSingletonClass S] (α : Kernel S S)
    (hfin : α.IsPointwiseFinite) (x : S) :
    chainLaplaceReal α x =
      (1 + (α x Set.univ).toReal)⁻¹ * ∫ y, chainLaplaceReal α y ∂α x := by
  let I : S → ℝ≥0∞ := fun y => ∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac y))
  have hI_meas : Measurable I := measurable_lintegral_expHolding α
  have hI_le : ∀ y, I y ≤ 1 := by
    intro y
    have hprob : IsProbabilityMeasure (chainClockLaw α (Measure.dirac y)) := by
      rw [chainClockLaw_dirac_eq_prod]
      infer_instance
    calc I y ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂(chainClockLaw α (Measure.dirac y)) :=
          lintegral_mono fun p => expHolding_le_one α p
      _ = 1 := by simp
  have hIfin : ∀ y, I y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (hI_le y)
  have hH_nonneg : ∀ y, 0 ≤ (I y).toReal := fun y => ENNReal.toReal_nonneg
  have hH_le : ∀ y, (I y).toReal ≤ 1 := fun y =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hI_le y)
  have hH_meas : Measurable fun y => (I y).toReal := hI_meas.ennreal_toReal
  have : IsFiniteMeasure (α x) := ⟨hfin x⟩
  have hint : Integrable (fun y => (I y).toReal) (α x) := by
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hH_nonneg y)]
    exact hH_le y
  have hJ : (∫⁻ y, I y ∂α x).toReal = ∫ y, (I y).toReal ∂α x := by
    have h := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hH_nonneg)
    have hcongr : (fun y => ENNReal.ofReal ((I y).toReal)) = fun y => I y := by
      funext y
      exact ENNReal.ofReal_toReal (hIfin y)
    rw [hcongr] at h
    have hint_nonneg : 0 ≤ ∫ y, (I y).toReal ∂α x :=
      integral_nonneg_of_ae (Eventually.of_forall hH_nonneg)
    have := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal hint_nonneg] at this
    exact this.symm
  have hfix := chainLaplace_fixed α hfin x
  have hto := congrArg ENNReal.toReal hfix
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_add ENNReal.one_ne_top (ne_of_lt (hfin x)), ENNReal.toReal_one] at hto
  rw [hJ] at hto
  exact hto

private lemma chainLaplaceReal_apply_eq_fixed [MeasurableSingletonClass S] (α : Kernel S S)
    (hfin : α.IsPointwiseFinite) (x : S) :
    ∫ y, (chainLaplaceReal α y - chainLaplaceReal α x) ∂α x = chainLaplaceReal α x := by
  have hfix := chainLaplaceReal_fixed α hfin x
  have hcne : (1 + (α x Set.univ).toReal) ≠ 0 := by positivity
  have hmul : (1 + (α x Set.univ).toReal) * chainLaplaceReal α x =
      ∫ y, chainLaplaceReal α y ∂α x := by
    rw [hfix, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
  have hmeas : Measurable (chainLaplaceReal α) := measurable_chainLaplaceReal α
  have hbdd : ∀ y, |chainLaplaceReal α y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (chainLaplaceReal_nonneg α y)]
    exact chainLaplaceReal_le_one α y
  have : IsFiniteMeasure (α x) := ⟨hfin x⟩
  have hint1 : Integrable (fun y => chainLaplaceReal α y) (α x) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hbdd y)
  have hint2 : Integrable (fun _ : S => chainLaplaceReal α x) (α x) :=
    integrable_const _
  have hsub : ∫ y, (chainLaplaceReal α y - chainLaplaceReal α x) ∂α x =
      ∫ y, chainLaplaceReal α y ∂α x - ∫ _ : S, chainLaplaceReal α x ∂α x :=
    integral_sub hint1 hint2
  have hconst : ∫ _ : S, chainLaplaceReal α x ∂α x =
      chainLaplaceReal α x * (α x Set.univ).toReal := by
    rw [integral_const, smul_eq_mul, measureReal_def, mul_comm]
  rw [hsub, hconst, ← hmul]
  ring

/-! ### The derivative at zero and the grid drift -/

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun δ : ℝ => (1 - Real.exp (-δ)) / δ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hderiv : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-1) 0 := by
    simpa using (hasDerivAt_neg' (x := (0 : ℝ))).exp
  have h := (hasDerivAt_iff_tendsto_slope).1 hderiv
  have h2 : Tendsto (slope (fun u : ℝ => Real.exp (-u)) 0) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) :=
    h.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
  have hneg : Tendsto (fun δ : ℝ => -((Real.exp (-δ) - 1) / δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h3 : Tendsto (fun δ : ℝ => -((Real.exp (-δ) - 1) / δ)) (𝓝[>] (0 : ℝ)) (𝓝 (-(-1))) := by
      refine h2.neg.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ _
      simp only [slope_def_field, neg_zero, Real.exp_zero, sub_zero]
    simpa using h3
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  field_simp
  ring

private lemma abs_transition_le {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    (hμ : Kernel.IsTransitionSemigroup μ) {f : S → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (t : ℝ≥0) (y : S) : |∫ z, f z ∂μ t y| ≤ C := by
  have : IsProbabilityMeasure (μ t y) := (hμ.isMarkovKernel t).isProbabilityMeasure y
  have h := norm_integral_le_of_norm_le_const (μ := μ t y) (f := f) (C := C)
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC z)
  simpa [Real.norm_eq_abs, measureReal_def, probReal_univ] using h

private lemma abs_generator_integral_le {S : Type*} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hfin : α.IsPointwiseFinite) {f : S → ℝ} {C : ℝ} (hC : ∀ y, |f y| ≤ C)
    (s : ℝ≥0) (y : S) :
    |∫ w, ((∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)) ∂α y| ≤
      2 * C * (α y Set.univ).toReal := by
  have : IsFiniteMeasure (α y) := ⟨hfin y⟩
  have hbound : ∀ w, |(∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)| ≤ 2 * C := by
    intro w
    calc
      |(∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)|
          ≤ |∫ z, f z ∂μ s w| + |∫ z, f z ∂μ s y| := abs_sub _ _
      _ ≤ C + C := add_le_add (abs_transition_le hμ hC s w) (abs_transition_le hμ hC s y)
      _ = 2 * C := by ring
  have h := norm_integral_le_of_norm_le_const (μ := α y)
    (f := fun w => (∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)) (C := 2 * C)
    (Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hbound w)
  calc
    |∫ w, ((∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)) ∂α y|
        = ‖∫ w, ((∫ z, f z ∂μ s w) - (∫ z, f z ∂μ s y)) ∂α y‖ :=
          (Real.norm_eq_abs _).symm
    _ ≤ (2 * C) * (α y).real Set.univ := h
    _ = 2 * C * (α y Set.univ).toReal := by rw [measureReal_def]

private lemma abs_transition_sub_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel.{u, v} μ α)
    (hfin : α.IsPointwiseFinite) {f : S → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) (x : S) (t : ℝ≥0) :
    |∫ z, f z ∂μ t x - f x| ≤ 2 * C * (α x Set.univ).toReal * (t : ℝ) := by
  have hEq := transition_eq_integral_generator hOR hf ⟨C, hC⟩ x t
  have hdiff : ∫ z, f z ∂μ t x - f x =
      ∫ u in (0 : ℝ)..(t : ℝ),
        (∫ y, ((∫ z, f z ∂μ u.toNNReal y) - ∫ z, f z ∂μ u.toNNReal x) ∂α x) := by
    rw [hEq]
    ring
  rw [hdiff]
  have hb (u : ℝ) :
      |(∫ y, ((∫ z, f z ∂μ u.toNNReal y) - ∫ z, f z ∂μ u.toNNReal x) ∂α x)| ≤
        2 * C * (α x Set.univ).toReal :=
    abs_generator_integral_le hOR.1 hfin hC u.toNNReal x
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
    (C := 2 * C * (α x Set.univ).toReal)
    (f := fun u : ℝ => ∫ y, ((∫ z, f z ∂μ u.toNNReal y) - ∫ z, f z ∂μ u.toNNReal x) ∂α x)
    (fun u _ => by simpa [Real.norm_eq_abs] using hb u)
  rw [Real.norm_eq_abs] at h
  simpa [sub_zero, abs_of_nonneg t.coe_nonneg] using h

private lemma abs_expNeg_transition_sub_le {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel.{u, v} μ α)
    (hfin : α.IsPointwiseFinite) {f : S → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y, |f y| ≤ C) (y : S) {δ : ℝ} (hδ : 0 < δ) :
    |Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y) - f y| ≤
      (2 * C * (α y Set.univ).toReal + C) * δ := by
  have hT := abs_transition_sub_le hOR hfin hf hC y δ.toNNReal
  have hδnn : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  rw [hδnn] at hT
  have hexp_le : Real.exp (-δ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos _
  have h1 : |Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y - f y)| ≤
      2 * C * (α y Set.univ).toReal * δ := by
    rw [abs_mul, abs_of_pos hexp_pos]
    calc
      Real.exp (-δ) * |∫ z, f z ∂μ δ.toNNReal y - f y|
          ≤ 1 * (2 * C * (α y Set.univ).toReal * δ) :=
            mul_le_mul hexp_le hT (abs_nonneg _) zero_le_one
      _ = 2 * C * (α y Set.univ).toReal * δ := one_mul _
  have h2 : |(1 - Real.exp (-δ)) * f y| ≤ C * δ := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-δ))]
    have hle : 1 - Real.exp (-δ) ≤ δ := by
      have := Real.add_one_le_exp (-δ)
      linarith
    have : 0 ≤ 1 - Real.exp (-δ) := by linarith
    have hfy := hC y
    have hfy' : |f y| ≤ C := hfy
    calc
      (1 - Real.exp (-δ)) * |f y| ≤ δ * C :=
        mul_le_mul hle hfy' (abs_nonneg _) hδ.le
      _ = C * δ := mul_comm _ _
  have hsplit : Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y) - f y =
      Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y - f y) - (1 - Real.exp (-δ)) * f y := by
    ring
  rw [hsplit]
  calc
    |Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y - f y) - (1 - Real.exp (-δ)) * f y|
        ≤ |Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y - f y)| +
          |(1 - Real.exp (-δ)) * f y| := abs_sub _ _
    _ ≤ 2 * C * (α y Set.univ).toReal * δ + C * δ := add_le_add h1 h2
    _ = (2 * C * (α y Set.univ).toReal + C) * δ := by ring

private lemma tendsto_expNeg_transition_sub_div {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel.{u, v} μ α)
    {f : S → ℝ} (hf : Measurable f) (y : S)
    (hderiv : HasDerivWithinAt (fun s : ℝ => ∫ z, f z ∂μ s.toNNReal y)
      (f y) (Set.Ici 0) 0) :
    Tendsto (fun δ : ℝ => (Real.exp (-δ) * (∫ z, f z ∂μ δ.toNNReal y) - f y) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hG0 : (∫ z, f z ∂μ (0 : ℝ).toNNReal y) = f y := by
    rw [Real.toNNReal_zero, hOR.1.zero, Kernel.id_apply]
    exact integral_dirac' f y hf.stronglyMeasurable
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    constructor
    · rintro ⟨hle, hne⟩
      exact lt_of_le_of_ne hle (Ne.symm hne)
    · intro hlt
      exact ⟨hlt.le, ne_of_gt hlt⟩
  have hslope : Tendsto (fun δ : ℝ => (∫ z, f z ∂μ δ.toNNReal y - f y) / δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (f y)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope).1 hderiv
    rw [hset] at h
    refine h.congr' (Eventually.of_forall fun δ => ?_)
    rw [slope_def_field, hG0]
    norm_num
  have hexp : Tendsto (fun δ : ℝ => Real.exp (-δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcont : Continuous fun δ : ℝ => Real.exp (-δ) := Real.continuous_exp.comp continuous_neg
    simpa using hcont.continuousAt (x := (0 : ℝ)) |>.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun δ : ℝ => Real.exp (-δ) *
      ((∫ z, f z ∂μ δ.toNNReal y - f y) / δ)) (𝓝[>] (0 : ℝ)) (𝓝 (1 * f y)) :=
    hexp.mul hslope
  have h2 : Tendsto (fun δ : ℝ => (1 - Real.exp (-δ)) / δ * f y)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 * f y)) := by
    simpa using tendsto_one_sub_exp_neg_div.mul_const (f y)
  have h := h1.sub h2
  rw [show (1 : ℝ) * f y - 1 * f y = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := ne_of_gt hδ
  field_simp
  ring

private lemma abs_sum_indicator_compl_le {Ω : Type*} {F : ℕ → Ω → ℝ} {A : ℕ → Set Ω}
    (hanti : Antitone A) (hF : ∀ k ω, 0 ≤ F k ω ∧ F k ω ≤ 1) {N : ℕ} {ω : Ω} :
    |∑ k ∈ Finset.range N, ((A k)ᶜ.indicator (fun ω => F (k+1) ω - F k ω)) ω| ≤
      (A N)ᶜ.indicator (fun _ => (1 : ℝ)) ω := by
  by_cases hN : ω ∈ A N
  · have hzero : ∑ k ∈ Finset.range N,
        ((A k)ᶜ.indicator (fun ω => F (k+1) ω - F k ω)) ω = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkA : ω ∈ A k := hanti (Nat.le_of_lt (Finset.mem_range.1 hk)) hN
      rw [Set.indicator_of_notMem (by simpa using hkA)]
    rw [hzero, Set.indicator_of_notMem (by simpa using hN)]
    simp
  · classical
    have hex : ∃ k, ω ∉ A k := ⟨N, hN⟩
    let k0 := Nat.find hex
    have hk0_le : k0 ≤ N := Nat.find_min' hex hN
    have hk0 : ω ∉ A k0 := Nat.find_spec hex
    have hbefore : ∀ k < k0, ω ∈ A k := by
      intro k hk
      by_contra h
      exact absurd (Nat.find_min' hex h) (not_le.2 hk)
    have hafter : ∀ k, k0 ≤ k → ω ∉ A k := fun k hk hmem => hk0 (hanti hk hmem)
    have hsplit := Finset.sum_range_add
      (fun k => ((A k)ᶜ.indicator (fun ω => F (k+1) ω - F k ω)) ω) k0 (N - k0)
    rw [Nat.add_sub_cancel' hk0_le] at hsplit
    have hfirst : ∑ k ∈ Finset.range k0,
        ((A k)ᶜ.indicator (fun ω => F (k+1) ω - F k ω)) ω = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk_lt : k < k0 := Finset.mem_range.1 hk
      have hmem : ω ∈ A k := hbefore k hk_lt
      rw [Set.indicator_of_notMem (by simpa using hmem)]
    have hsecond : ∑ k ∈ Finset.range (N - k0),
        ((A (k0 + k))ᶜ.indicator (fun ω => F (k0 + k + 1) ω - F (k0 + k) ω)) ω =
        F N ω - F k0 ω := by
      have hcongr : ∀ k ∈ Finset.range (N - k0),
          ((A (k0 + k))ᶜ.indicator (fun ω => F (k0 + k + 1) ω - F (k0 + k) ω)) ω =
            F (k0 + k + 1) ω - F (k0 + k) ω := by
        intro k _
        have hnot : ω ∉ A (k0 + k) := hafter (k0 + k) (Nat.le_add_right _ _)
        rw [Set.indicator_of_mem (by simpa using hnot)]
      rw [Finset.sum_congr rfl hcongr]
      have hsub : ∑ k ∈ Finset.range (N - k0), (F (k0 + k + 1) ω - F (k0 + k) ω) =
          ∑ k ∈ Finset.range (N - k0),
            ((fun j => F (k0 + j) ω) (k + 1) - (fun j => F (k0 + j) ω) k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.add_assoc]
      rw [hsub, Finset.sum_range_sub (fun j => F (k0 + j) ω)]
      simp [Nat.add_sub_cancel' hk0_le]
    have hsum : ∑ k ∈ Finset.range N,
        ((A k)ᶜ.indicator (fun ω => F (k+1) ω - F k ω)) ω = F N ω - F k0 ω := by
      rw [hsplit, hfirst, zero_add, hsecond]
    rw [hsum, Set.indicator_of_mem (by simpa using hN)]
    rw [abs_le]
    have h1 := hF N ω
    have h2 := hF k0 ω
    constructor <;> linarith

private lemma finite_range_of_isPureJumpPath {S : Type*} {x : ℝ≥0 → S}
    (hx : IsPureJumpPath x) (T : ℝ≥0) :
    (x '' Set.Icc (0 : ℝ≥0) T).Finite := by
  obtain ⟨N, hN⟩ := Kallenberg.Internal.JumpProcess.exists_lt_jumpTime hx T
  refine (Set.finite_range (fun n : Fin N => x ((jumpTime x n.1).untopD 0))).subset ?_
  rintro y ⟨t, ht, rfl⟩
  obtain ⟨n, s, hs, hst, hlt, hxt⟩ := Kallenberg.Internal.JumpProcess.exists_jumpTime_eq_coe hx t
  have hnN : n < N := by
    by_contra h
    have hle : N ≤ n := le_of_not_gt h
    have hmono := Kallenberg.Internal.JumpProcess.jumpTime_mono x hle
    have h1 : jumpTime x N ≤ (t : WithTop ℝ≥0) :=
      hmono.trans (hs ▸ WithTop.coe_le_coe.2 hst)
    exact absurd h1 (not_le.2 (lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hN))
  refine ⟨⟨n, hnN⟩, ?_⟩
  have hs' : x ((jumpTime x n).untopD 0) = x s := by
    rw [hs]
    exact congrArg x (WithTop.untopD_coe (0 : ℝ≥0) s)
  change x ((jumpTime x n).untopD 0) = x t
  rw [hs', ← hxt]

private lemma tendsto_expNeg_transition_quotient_grid {S : Type v} [MeasurableSpace S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel.{u, v} μ α)
    (hH_meas : Measurable (chainLaplaceReal α)) (y : S)
    (hderiv : HasDerivWithinAt (fun s : ℝ => ∫ z, chainLaplaceReal α z ∂μ s.toNNReal y)
      (chainLaplaceReal α y) (Set.Ici 0) 0)
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => (Real.exp (-(T / (n : ℝ))) *
        (∫ z, chainLaplaceReal α z ∂μ (T / (n : ℝ)).toNNReal y) - chainLaplaceReal α y) /
        (T / (n : ℝ))) atTop (𝓝 0) := by
  have hD := tendsto_expNeg_transition_sub_div hOR hH_meas y hderiv
  have hratio : Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h : Tendsto (fun n : ℕ => T / (n : ℝ)) atTop (𝓝 0) :=
      Filter.Tendsto.div_atTop (f := fun _ : ℕ => T) (g := fun n : ℕ => (n : ℝ))
        tendsto_const_nhds h0
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using h
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_pos hT (Nat.cast_pos.2 hn)
  exact hD.comp hratio

private lemma exists_dense_time_of_isPureJumpPath {S : Type*} {x : ℝ≥0 → S}
    (hx : IsPureJumpPath x) {D : Set ℝ≥0} (hD : Dense D) {T t : ℝ≥0} (ht : t ≤ T)
    {p : S → Prop} (h : p (x t)) :
    ∃ q ∈ insert T D, q ≤ T ∧ p (x q) := by
  rcases ht.eq_or_lt with hEq | htlt
  · exact ⟨T, Set.mem_insert _ _, le_rfl, by rw [← hEq]; exact h⟩
  · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hx.eventually_right t)
    have hmin : t < min T u := lt_min htlt hu
    obtain ⟨q, hqD, htq, hqu⟩ := hD.exists_between hmin
    refine ⟨q, Set.mem_insert_of_mem _ hqD,
      le_of_lt (lt_of_lt_of_le hqu (min_le_left _ _)), ?_⟩
    rw [hsub ⟨htq, lt_of_lt_of_le hqu (min_le_right _ _)⟩]
    exact h

private theorem chainLaplaceReal_le_exp_neg [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel μ α)
    (hfin : α.IsPointwiseFinite) (x : S) {T : ℝ≥0} (hT : 0 < T) :
    chainLaplaceReal α x ≤ Real.exp (-(T : ℝ)) := by
  classical
  let H := chainLaplaceReal α
  have hH_meas : Measurable H := measurable_chainLaplaceReal α
  have hH_abs : ∀ y, |H y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (chainLaplaceReal_nonneg α y)]
    exact chainLaplaceReal_le_one α y
  have hH_bdd : ∃ C, ∀ y, |H y| ≤ C := ⟨1, hH_abs⟩
  have hH0 : ∀ y, HasDerivWithinAt (fun s : ℝ => ∫ z, H z ∂μ s.toNNReal y) (H y) (Set.Ici 0) 0 := by
    intro y
    have h := (hasDerivWithinAt_semigroup_of_hasOptionalRateKernel hOR hH_meas hH_bdd y).1 0
    have hμ0 : ∀ w, ∫ z, H z ∂μ 0 w = H w := by
      intro w
      rw [hOR.1.zero, Kernel.id_apply]
      exact integral_dirac' H w hH_meas.stronglyMeasurable
    have hderiv : (∫ w, ((∫ z, H z ∂μ 0 w) - ∫ z, H z ∂μ 0 y) ∂α y) = H y := by
      simp_rw [hμ0]
      exact chainLaplaceReal_apply_eq_fixed α hfin y
    rwa [hderiv] at h
  obtain ⟨Ω, m, P, 𝓕, X, τ, hP, hX, hj, hτ, hαeq⟩ := hOR.2 x
  have hPprob : IsProbabilityMeasure P := hP
  have hXm : ∀ t : ℝ≥0, Measurable (X t) := fun t => (hX.adapted t).mono (𝓕.le t) le_rfl
  have hXad : Adapted 𝓕 X := hX.adapted
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = x := hj.mono fun ω hω => hω.1
  have hj' : ∀ᵐ ω ∂P, IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x :=
    hj.mono fun ω hω => ⟨hω.2.1, hω.1⟩
  have hmapX (t : ℝ≥0) : P.map (X t) = μ t x := map_X_eq_transition hX hX0 t
  have hT_meas (t : ℝ≥0) : Measurable fun y => ∫ z, H z ∂μ t y :=
    (StronglyMeasurable.integral_kernel (κ := μ t) hH_meas.stronglyMeasurable).measurable
  have htransT : ∫ ω, H (X T ω) ∂P = ∫ z, H z ∂μ T x := by
    rw [← hmapX T, MeasureTheory.integral_map (hXm T).aemeasurable hH_meas.aestronglyMeasurable]
  have hH_X_int (t : ℝ≥0) : Integrable (fun ω => H (X t ω)) P :=
    Integrable.of_bound (hH_meas.comp (hXm t)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hH_abs (X t ω))
  let D : ℝ → S → ℝ := fun δ y =>
    (Real.exp (-δ) * (∫ z, H z ∂μ δ.toNNReal y) - H y) / δ
  have hD_meas (δ : ℝ) : Measurable (D δ) := by
    have h1 : Measurable fun y : S => Real.exp (-δ) * (∫ z, H z ∂μ δ.toNNReal y) - H y :=
      (measurable_const.mul (hT_meas δ.toNNReal)).sub hH_meas
    exact h1.div_const δ
  have hD_tendsto (y : S) :
      Tendsto (fun n : ℕ => D ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) y) atTop (𝓝 0) := by
    have h := tendsto_expNeg_transition_quotient_grid hOR hH_meas y (hH0 y) (T := (T : ℝ)) (by exact_mod_cast hT)
    exact h.comp (tendsto_add_atTop_nat 1)
  -- The dense-time events where the rate exceeds `M`
  let BM : ℕ → Set Ω := fun M =>
    ⋃ q ∈ {u : ℝ≥0 | u ∈ insert T rationalTimes ∧ u ≤ T},
      {ω | (M : ℝ≥0∞) < α (X q ω) Set.univ}
  have hBM_meas (M : ℕ) : MeasurableSet (BM M) := by
    have hc : ({u : ℝ≥0 | u ∈ insert T rationalTimes ∧ u ≤ T}).Countable :=
      (countable_rationalTimes.insert T).mono fun _ h => h.1
    refine MeasurableSet.biUnion hc fun q _ => ?_
    exact ((α.measurable_coe MeasurableSet.univ).comp (hXm q)) measurableSet_Ioi
  have hBM_anti : Antitone BM := by
    intro M M' hMM' ω hω
    simp only [BM, Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨q, hq, hgt⟩ := hω
    exact ⟨q, hq, lt_of_le_of_lt (by exact_mod_cast hMM') hgt⟩
  have hnull : P {ω : Ω | ¬ (IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x)} = 0 :=
    ae_iff.1 hj'
  have hBM_inter : (⋂ M : ℕ, BM M) ⊆ {ω : Ω | ¬ (IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x)} := by
    intro ω hω
    by_cases hgood : IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x
    · exfalso
      have hRfin : (fun t : ℝ≥0 => X t ω) '' Set.Icc (0 : ℝ≥0) T |>.Finite :=
        finite_range_of_isPureJumpPath hgood.1 T
      have hC : ∃ C : ℕ, ∀ y ∈ hRfin.toFinset, (α y Set.univ).toReal ≤ (C : ℝ) := by
        let fn : S → ℕ := fun y =>
          if hy : y ∈ hRfin.toFinset then ⌈(α y Set.univ).toReal⌉₊ else 0
        refine ⟨hRfin.toFinset.sup fn, fun y hy => ?_⟩
        have hfn : fn y = ⌈(α y Set.univ).toReal⌉₊ := by
          dsimp only [fn]
          rw [dite_eq_left hy]
        have h1 : ⌈(α y Set.univ).toReal⌉₊ ≤ hRfin.toFinset.sup fn := by
          rw [← hfn]
          exact Finset.le_sup (f := fn) hy
        have h2 : (α y Set.univ).toReal ≤ (⌈(α y Set.univ).toReal⌉₊ : ℝ) := Nat.le_ceil _
        exact h2.trans (by exact_mod_cast h1)
      obtain ⟨C, hC⟩ := hC
      have hnotmem : ω ∉ BM (C + 1) := by
        simp only [BM, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt]
        intro q hq
        have hqT : q ≤ T := hq.2
        have hXmem : X q ω ∈ hRfin.toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨q, ⟨(zero_le : (0 : ℝ≥0) ≤ q), hqT⟩, rfl⟩
        have hle : (α (X q ω) Set.univ).toReal ≤ ((C + 1 : ℕ) : ℝ) :=
          (hC (X q ω) hXmem).trans (by exact_mod_cast Nat.le_succ C)
        have hfin' : α (X q ω) Set.univ ≠ ⊤ := ne_of_lt (hfin _)
        rw [← ENNReal.ofReal_toReal hfin']
        exact ENNReal.ofReal_le_natCast.2 hle
      exact hnotmem (Set.mem_iInter.1 hω (C + 1))
    · exact hgood
  have hBM_tendsto : Tendsto (fun M : ℕ => P (BM M)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := BM)
      (fun M => (hBM_meas M).nullMeasurableSet) hBM_anti ⟨0, measure_ne_top _ _⟩
    have hzero : P (⋂ M : ℕ, BM M) = 0 := measure_mono_null hBM_inter hnull
    rw [hzero] at h
    simpa [Function.comp_def] using h
  -- The grid conventions
  let δn : ℕ → ℝ≥0 := fun n => T / ((n + 1 : ℕ) : ℝ≥0)
  let sn : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) * δn n
  let An : ℕ → ℕ → ℕ → Set Ω := fun M n k =>
    {ω | ∀ j ≤ k, α (X (sn n j) ω) Set.univ ≤ (M : ℝ≥0∞)}
  let Fn : ℕ → ℕ → Ω → ℝ := fun n k ω => Real.exp (-(sn n k : ℝ)) * H (X (sn n k) ω)
  let Sgrid : ℕ → ℕ → Ω → ℝ := fun M n ω => (δn n : ℝ) *
    ∑ k ∈ Finset.range (n + 1), (An M n k).indicator
      (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω
  have hδn_pos (n : ℕ) : (0 : ℝ) < (δn n : ℝ) := by
    dsimp only [δn]
    rw [NNReal.coe_div]
    have h1 : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact div_pos h1 h2
  have hδn_mul (n : ℕ) : (δn n : ℝ) * ((n + 1 : ℕ) : ℝ) = (T : ℝ) := by
    dsimp only [δn]
    rw [NNReal.coe_div, NNReal.coe_natCast]
    have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hsn_succ (n k : ℕ) : sn n (k + 1) = sn n k + δn n := by
    dsimp only [sn]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hsn_le (n k : ℕ) (hk : k ≤ n) : sn n k ≤ T := by
    dsimp only [sn, δn]
    calc (k : ℝ≥0) * (T / ((n + 1 : ℕ) : ℝ≥0))
        ≤ ((n + 1 : ℕ) : ℝ≥0) * (T / ((n + 1 : ℕ) : ℝ≥0)) := by
          refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0) ≤ δn n)
          exact_mod_cast (Nat.le_succ_of_le hk)
      _ = T := by
          field_simp [show ((n + 1 : ℕ) : ℝ≥0) ≠ 0 by positivity]
  have hsn_T (n : ℕ) : sn n (n + 1) = T := by
    dsimp only [sn, δn]
    rw [mul_div_cancel₀]
    exact_mod_cast (Nat.succ_ne_zero n)
  have hsn_zero (n : ℕ) : sn n 0 = 0 := by
    simp [sn]
  have hAn_anti (M n : ℕ) : Antitone (An M n) := by
    intro i j hij ω hω l hl
    exact hω l (le_trans hl hij)
  have hAn_meas_F (M n k : ℕ) : MeasurableSet[𝓕 (sn n k)] (An M n k) := by
    have hEq : An M n k =
        ⋂ j ∈ Finset.range (k + 1), {ω | α (X (sn n j) ω) Set.univ ≤ (M : ℝ≥0∞)} := by
      ext ω
      simp only [An, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h j hj; exact h j (Nat.lt_succ_iff.1 hj)
      · intro h j hj; exact h j (Nat.lt_succ_of_le hj)
    rw [hEq]
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hle : sn n j ≤ sn n k := by
      dsimp only [sn]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hjk) (zero_le : (0 : ℝ≥0) ≤ δn n)
    have hXj : Measurable[𝓕 (sn n k)] (X (sn n j)) :=
      (hXad (sn n j)).mono (𝓕.mono hle) le_rfl
    exact measurableSet_Iic.preimage ((α.measurable_coe MeasurableSet.univ).comp hXj)
  have hAn_meas (M n k : ℕ) : MeasurableSet (An M n k) :=
    (𝓕.le (sn n k)) _ (hAn_meas_F M n k)
  have hAn_sub (M n : ℕ) :
      (An M n (n + 1))ᶜ ⊆ BM M ∪ {ω : Ω | ¬ (IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x)} := by
    intro ω hω
    by_cases hgood : IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x
    · refine Or.inl ?_
      have hex : ∃ j ≤ n + 1, (M : ℝ≥0∞) < α (X (sn n j) ω) Set.univ := by
        change ¬ (∀ j ≤ n + 1, α (X (sn n j) ω) Set.univ ≤ (M : ℝ≥0∞)) at hω
        push Not at hω
        exact hω
      obtain ⟨j, hj, hgt⟩ := hex
      have hjT : sn n j ≤ T := by
        have hle : sn n j ≤ sn n (n + 1) := by
          dsimp only [sn]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) (zero_le : (0 : ℝ≥0) ≤ δn n)
        rwa [hsn_T n] at hle
      obtain ⟨q, hqmem, hqT, hqgt⟩ :=
        exists_dense_time_of_isPureJumpPath hgood.1 (D := rationalTimes) dense_rationalTimes
          (p := fun y => (M : ℝ≥0∞) < α y Set.univ) hjT hgt
      simp only [BM, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨q, ⟨hqmem, hqT⟩, hqgt⟩
    · exact Or.inr hgood
  have hF_bound (n k : ℕ) (ω : Ω) : 0 ≤ Fn n k ω ∧ Fn n k ω ≤ 1 := by
    have hexp_pos : 0 < Real.exp (-(sn n k : ℝ)) := Real.exp_pos _
    have hexp_le : Real.exp (-(sn n k : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact neg_nonpos.2 (sn n k).coe_nonneg
    have hH_nn := chainLaplaceReal_nonneg α (X (sn n k) ω)
    have hH_l1 := chainLaplaceReal_le_one α (X (sn n k) ω)
    refine ⟨mul_nonneg hexp_pos.le hH_nn, ?_⟩
    calc Real.exp (-(sn n k : ℝ)) * H (X (sn n k) ω)
        ≤ 1 * 1 := mul_le_mul hexp_le hH_l1 hH_nn zero_le_one
      _ = 1 := one_mul 1
  have hF0 (n : ℕ) : ∀ᵐ ω ∂P, Fn n 0 ω = H x := by
    filter_upwards [hX0] with ω hω
    simp [Fn, hsn_zero n, hω]
  have hFN (n : ℕ) : ∫ ω, Fn n (n + 1) ω ∂P =
      Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) := by
    have hfun : (fun ω => Fn n (n + 1) ω) =
        fun ω => Real.exp (-(T : ℝ)) * H (X T ω) := by
      funext ω
      dsimp only [Fn]
      rw [hsn_T n]
    rw [hfun, integral_const_mul, htransT]
  -- Grid term identity
  have hgrid_term (M n k : ℕ) (hk : k ≤ n) :
      ∫ ω in An M n k, (Fn n (k + 1) ω - Fn n k ω) ∂P =
        (δn n : ℝ) * ∫ ω in An M n k,
          Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω) ∂P := by
    have hle : sn n k ≤ sn n (k + 1) := by
      rw [hsn_succ]
      exact le_add_right le_rfl
    have hAmeas : MeasurableSet[𝓕 (sn n k)] (An M n k) := hAn_meas_F M n k
    have hAmeas' : MeasurableSet (An M n k) := hAn_meas M n k
    have htop : ∫ ω in An M n k, H (X (sn n (k + 1)) ω) ∂P =
        ∫ ω in An M n k, (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) ∂P := by
      rw [setIntegral_transition_eq hX hle hAmeas hH_meas hH_bdd]
      have hsub : sn n (k + 1) - sn n k = δn n := by
        rw [hsn_succ, add_tsub_cancel_left]
      rw [hsub]
      exact MeasureTheory.integral_map (hXm (sn n k)).aemeasurable
        (hT_meas (δn n)).aestronglyMeasurable
    have h1 : ∫ ω in An M n k, Fn n (k + 1) ω ∂P =
        Real.exp (-(sn n (k + 1) : ℝ)) *
          ∫ ω in An M n k, H (X (sn n (k + 1)) ω) ∂P := by
      dsimp only [Fn]
      rw [integral_const_mul]
    have h3 : ∫ ω in An M n k, Real.exp (-(sn n k : ℝ)) * H (X (sn n k) ω) ∂P =
        Real.exp (-(sn n k : ℝ)) * ∫ ω in An M n k, H (X (sn n k) ω) ∂P := by
      rw [integral_const_mul]
    have hint1 : Integrable (fun ω => Fn n (k + 1) ω) (P.restrict (An M n k)) := by
      have hb := (hF_bound n (k + 1))
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
      · dsimp only [Fn]
        exact ((measurable_const.mul (hH_meas.comp (hXm _))).aestronglyMeasurable)
      · dsimp only [Fn] at hb ⊢
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_bound n (k + 1) ω).1]
        exact (hF_bound n (k + 1) ω).2
    have hint2 : Integrable (fun ω => Fn n k ω) (P.restrict (An M n k)) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
      · dsimp only [Fn]
        exact ((measurable_const.mul (hH_meas.comp (hXm _))).aestronglyMeasurable)
      · dsimp only [Fn]
        rw [Real.norm_eq_abs, abs_of_nonneg (hF_bound n k ω).1]
        exact (hF_bound n k ω).2
    have hsub2 : ∫ ω in An M n k, (Fn n (k + 1) ω - Fn n k ω) ∂P =
        ∫ ω in An M n k, Fn n (k + 1) ω ∂P - ∫ ω in An M n k, Fn n k ω ∂P :=
      integral_sub hint1 hint2
    have hrxjs : ∫ ω in An M n k, Fn n k ω ∂P =
        Real.exp (-(sn n k : ℝ)) * ∫ ω in An M n k, H (X (sn n k) ω) ∂P := by
      rw [← h3]
    have htop_int : Integrable (fun ω => ∫ z, H z ∂μ (δn n) (X (sn n k) ω))
        (P.restrict (An M n k)) := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
      · exact ((hT_meas (δn n)).comp (hXm (sn n k))).aestronglyMeasurable
      · rw [Real.norm_eq_abs]
        exact abs_transition_le hOR.1 hH_abs (δn n) (X (sn n k) ω)
    have h4 : ∫ ω in An M n k, Fn n (k + 1) ω ∂P -
          ∫ ω in An M n k, Fn n k ω ∂P =
        Real.exp (-(sn n k : ℝ)) * ∫ ω in An M n k,
          (Real.exp (-(δn n : ℝ)) * (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) -
            H (X (sn n k) ω)) ∂P := by
      rw [h1, htop, hrxjs]
      have hse : (sn n (k + 1) : ℝ) = (sn n k : ℝ) + (δn n : ℝ) := by
        rw [hsn_succ, NNReal.coe_add]
      rw [hse, neg_add, Real.exp_add]
      have h2 : ∫ ω in An M n k, (Real.exp (-(δn n : ℝ)) *
            (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) - H (X (sn n k) ω)) ∂P =
          Real.exp (-(δn n : ℝ)) *
            ∫ ω in An M n k, (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) ∂P -
            ∫ ω in An M n k, H (X (sn n k) ω) ∂P := by
        rw [integral_sub (htop_int.const_mul _) (hH_X_int (sn n k)).integrableOn,
          integral_const_mul]
      rw [h2]
      ring
    have h5 : ∫ ω in An M n k,
          Real.exp (-(sn n k : ℝ)) * (Real.exp (-(δn n : ℝ)) *
            (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) - H (X (sn n k) ω)) ∂P =
        (δn n : ℝ) * ∫ ω in An M n k,
          Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω) ∂P := by
      have hcongr : (fun ω => Real.exp (-(sn n k : ℝ)) * (Real.exp (-(δn n : ℝ)) *
            (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) - H (X (sn n k) ω))) =
          fun ω => (δn n : ℝ) * (Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) := by
        funext ω
        dsimp only [D]
        rw [Real.toNNReal_coe]
        have hδne : (δn n : ℝ) ≠ 0 := ne_of_gt (hδn_pos n)
        rw [mul_div_assoc', mul_div_cancel₀ _ hδne]
      rw [hcongr, integral_const_mul]
    rw [hsub2, h4, ← integral_const_mul]
    exact h5
  -- Bound the off-stopping terms
  have hoff_bound (M n : ℕ) :
      |∫ ω, (∑ k ∈ Finset.range (n + 1),
          (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) ∂P| ≤
        (P (An M n (n + 1))ᶜ).toReal := by
    have hpt : ∀ ω, |∑ k ∈ Finset.range (n + 1),
        (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω| ≤
        (An M n (n + 1))ᶜ.indicator (fun _ => (1 : ℝ)) ω := fun ω =>
      abs_sum_indicator_compl_le (hAn_anti M n) (hF_bound n) (N := n + 1) (ω := ω)
    have hint : Integrable (fun ω => ∑ k ∈ Finset.range (n + 1),
        (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) P := by
      refine Integrable.of_bound ?_ (((n + 1 : ℕ) : ℝ) * 2) (Eventually.of_forall fun ω => ?_)
      · refine (Finset.measurable_sum _ fun k _ => ?_).aestronglyMeasurable
        refine Measurable.indicator ?_ (hAn_meas M n k).compl
        exact (measurable_const.mul (hH_meas.comp (hXm _))).sub
          (measurable_const.mul (hH_meas.comp (hXm _)))
      · rw [Real.norm_eq_abs]
        calc |∑ k ∈ Finset.range (n + 1),
              (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω|
            ≤ ∑ k ∈ Finset.range (n + 1),
              |(An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (n + 1), (2 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : ω ∈ An M n k
              · rw [Set.indicator_of_notMem (by simpa using hk), abs_zero]
                positivity
              · rw [Set.indicator_of_mem (by simpa using hk)]
                have hb1 := hF_bound n (k + 1) ω
                have hb2 := hF_bound n k ω
                rw [abs_le]
                constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
          _ = ((n + 1 : ℕ) : ℝ) * 2 := by simp
    have hind_int : Integrable ((An M n (n + 1))ᶜ.indicator (fun _ => (1 : ℝ))) P :=
      Integrable.of_bound
        (measurable_const.indicator (hAn_meas M n (n + 1)).compl).aestronglyMeasurable
        1 (Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ (An M n (n + 1))ᶜ <;> simp [hω])
    have h1 : |∫ ω, (∑ k ∈ Finset.range (n + 1),
        (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) ∂P| ≤
        ∫ ω, |∑ k ∈ Finset.range (n + 1),
          (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω| ∂P :=
      abs_integral_le_integral_abs
    have h2 : ∫ ω, |∑ k ∈ Finset.range (n + 1),
          (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω| ∂P ≤
        ∫ ω, (An M n (n + 1))ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂P := by
      refine integral_mono ?_ ?_ hpt
      · exact Integrable.abs hint
      · exact hind_int
    have h3 : ∫ ω, (An M n (n + 1))ᶜ.indicator (fun _ => (1 : ℝ)) ω ∂P =
        (P (An M n (n + 1))ᶜ).toReal := by
      rw [integral_indicator_const _ (hAn_meas M n (n + 1)).compl, smul_eq_mul, mul_one,
        measureReal_def]
    exact h1.trans (h2.trans (le_of_eq h3))
  -- Pointwise convergence of the grid sum
  have hSgrid_tendsto (M : ℕ) :
      Tendsto (fun n : ℕ => ∫ ω, Sgrid M n ω ∂P) atTop (𝓝 0) := by
    have hSmeas (n : ℕ) : Measurable (Sgrid M n) := by
      refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
      refine Measurable.indicator ?_ (hAn_meas M n k)
      exact measurable_const.mul ((hD_meas (δn n : ℝ)).comp (hXm (sn n k)))
    have hbound (n : ℕ) (ω : Ω) :
        ‖Sgrid M n ω‖ ≤ (T : ℝ) * (2 * (M : ℝ) + 1) := by
      have hδnn : 0 ≤ (δn n : ℝ) := (δn n).coe_nonneg
      dsimp only [Sgrid]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hδnn]
      have hsum_abs : |∑ k ∈ Finset.range (n + 1),
          (An M n k).indicator
            (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω| ≤
          ((n + 1 : ℕ) : ℝ) * (2 * (M : ℝ) + 1) := by
        calc |∑ k ∈ Finset.range (n + 1), (An M n k).indicator
              (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω|
            ≤ ∑ k ∈ Finset.range (n + 1), |(An M n k).indicator
              (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range (n + 1), (2 * (M : ℝ) + 1) := by
              refine Finset.sum_le_sum fun k _ => ?_
              by_cases hk : ω ∈ An M n k
              · rw [Set.indicator_of_mem hk, abs_mul, abs_of_pos (Real.exp_pos _)]
                have hexp_le : Real.exp (-(sn n k : ℝ)) ≤ 1 := by
                  rw [Real.exp_le_one_iff]
                  exact neg_nonpos.2 (sn n k).coe_nonneg
                have hexp_nonneg : 0 ≤ Real.exp (-(sn n k : ℝ)) := (Real.exp_pos _).le
                have hDle := abs_expNeg_transition_sub_le hOR hfin hH_meas hH_abs
                  (y := X (sn n k) ω) (δ := (δn n : ℝ)) (hδn_pos n)
                have hrate : (α (X (sn n k) ω) Set.univ).toReal ≤ (M : ℝ) := by
                  have hle := hk _ le_rfl
                  have hfin' : α (X (sn n k) ω) Set.univ ≠ ⊤ := ne_of_lt (hfin _)
                  have := ENNReal.toReal_mono (by simp : ((M : ℕ) : ℝ≥0∞) ≠ ⊤) hle
                  simpa using this
                have hboundD : |D (δn n : ℝ) (X (sn n k) ω)| ≤ 2 * (M : ℝ) + 1 := by
                  dsimp only [D]
                  rw [abs_div, abs_of_pos (hδn_pos n)]
                  have h1 : |Real.exp (-(δn n : ℝ)) *
                      (∫ z, H z ∂μ (δn n) (X (sn n k) ω)) - H (X (sn n k) ω)|
                      ≤ (2 * 1 * (α (X (sn n k) ω) Set.univ).toReal + 1) * (δn n : ℝ) :=
                    by simpa [Real.toNNReal_coe] using
                      abs_expNeg_transition_sub_le hOR hfin hH_meas hH_abs
                        (y := X (sn n k) ω) (δ := (δn n : ℝ)) (hδn_pos n)
                  have h2 : (2 * 1 * (α (X (sn n k) ω) Set.univ).toReal + 1) * (δn n : ℝ) ≤
                      (2 * (M : ℝ) + 1) * (δn n : ℝ) := by
                    have := hrate
                    nlinarith
                  have h3 := le_trans h1 h2
                  rw [div_le_iff₀ (hδn_pos n)]
                  nlinarith
                calc Real.exp (-(sn n k : ℝ)) * |D (δn n : ℝ) (X (sn n k) ω)|
                    ≤ 1 * (2 * (M : ℝ) + 1) :=
                      mul_le_mul hexp_le hboundD (abs_nonneg _) zero_le_one
                  _ = 2 * (M : ℝ) + 1 := one_mul _
              · rw [Set.indicator_of_notMem hk, abs_zero]
                positivity
          _ = ((n + 1 : ℕ) : ℝ) * (2 * (M : ℝ) + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (δn n : ℝ) * |∑ k ∈ Finset.range (n + 1), (An M n k).indicator (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω|
          ≤ (δn n : ℝ) * (((n + 1 : ℕ) : ℝ) * (2 * (M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_abs hδnn
        _ = ((δn n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (2 * (M : ℝ) + 1) := by ring
        _ = (T : ℝ) * (2 * (M : ℝ) + 1) := by rw [hδn_mul n]
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Sgrid M n ω) atTop (𝓝 0) := by
      filter_upwards [hj'] with ω hω
      obtain ⟨hpure, hx0⟩ := hω
      have hRfin : ((fun t : ℝ≥0 => X t ω) '' Set.Icc (0 : ℝ≥0) T).Finite :=
        finite_range_of_isPureJumpPath hpure T
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε' : 0 < ε / ((T : ℝ) + 1) := div_pos hε (by positivity)
      have hev : ∀ᶠ n : ℕ in atTop, ∀ y ∈ hRfin.toFinset,
          |D ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) y| < ε / ((T : ℝ) + 1) := by
        rw [Filter.eventually_all_finset]
        intro y _
        have hb := (hD_tendsto y).eventually (Metric.ball_mem_nhds (0 : ℝ) hε')
        filter_upwards [hb] with n hn
        simpa [Metric.mem_ball, Real.dist_eq] using hn
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N0, hN0⟩ := hev
      refine ⟨N0, fun n hn => ?_⟩
      have hn := hN0 n hn
      have hbound_n : |Sgrid M n ω| ≤ (T : ℝ) * (ε / ((T : ℝ) + 1)) := by
        have hδnn : 0 ≤ (δn n : ℝ) := (δn n).coe_nonneg
        dsimp only [Sgrid]
        rw [abs_mul, abs_of_nonneg hδnn]
        have hsum_abs : |∑ k ∈ Finset.range (n + 1),
            (An M n k).indicator
              (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω| ≤
            ((n + 1 : ℕ) : ℝ) * (ε / ((T : ℝ) + 1)) := by
          calc |∑ k ∈ Finset.range (n + 1), (An M n k).indicator
                (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω|
              ≤ ∑ k ∈ Finset.range (n + 1), |(An M n k).indicator
                (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / ((T : ℝ) + 1)) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk_le : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                by_cases hmem : ω ∈ An M n k
                · rw [Set.indicator_of_mem hmem, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp_le : Real.exp (-(sn n k : ℝ)) ≤ 1 := by
                    rw [Real.exp_le_one_iff]
                    exact neg_nonpos.2 (sn n k).coe_nonneg
                  have hXmem : X (sn n k) ω ∈ hRfin.toFinset := by
                    rw [Set.Finite.mem_toFinset]
                    exact ⟨sn n k, ⟨(zero_le : (0 : ℝ≥0) ≤ sn n k), hsn_le n k hk_le⟩, rfl⟩
                  have hDlt := hn (X (sn n k) ω) hXmem
                  have hDlt' : |D ((T : ℝ) / ((n + 1 : ℕ) : ℝ)) (X (sn n k) ω)| <
                      ε / ((T : ℝ) + 1) := hDlt
                  calc Real.exp (-(sn n k : ℝ)) * |D ((δn n : ℝ)) (X (sn n k) ω)|
                      ≤ 1 * (ε / ((T : ℝ) + 1)) :=
                        mul_le_mul hexp_le hDlt'.le (abs_nonneg _) zero_le_one
                    _ = ε / ((T : ℝ) + 1) := one_mul _
                · rw [Set.indicator_of_notMem hmem, abs_zero]
                  positivity
            _ = ((n + 1 : ℕ) : ℝ) * (ε / ((T : ℝ) + 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        calc (δn n : ℝ) * |∑ k ∈ Finset.range (n + 1), (An M n k).indicator (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω|
            ≤ (δn n : ℝ) * (((n + 1 : ℕ) : ℝ) * (ε / ((T : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left hsum_abs hδnn
          _ = ((δn n : ℝ) * ((n + 1 : ℕ) : ℝ)) * (ε / ((T : ℝ) + 1)) := by ring
          _ = (T : ℝ) * (ε / ((T : ℝ) + 1)) := by rw [hδn_mul n]
      have hlt : |Sgrid M n ω| < ε := by
        calc |Sgrid M n ω| ≤ (T : ℝ) * (ε / ((T : ℝ) + 1)) := hbound_n
        _ = ((T : ℝ) / ((T : ℝ) + 1)) * ε := by field_simp
        _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_one (by positivity)]
            linarith
        _ = ε := one_mul _
      simpa [Real.dist_eq] using hlt
    have hdom : Tendsto (fun n : ℕ => ∫ ω, Sgrid M n ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
      tendsto_integral_of_dominated_convergence (fun _ : Ω => (T : ℝ) * (2 * (M : ℝ) + 1))
        (fun n => (hSmeas n).aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbound n ω)
        (hlim.mono fun ω hω => by simpa using hω)
    simpa using hdom
  -- Main inequality for fixed M and n
  have hmain (M n : ℕ) :
      |Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) - H x| ≤
        |∫ ω, Sgrid M n ω ∂P| + (P (BM M)).toReal := by
    have hint_each (k : ℕ) : Integrable (fun ω => Fn n (k + 1) ω - Fn n k ω) P := by
      refine Integrable.of_bound ?_ 2 (Eventually.of_forall fun ω => ?_)
      · exact ((measurable_const.mul (hH_meas.comp (hXm _))).sub
          (measurable_const.mul (hH_meas.comp (hXm _)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_le]
        have h1 := hF_bound n (k + 1) ω
        have h2 := hF_bound n k ω
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hterm_int (k : ℕ) : Integrable (fun ω =>
        (An M n k).indicator
          (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω) P := by
      refine Integrable.of_bound ?_ (2 * (M : ℝ) + 1) (Eventually.of_forall fun ω => ?_)
      · exact (Measurable.indicator
          (measurable_const.mul ((hD_meas (δn n : ℝ)).comp (hXm (sn n k))))
          (hAn_meas M n k)).aestronglyMeasurable
      · by_cases hk : ω ∈ An M n k
        · rw [Set.indicator_of_mem hk, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp_le : Real.exp (-(sn n k : ℝ)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact neg_nonpos.2 (sn n k).coe_nonneg
          have hle := (show α (X (sn n k) ω) Set.univ ≤ (M : ℝ≥0∞) from hk _ le_rfl)
          have hrate : (α (X (sn n k) ω) Set.univ).toReal ≤ (M : ℝ) := by
            have hfin' : α (X (sn n k) ω) Set.univ ≠ ⊤ := ne_of_lt (hfin _)
            have := ENNReal.toReal_mono (by simp : ((M : ℕ) : ℝ≥0∞) ≠ ⊤) hle
            simpa using this
          have hDle : |D (δn n : ℝ) (X (sn n k) ω)| ≤ 2 * (M : ℝ) + 1 := by
            have h1 := abs_expNeg_transition_sub_le hOR hfin hH_meas hH_abs
              (y := X (sn n k) ω) (δ := (δn n : ℝ)) (hδn_pos n)
            dsimp only [D]
            rw [abs_div, abs_of_pos (hδn_pos n), div_le_iff₀ (hδn_pos n)]
            have hb : (2 * (α (X (sn n k) ω) Set.univ).toReal + 1) * (δn n : ℝ) ≤
                (2 * (M : ℝ) + 1) * (δn n : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (hδn_pos n).le
              linarith
            exact le_trans (by simpa using h1) hb
          calc Real.exp (-(sn n k : ℝ)) * |D (δn n : ℝ) (X (sn n k) ω)|
              ≤ 1 * (2 * (M : ℝ) + 1) :=
                mul_le_mul hexp_le hDle (abs_nonneg _) zero_le_one
            _ = 2 * (M : ℝ) + 1 := one_mul _
        · rw [Set.indicator_of_notMem hk, norm_zero]
          positivity
    have htel2 : ∫ ω, (Fn n (n + 1) ω - Fn n 0 ω) ∂P =
        (∫ ω, Sgrid M n ω ∂P) +
          ∫ ω, (∑ k ∈ Finset.range (n + 1),
            (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) ∂P := by
      have h1 : ∫ ω, (Fn n (n + 1) ω - Fn n 0 ω) ∂P =
          ∑ k ∈ Finset.range (n + 1), ∫ ω, (Fn n (k + 1) ω - Fn n k ω) ∂P := by
        rw [show (fun ω => Fn n (n + 1) ω - Fn n 0 ω) =
            fun ω => ∑ k ∈ Finset.range (n + 1), (Fn n (k + 1) ω - Fn n k ω) from
          funext fun ω => (Finset.sum_range_sub (fun k => Fn n k ω) (n + 1)).symm]
        exact integral_finsetSum (Finset.range (n + 1)) fun k _ => hint_each k
      have h2 : ∀ k ∈ Finset.range (n + 1), ∫ ω, (Fn n (k + 1) ω - Fn n k ω) ∂P =
          ∫ ω in An M n k, (Fn n (k + 1) ω - Fn n k ω) ∂P +
            ∫ ω in (An M n k)ᶜ, (Fn n (k + 1) ω - Fn n k ω) ∂P :=
        fun k _ => (integral_add_compl (hAn_meas M n k) (hint_each k)).symm
      rw [h1, Finset.sum_congr rfl h2, Finset.sum_add_distrib]
      congr 1
      · have h3 : ∀ k ∈ Finset.range (n + 1),
            ∫ ω in An M n k, (Fn n (k + 1) ω - Fn n k ω) ∂P =
              (δn n : ℝ) * ∫ ω in An M n k,
                Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω) ∂P :=
          fun k hk => hgrid_term M n k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
        rw [Finset.sum_congr rfl h3, ← Finset.mul_sum]
        dsimp only [Sgrid]
        rw [integral_const_mul]
        congr 1
        have hstep : ∀ k ∈ Finset.range (n + 1),
            ∫ ω in An M n k, Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω) ∂P =
              ∫ ω, (An M n k).indicator
                (fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω)) ω ∂P :=
          fun k _ => (integral_indicator (hAn_meas M n k)
            (f := fun ω => Real.exp (-(sn n k : ℝ)) * D (δn n : ℝ) (X (sn n k) ω))).symm
        rw [Finset.sum_congr rfl hstep, ← integral_finsetSum _ fun k _ => hterm_int k]
      · have hstep : ∀ k ∈ Finset.range (n + 1),
            ∫ ω in (An M n k)ᶜ, (Fn n (k + 1) ω - Fn n k ω) ∂P =
              ∫ ω, (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω ∂P :=
          fun k _ => (integral_indicator (hAn_meas M n k).compl
            (f := fun ω => Fn n (k + 1) ω - Fn n k ω)).symm
        rw [Finset.sum_congr rfl hstep,
          ← integral_finsetSum _ fun k _ => (hint_each k).indicator (hAn_meas M n k).compl]
    have hF0int : ∫ ω, Fn n 0 ω ∂P = H x := by
      rw [integral_congr_ae (hF0 n)]
      simp [integral_const]
    have hint1 : Integrable (fun ω => Fn n (n + 1) ω) P := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
      · exact (measurable_const.mul (hH_meas.comp (hXm _))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (hF_bound n (n + 1) ω).1]
        exact (hF_bound n (n + 1) ω).2
    have hint2 : Integrable (fun ω => Fn n 0 ω) P := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
      · exact (measurable_const.mul (hH_meas.comp (hXm _))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (hF_bound n 0 ω).1]
        exact (hF_bound n 0 ω).2
    have hdiff : ∫ ω, (Fn n (n + 1) ω - Fn n 0 ω) ∂P =
        Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) - H x := by
      rw [integral_sub hint1 hint2, hFN n, hF0int]
    rw [← hdiff, htel2]
    have hsub : (P (An M n (n + 1))ᶜ).toReal ≤ (P (BM M)).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (by
        calc P (An M n (n + 1))ᶜ ≤
            P (BM M ∪ {ω : Ω | ¬ (IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x)}) :=
              measure_mono (hAn_sub M n)
          _ ≤ P (BM M) + P {ω : Ω | ¬ (IsPureJumpPath (fun t => X t ω) ∧ X 0 ω = x)} :=
              measure_union_le _ _
          _ = P (BM M) := by rw [hnull, add_zero])
    calc |∫ ω, Sgrid M n ω ∂P +
          ∫ ω, (∑ k ∈ Finset.range (n + 1),
            (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) ∂P|
        ≤ |∫ ω, Sgrid M n ω ∂P| +
          |∫ ω, (∑ k ∈ Finset.range (n + 1),
            (An M n k)ᶜ.indicator (fun ω => Fn n (k + 1) ω - Fn n k ω) ω) ∂P| := abs_add_le _ _
      _ ≤ |∫ ω, Sgrid M n ω ∂P| + (P (BM M)).toReal := by
          have h := le_trans (hoff_bound M n) hsub
          linarith
  -- Pass to the limit in n and M
  have hBM_tendsto_real : Tendsto (fun M : ℕ => (P (BM M)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hBM_tendsto
    simpa [Function.comp_def] using h
  have hleM (M : ℕ) :
      |Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) - H x| ≤ (P (BM M)).toReal := by
    have hlim : Tendsto (fun n : ℕ => |∫ ω, Sgrid M n ω ∂P| + (P (BM M)).toReal)
        atTop (𝓝 (0 + (P (BM M)).toReal)) := by
      simpa using (hSgrid_tendsto M).abs.add (tendsto_const_nhds (x := (P (BM M)).toReal))
    have h := ge_of_tendsto hlim (Eventually.of_forall (hmain M))
    simpa using h
  have hzero : |Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) - H x| ≤ 0 :=
    ge_of_tendsto hBM_tendsto_real (Eventually.of_forall hleM)
  have heq : Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) = H x := by
    have := abs_le.1 hzero
    linarith
  have hTle : ∫ z, H z ∂μ T x ≤ 1 := by
    have : |∫ z, H z ∂μ T x| ≤ 1 := abs_transition_le hOR.1 hH_abs T x
    exact (abs_le.1 this).2
  calc H x = Real.exp (-(T : ℝ)) * (∫ z, H z ∂μ T x) := heq.symm
    _ ≤ Real.exp (-(T : ℝ)) * 1 := mul_le_mul_of_nonneg_left hTle (Real.exp_pos _).le
    _ = Real.exp (-(T : ℝ)) := mul_one _

private theorem chainLaplaceReal_eq_zero [MeasurableSingletonClass S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hOR : HasOptionalRateKernel μ α)
    (hfin : α.IsPointwiseFinite) (x : S) : chainLaplaceReal α x = 0 := by
  have hnonneg := chainLaplaceReal_nonneg α x
  have hle : ∀ n : ℕ, chainLaplaceReal α x ≤ Real.exp (-(((n + 1 : ℕ) : ℝ))) := by
    intro n
    have hT : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0) := by positivity
    have h := chainLaplaceReal_le_exp_neg hOR hfin x (T := ((n + 1 : ℕ) : ℝ≥0)) hT
    simpa using h
  have htend : Tendsto (fun n : ℕ => Real.exp (-(((n + 1 : ℕ) : ℝ)))) atTop (𝓝 0) := by
    have hcast : Tendsto (fun n : ℕ => (((n + 1 : ℕ)) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun n : ℕ => -(((n + 1 : ℕ) : ℝ))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hcast
    exact Real.tendsto_exp_atBot.comp h1
  have hle0 : chainLaplaceReal α x ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall hle)
  linarith

end FixedPoint

/-- [kallenberg2021], Theorem 13.4, converse direction: if a pure-jump family has a pointwise
finite rate kernel with zero self-mass, computed through exit from the initial state, then the
holding sums of the embedded chain with independent unit exponential clocks diverge almost
surely under every initial distribution. -/
theorem forall_tsum_eq_top_of_isPureJumpFamily {S : Type v} [MeasurableSpace S]
    [MeasurableSingletonClass S] {α : Kernel S S} (hfin : α.IsPointwiseFinite)
    (_hself : ∀ x, α x {x} = 0)
    {μ : ℝ≥0 → Kernel S S} {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q)
    (hα : ∀ x B, MeasurableSet B → α x B = (∫⁻ y, timeToENNReal (exitTime x y.1) ∂Q x)⁻¹ *
      Q x {y | ∃ t : ℝ≥0, exitTime x y.1 = t ∧ y.1 t ∈ B}) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∀ᵐ p ∂chainClockLaw α ν, ∑' n, ENNReal.ofReal (p.2 n) / α (p.1 n) Set.univ = ∞ := by
  have hOR : HasOptionalRateKernel.{v, v} μ α :=
    hasOptionalRateKernel_of_isPureJumpFamily_exitTime hQ hα
  have hzero : ∀ x : S, chainLaplaceReal α x = 0 := fun x =>
    chainLaplaceReal_eq_zero hOR hfin x
  have hae_x (x : S) :
      ∀ᵐ p ∂(chainClockLaw α (Measure.dirac x)), holdingTotal α p = ∞ := by
    have hI0 : (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))) = 0 := by
      have hprob : IsProbabilityMeasure (chainClockLaw α (Measure.dirac x)) := by
        rw [chainClockLaw_dirac_eq_prod]
        infer_instance
      have hIle : (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))) ≤ 1 := by
        calc _ ≤ ∫⁻ p, (1 : ℝ≥0∞) ∂(chainClockLaw α (Measure.dirac x)) :=
              lintegral_mono fun p => expHolding_le_one α p
          _ = 1 := by simp
      have hne : (∫⁻ p, expHolding α p ∂(chainClockLaw α (Measure.dirac x))) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hIle
      have h := congrArg ENNReal.ofReal (hzero x)
      unfold chainLaplaceReal at h
      rw [ENNReal.ofReal_toReal hne] at h
      simpa using h
    have hae := (lintegral_eq_zero_iff (measurable_expHolding α)).1 hI0
    filter_upwards [hae] with p hp
    unfold expHolding at hp
    by_contra hne
    have hpos : expNegTime (holdingTotal α p) ≠ 0 := by
      unfold expNegTime
      rw [ite_eq_right hne]
      exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    exact hpos hp
  have hmeas_chain : Measurable fun x : S => chainClockLaw α (Measure.dirac x) := by
    have hfun : (fun x : S => chainClockLaw α (Measure.dirac x)) =
        fun x => (α.jumpKernel.pathKernel x).prod Kallenberg.Internal.JumpProcess.clockExpLaw :=
      funext fun x => chainClockLaw_dirac_eq_prod α x
    rw [hfun]
    refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
    have hCfun : (fun b : S => ((α.jumpKernel.pathKernel b).prod Kallenberg.Internal.JumpProcess.clockExpLaw) C) =
        fun b : S => ∫⁻ w, Kallenberg.Internal.JumpProcess.clockExpLaw (Prod.mk w ⁻¹' C) ∂(α.jumpKernel.pathKernel b) := by
      funext b
      exact Measure.prod_apply hC
    rw [hCfun]
    exact (measurable_measure_prodMk_left hC).lintegral_kernel
      (κ := α.jumpKernel.pathKernel)
  have hbind : chainClockLaw α ν =
      ν.bind (fun x => chainClockLaw α (Measure.dirac x)) := by
    rw [chainClockLaw]
    refine Measure.ext_prod fun {A B} hA hB => ?_
    change ((ν.bind α.jumpKernel.pathKernel).prod Kallenberg.Internal.JumpProcess.clockExpLaw) (A ×ˢ B) =
      (ν.bind (fun x => chainClockLaw α (Measure.dirac x))) (A ×ˢ B)
    have hprod_meas : MeasurableSet (A ×ˢ B : Set ((ℕ → S) × (ℕ → ℝ))) := hA.prod hB
    have hleft : (ν.bind α.jumpKernel.pathKernel).prod Kallenberg.Internal.JumpProcess.clockExpLaw (A ×ˢ B) =
        (∫⁻ x, α.jumpKernel.pathKernel x A ∂ν) * Kallenberg.Internal.JumpProcess.clockExpLaw B := by
      rw [Measure.prod_prod, Measure.bind_apply hA (Kernel.aemeasurable _)]
    have hright : ν.bind (fun x => chainClockLaw α (Measure.dirac x)) (A ×ˢ B) =
        ∫⁻ x, α.jumpKernel.pathKernel x A * Kallenberg.Internal.JumpProcess.clockExpLaw B ∂ν := by
      rw [Measure.bind_apply hprod_meas hmeas_chain.aemeasurable]
      refine lintegral_congr fun x => ?_
      rw [chainClockLaw_dirac_eq_prod, Measure.prod_prod]
    rw [hleft, hright]
    exact (lintegral_mul_const (Kallenberg.Internal.JumpProcess.clockExpLaw B) (Kernel.measurable_coe _ hA)).symm
  rw [hbind]
  have hbad : (ν.bind (fun x => chainClockLaw α (Measure.dirac x)))
      (holdingTotal α ⁻¹' ({∞} : Set ℝ≥0∞)ᶜ) = 0 := by
    rw [Measure.bind_apply (measurable_holdingTotal α (measurableSet_singleton ∞).compl)
      hmeas_chain.aemeasurable]
    have hzero_each : ∀ x : S,
        chainClockLaw α (Measure.dirac x) (holdingTotal α ⁻¹' ({∞} : Set ℝ≥0∞))ᶜ = 0 := by
      intro x
      have h := (ae_iff (μ := chainClockLaw α (Measure.dirac x))
        (p := fun p => holdingTotal α p = ∞)).1 (hae_x x)
      have hset : {p : (ℕ → S) × (ℕ → ℝ) | ¬ holdingTotal α p = ∞} =
          (holdingTotal α ⁻¹' ({∞} : Set ℝ≥0∞))ᶜ := by
        ext p; simp
      rwa [hset] at h
    simp [hzero_each]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with p hp
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hp
  simpa [holdingTotal] using not_not.1 hp

end Kallenberg.Internal.PureJump
