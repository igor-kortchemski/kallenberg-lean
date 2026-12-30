/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.TimeRounding
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Auxiliary results: Integrated comparison of two random times

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.DelayAverage

private lemma min_add_le_min_add_min {a c : ℝ≥0∞} :
    min (a + c) 1 ≤ min a 1 + min c 1 := by
  by_cases ha : 1 ≤ a
  · calc min (a + c) (1 : ℝ≥0∞) ≤ 1 := min_le_right _ _
      _ ≤ min a 1 + min c 1 := by
        rw [min_eq_right ha]
        exact le_add_right le_rfl
  · have ha1 : a < 1 := lt_of_not_ge ha
    by_cases hc : 1 ≤ c
    · calc min (a + c) (1 : ℝ≥0∞) ≤ 1 := min_le_right _ _
        _ ≤ min a 1 + min c 1 := by
          rw [min_eq_right hc]
          exact le_add_left le_rfl
    · have hc1 : c < 1 := lt_of_not_ge hc
      rw [min_eq_left (le_of_lt ha1), min_eq_left (le_of_lt hc1)]
      exact min_le_left _ _

private lemma measurable_eval {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hx : Measurable X) {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable fun ω => X ω (ρ ω) := by
  let Y : ℝ≥0 → Ω → S := fun s ω => X ω s
  have hy : ∀ s, Measurable (Y s) := fun s =>
    (Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_eval s).comp hx
  have hr : ∀ ω, IsRightContinuous fun t => Y t ω := fun ω =>
    (X ω).isCadlag_toFun.isRightContinuous
  exact Kallenberg.Internal.FunctionalConvergence.TimeRounding.measurable_eval_of_isRightContinuous hy hr hρ

private lemma measurable_delay {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hx : Measurable X) {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) =>
      min (edist (X ω (ρ ω)) (X ω (ρ ω + u.toNNReal))) 1) := by
  let Y : ℝ≥0 → (ℝ × Ω) → S := fun s p => X p.2 s
  have hy : ∀ s, Measurable (Y s) := fun s =>
    (Kallenberg.Internal.FunctionalConvergence.measurable_cadlagMap_eval s).comp (hx.comp measurable_snd)
  have hr : ∀ p : ℝ × Ω, IsRightContinuous fun t => Y t p := fun p =>
    (X p.2).isCadlag_toFun.isRightContinuous
  have hshift : Measurable fun p : ℝ × Ω => ρ p.2 + p.1.toNNReal :=
    (hρ.comp measurable_snd).add (by fun_prop)
  have hspec : Measurable fun p : ℝ × Ω => ρ p.2 := hρ.comp measurable_snd
  have hplus : Measurable fun p : ℝ × Ω => X p.2 (ρ p.2 + p.1.toNNReal) :=
    Kallenberg.Internal.FunctionalConvergence.TimeRounding.measurable_eval_of_isRightContinuous hy hr hshift
  have hunshift : Measurable fun p : ℝ × Ω => X p.2 (ρ p.2) :=
    Kallenberg.Internal.FunctionalConvergence.TimeRounding.measurable_eval_of_isRightContinuous hy hr hspec
  exact (hunshift.edist hplus).min measurable_const

private lemma shift_add_eq {σ τ : ℝ≥0} {u : ℝ} (hu0 : 0 ≤ u)
    (hau : 0 ≤ ((τ : ℝ) - (σ : ℝ)) + u) :
    σ + (((τ : ℝ) - (σ : ℝ)) + u).toNNReal = τ + u.toNNReal := by
  apply NNReal.coe_inj.mp
  rw [NNReal.coe_add, NNReal.coe_add, Real.coe_toNNReal _ hau, Real.coe_toNNReal _ hu0]
  ring

private lemma add_shift_mem_Icc {σ τ d : ℝ≥0} {u : ℝ} (hσ : σ ≤ τ) (hτ : τ ≤ σ + d)
    (hu0 : 0 ≤ u) (hud : u ≤ (d : ℝ)) :
    ((τ : ℝ) - (σ : ℝ)) + u ∈ Set.Icc (0 : ℝ) ((2 * d : ℝ≥0) : ℝ) := by
  have hσ' : (σ : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr hσ
  have hτ' : (τ : ℝ) ≤ (σ : ℝ) + (d : ℝ) := by
    rw [← NNReal.coe_add]
    exact NNReal.coe_le_coe.mpr hτ
  have h2d : ((2 * d : ℝ≥0) : ℝ) = 2 * (d : ℝ) := by
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · linarith
  · rw [h2d]
    linarith

private lemma dist_triangle_min_eq {S : Type*} [PseudoEMetricSpace S] (x y z : S) :
    min (edist x z) 1 ≤ min (edist x y) 1 + min (edist z y) 1 := by
  calc min (edist x z) (1 : ℝ≥0∞)
      ≤ min (edist x y + edist y z) 1 := min_le_min (edist_triangle x y z) le_rfl
    _ = min (edist x y + edist z y) 1 := by rw [edist_comm y z]
    _ ≤ min (edist x y) 1 + min (edist z y) 1 := min_add_le_min_add_min

/-- Integrated comparison of two measurable random times at distance at most `d`: if every
deterministic delay up to `2 * d` has average truncated distance at most `b` from the start, then
the two times have average truncated distance at most `3 * b`. -/
theorem lintegral_min_edist_le_three_mul {Ω : Type*} {m : MeasurableSpace Ω} {S : Type*} [PseudoMetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : Ω → CadlagMap ℝ≥0 S} (hx : Measurable X) {P : Measure Ω} [IsProbabilityMeasure P]
    {σ τ : Ω → ℝ≥0} (hs : Measurable σ) (ht : Measurable τ) {d : ℝ≥0} (hd : 0 < d)
    (hp : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + d) {b : ℝ≥0∞}
    (hu : ∀ ρ : Ω → ℝ≥0, (ρ = σ ∨ ρ = τ) → ∀ u : ℝ≥0, u ≤ 2*d →
      (∫⁻ ω, min (edist (X ω (ρ ω)) (X ω (ρ ω + u))) 1 ∂P) ≤ b) :
    (∫⁻ ω, min (edist (X ω (σ ω)) (X ω (τ ω))) 1 ∂P) ≤ 3*b := by
  let D : Ω → ℝ≥0∞ := fun ω => min (edist (X ω (σ ω)) (X ω (τ ω))) 1
  let fσ : ℝ → Ω → ℝ≥0∞ := fun u ω =>
    min (edist (X ω (σ ω)) (X ω (σ ω + u.toNNReal))) 1
  let fτ : ℝ → Ω → ℝ≥0∞ := fun u ω =>
    min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1
  let a : Ω → ℝ := fun ω => (τ ω : ℝ) - (σ ω : ℝ)
  let I : Set ℝ := Set.Icc (0 : ℝ) (d : ℝ)
  let J : Set ℝ := Set.Icc (0 : ℝ) ((2 * d : ℝ≥0) : ℝ)
  have hσm : Measurable (Function.uncurry fσ) := measurable_delay hx hs
  have hτm : Measurable (Function.uncurry fτ) := measurable_delay hx ht
  have hσeval : Measurable fun ω => X ω (σ ω) := measurable_eval hx hs
  have hτeval : Measurable fun ω => X ω (τ ω) := measurable_eval hx ht
  have hDm : Measurable D := (hσeval.edist hτeval).min measurable_const
  have hmeasI : MeasurableSet I := measurableSet_Icc
  have hmeasJ : MeasurableSet J := measurableSet_Icc
  have hfτ_u : ∀ ω, Measurable fun u : ℝ => fτ u ω := fun ω =>
    hτm.comp (measurable_id.prodMk measurable_const)
  have hpoint (ω : Ω) (u : ℝ) :
      I.indicator (fun _ => D ω) u ≤
        I.indicator (fun v => fτ v ω) u +
          J.indicator (fun v => fσ v ω) (a ω + u) := by
    by_cases huI : u ∈ I
    · have hu0 : 0 ≤ u := huI.1
      have hud : u ≤ (d : ℝ) := huI.2
      have hpω := hp ω
      have hmemJ : a ω + u ∈ J := by
        dsimp only [a, J]
        exact add_shift_mem_Icc hpω.1 hpω.2 hu0 hud
      rw [Set.indicator_of_mem huI, Set.indicator_of_mem huI,
        Set.indicator_of_mem hmemJ]
      have hau_nonneg : 0 ≤ a ω + u := hmemJ.1
      have hshift : σ ω + (a ω + u).toNNReal = τ ω + u.toNNReal := by
        dsimp only [a]
        exact shift_add_eq hu0 hau_nonneg
      have hgoal : D ω ≤
          min (edist (X ω (σ ω)) (X ω (τ ω + u.toNNReal))) 1 +
            min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1 := by
        dsimp only [D]
        exact dist_triangle_min_eq (X ω (σ ω)) (X ω (τ ω + u.toNNReal)) (X ω (τ ω))
      have hfσ_eq : fσ (a ω + u) ω =
          min (edist (X ω (σ ω)) (X ω (τ ω + u.toNNReal))) 1 := by
        dsimp only [fσ]
        rw [hshift]
      have hfτ_eq : fτ u ω =
          min (edist (X ω (τ ω)) (X ω (τ ω + u.toNNReal))) 1 := rfl
      rw [← hfσ_eq, ← hfτ_eq] at hgoal
      exact hgoal.trans_eq (add_comm (fσ (a ω + u) ω) (fτ u ω))
    · simp [Set.indicator, huI]
  have hleft (ω : Ω) :
      ∫⁻ u, I.indicator (fun _ => D ω) u ∂volume = D ω * (d : ℝ≥0∞) := by
    rw [lintegral_indicator_const hmeasI (D ω), Real.volume_Icc, sub_zero]
    exact congrArg (fun x => D ω * x) (ENNReal.coe_nnreal_eq d).symm
  have hω_bound (ω : Ω) :
      D ω * (d : ℝ≥0∞) ≤
        (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
          (∫⁻ v, J.indicator (fun v => fσ v ω) v ∂volume) := by
    rw [← hleft ω]
    calc
      ∫⁻ u, I.indicator (fun _ => D ω) u ∂volume
          ≤ ∫⁻ u, (I.indicator (fun v => fτ v ω) u +
              J.indicator (fun v => fσ v ω) (a ω + u)) ∂volume :=
            lintegral_mono (hpoint ω)
      _ = (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
            (∫⁻ u, J.indicator (fun v => fσ v ω) (a ω + u) ∂volume) :=
            lintegral_add_left ((hfτ_u ω).indicator hmeasI) _
      _ = (∫⁻ u, I.indicator (fun v => fτ v ω) u ∂volume) +
            (∫⁻ v, J.indicator (fun v => fσ v ω) v ∂volume) := by
            congr 1
            exact lintegral_add_left_eq_self
              (fun v => J.indicator (fun v => fσ v ω) v) (a ω)
  let Gτ : ℝ → Ω → ℝ≥0∞ := fun u ω => I.indicator (fun v => fτ v ω) u
  let Gσ : ℝ → Ω → ℝ≥0∞ := fun u ω => J.indicator (fun v => fσ v ω) u
  have hGτm : Measurable (Function.uncurry Gτ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ I} := hmeasI.preimage measurable_fst
    have heq : Function.uncurry Gτ =
        ({p : ℝ × Ω | p.1 ∈ I}).indicator (Function.uncurry fτ) := by
      funext p
      by_cases hp : p.1 ∈ I <;> simp [Function.uncurry, Gτ, Set.indicator, hp]
    rw [heq]
    exact hτm.indicator hset
  have hGσm : Measurable (Function.uncurry Gσ) := by
    have hset : MeasurableSet {p : ℝ × Ω | p.1 ∈ J} := hmeasJ.preimage measurable_fst
    have heq : Function.uncurry Gσ =
        ({p : ℝ × Ω | p.1 ∈ J}).indicator (Function.uncurry fσ) := by
      funext p
      by_cases hp : p.1 ∈ J <;> simp [Function.uncurry, Gσ, Set.indicator, hp]
    rw [heq]
    exact hσm.indicator hset
  have hTτm : Measurable fun ω => ∫⁻ u, Gτ u ω ∂volume := hGτm.lintegral_prod_left
  have hTσm : Measurable fun ω => ∫⁻ u, Gσ u ω ∂volume := hGσm.lintegral_prod_left
  have hinnerτ (u : ℝ) :
      ∫⁻ ω, Gτ u ω ∂P = I.indicator (fun _ => ∫⁻ ω, fτ u ω ∂P) u := by
    by_cases huI : u ∈ I
    · rw [Set.indicator_of_mem huI]
      apply lintegral_congr
      intro ω
      dsimp only [Gτ]
      exact Set.indicator_of_mem huI _
    · rw [Set.indicator_of_notMem huI]
      have hzero : (fun ω => Gτ u ω) = fun _ => 0 := by
        funext ω
        dsimp only [Gτ]
        exact Set.indicator_of_notMem huI _
      rw [hzero]
      simp
  have hinnerσ (u : ℝ) :
      ∫⁻ ω, Gσ u ω ∂P = J.indicator (fun _ => ∫⁻ ω, fσ u ω ∂P) u := by
    by_cases huJ : u ∈ J
    · rw [Set.indicator_of_mem huJ]
      apply lintegral_congr
      intro ω
      dsimp only [Gσ]
      exact Set.indicator_of_mem huJ _
    · rw [Set.indicator_of_notMem huJ]
      have hzero : (fun ω => Gσ u ω) = fun _ => 0 := by
        funext ω
        dsimp only [Gσ]
        exact Set.indicator_of_notMem huJ _
      rw [hzero]
      simp
  have hboundτ (u : ℝ) :
      ∫⁻ ω, Gτ u ω ∂P ≤ I.indicator (fun _ => b) u := by
    rw [hinnerτ u]
    by_cases huI : u ∈ I
    · rw [Set.indicator_of_mem huI, Set.indicator_of_mem huI]
      have hut : u.toNNReal ≤ 2 * d := by
        have h1 : u.toNNReal ≤ (d : ℝ≥0) := by
          have h2 : u.toNNReal ≤ (d : ℝ).toNNReal := Real.toNNReal_le_toNNReal huI.2
          simpa using h2
        calc u.toNNReal ≤ d := h1
          _ ≤ 2 * d := by
            rw [two_mul]
            exact le_add_right le_rfl
      exact hu τ (Or.inr rfl) u.toNNReal hut
    · rw [Set.indicator_of_notMem huI, Set.indicator_of_notMem huI]
  have hboundσ (u : ℝ) :
      ∫⁻ ω, Gσ u ω ∂P ≤ J.indicator (fun _ => b) u := by
    rw [hinnerσ u]
    by_cases huJ : u ∈ J
    · rw [Set.indicator_of_mem huJ, Set.indicator_of_mem huJ]
      have hut : u.toNNReal ≤ 2 * d := by
        have h2 : u.toNNReal ≤ (((2 * d : ℝ≥0) : ℝ)).toNNReal :=
          Real.toNNReal_le_toNNReal huJ.2
        rw [Real.toNNReal_coe] at h2
        exact h2
      exact hu σ (Or.inl rfl) u.toNNReal hut
    · rw [Set.indicator_of_notMem huJ, Set.indicator_of_notMem huJ]
  have htermτ_le :
      (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume) ≤ b * (d : ℝ≥0∞) := by
    calc
      (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume)
          ≤ ∫⁻ u, I.indicator (fun _ => b) u ∂volume :=
            lintegral_mono hboundτ
      _ = b * volume I := lintegral_indicator_const hmeasI b
      _ = b * (d : ℝ≥0∞) := by
        rw [Real.volume_Icc, sub_zero]
        exact congrArg (fun x => b * x) (ENNReal.coe_nnreal_eq d).symm
  have htermσ_le :
      (∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume) ≤ b * (2 * d : ℝ≥0∞) := by
    calc
      (∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume)
          ≤ ∫⁻ u, J.indicator (fun _ => b) u ∂volume :=
            lintegral_mono hboundσ
      _ = b * volume J := lintegral_indicator_const hmeasJ b
      _ = b * (2 * d : ℝ≥0∞) := by
        rw [Real.volume_Icc, sub_zero]
        exact congrArg (fun x => b * x) (ENNReal.coe_nnreal_eq (2 * d)).symm
  have hswapτ :
      (∫⁻ ω, ∫⁻ u, Gτ u ω ∂volume ∂P) =
        ∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P) (f := Gτ) hGτm.aemeasurable).symm
  have hswapσ :
      (∫⁻ ω, ∫⁻ u, Gσ u ω ∂volume ∂P) =
        ∫⁻ u, ∫⁻ ω, Gσ u ω ∂P ∂volume :=
    (lintegral_lintegral_swap (μ := volume) (ν := P) (f := Gσ) hGσm.aemeasurable).symm
  have hmain : (∫⁻ ω, D ω ∂P) * (d : ℝ≥0∞) ≤
      b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) := by
    calc
      (∫⁻ ω, D ω ∂P) * (d : ℝ≥0∞)
          = ∫⁻ ω, D ω * (d : ℝ≥0∞) ∂P := (lintegral_mul_const _ hDm).symm
      _ ≤ ∫⁻ ω, (∫⁻ u, Gτ u ω ∂volume) + (∫⁻ v, Gσ v ω ∂volume) ∂P :=
            lintegral_mono hω_bound
      _ = (∫⁻ ω, ∫⁻ u, Gτ u ω ∂volume ∂P) +
            (∫⁻ ω, ∫⁻ v, Gσ v ω ∂volume ∂P) :=
            lintegral_add_left hTτm _
      _ = (∫⁻ u, ∫⁻ ω, Gτ u ω ∂P ∂volume) +
            (∫⁻ v, ∫⁻ ω, Gσ v ω ∂P ∂volume) := by
            rw [hswapτ, hswapσ]
      _ ≤ b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) :=
            add_le_add htermτ_le htermσ_le
  have hrhs : b * (d : ℝ≥0∞) + b * (2 * d : ℝ≥0∞) =
      (3 * b) * (d : ℝ≥0∞) := by
    rw [← mul_add]
    ring
  have hdpos : (0 : ℝ≥0∞) < (d : ℝ≥0∞) := ENNReal.coe_pos.mpr hd
  have hdne : (d : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hcancel : (∫⁻ ω, D ω ∂P) ≤ 3 * b := by
    apply (ENNReal.mul_le_mul_iff_left hdpos.ne' hdne).mp
    exact hmain.trans hrhs.le
  exact hcancel

end Kallenberg.Internal.FunctionalConvergence.DelayAverage
