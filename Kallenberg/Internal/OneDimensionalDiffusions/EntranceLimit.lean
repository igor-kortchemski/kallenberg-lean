/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.DescentPath
public import Kallenberg.Internal.OneDimensionalDiffusions.StateContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: Cylinder limits at the entrance

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {e : EReal}

namespace EntranceLimit

/-- For a sequence of interior points converging to an entrance boundary `e`, the first hitting
times of the sequence from a path of the entrance law tend to `0` almost surely. -/
private lemma tendsto_untopD_firstHitTime (hp : IsRegularDiffusion I P) (he : IsEntranceBoundary I P e)
    (μ : Measure (ContinuousPath EReal))
    (hμae : ∀ᵐ w ∂μ, w.1 0 = e ∧ ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e)
    {a : ℕ → ℝ} (ha_mem : ∀ k, a k ∈ interior I)
    (ha_lim : Tendsto (fun k ↦ (a k : EReal)) atTop (𝓝 e)) :
    ∀ᵐ w ∂μ, Tendsto (fun k ↦ (firstHitTime (a k : EReal) w.1).untopD 0) atTop (𝓝 0) := by
  obtain ⟨l, r, -, hcl, hint, -, hends⟩ := IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have he_lr : e = l ∨ e = r := by
    have h := he.mem_intervalEndpoints
    rw [hends] at h
    simpa using h
  have hak_mem : ∀ k, (a k : EReal) ∈ Set.Ioo l r := by
    intro k
    have h : (a k : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨a k, ha_mem k, rfl⟩
    rwa [hint] at h
  filter_upwards [hμae] with w hw
  obtain ⟨hw0, hwt⟩ := hw
  rw [tendsto_order]
  refine ⟨fun b hb ↦ absurd hb not_lt_zero, fun b hb ↦ ?_⟩
  obtain ⟨δ, hδpos, hδlt⟩ := exists_between hb
  have hδmem : w.1 δ ∈ Set.Icc l r := by
    have h := (hwt δ hδpos).1
    rwa [hcl] at h
  have hδne : w.1 δ ≠ e := (hwt δ hδpos).2
  have hev : ∀ᶠ k in atTop, (a k : EReal) ∈ Set.uIcc e (w.1 δ) := by
    rcases he_lr with he_l | he_r
    · have hne : w.1 δ ≠ l := by rwa [he_l] at hδne
      have hy : l < w.1 δ := (Ne.symm hne).lt_of_le hδmem.1
      have hlim : Tendsto (fun k ↦ (a k : EReal)) atTop (𝓝 l) := by rwa [he_l] at ha_lim
      filter_upwards [hlim.eventually (isOpen_Iio.mem_nhds hy)] with k hk
      refine Set.mem_uIcc.2 (Or.inl ⟨?_, le_of_lt hk⟩)
      rw [he_l]
      exact le_of_lt (hak_mem k).1
    · have hne : w.1 δ ≠ r := by rwa [he_r] at hδne
      have hy : w.1 δ < r := hne.lt_of_le hδmem.2
      have hlim : Tendsto (fun k ↦ (a k : EReal)) atTop (𝓝 r) := by rwa [he_r] at ha_lim
      filter_upwards [hlim.eventually (isOpen_Ioi.mem_nhds hy)] with k hk
      refine Set.mem_uIcc.2 (Or.inr ⟨le_of_lt hk, ?_⟩)
      rw [he_r]
      exact le_of_lt (hak_mem k).2
  filter_upwards [hev] with k hk
  have hk' : (a k : EReal) ∈ Set.uIcc (w.1 0) (w.1 δ) := by rwa [hw0]
  have hhit : firstHitTime (a k : EReal) w.1 ≤ (δ : WithTop ℝ≥0) :=
    (HitEvents.cross w hk').trans (sInf_le ⟨δ, rfl, rfl⟩)
  calc
    (firstHitTime (a k : EReal) w.1).untopD 0 ≤ δ := WithTop.untopD_le hhit
    _ < b := hδlt

/-- Along a sequence of interior points converging to an entrance boundary `e`, the means under `P`
converge to the mean under the entrance law, for continuous functions of finitely many coordinates.
-/
private lemma tendsto_integral_comp_shift (hp : IsRegularDiffusion I P) (he : IsEntranceBoundary I P e)
    (μ : Measure (ContinuousPath EReal)) [IsProbabilityMeasure μ]
    (hμae : ∀ᵐ w ∂μ, w.1 0 = e ∧ ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e)
    (hμshift : ∀ y ∈ interior I, μ.map (fun w ↦ w.shift ((firstHitTime (y : EReal) w.1).untopD 0)) = P (y : EReal))
    {a : ℕ → ℝ} (ha_mem : ∀ k, a k ∈ interior I)
    (ha_lim : Tendsto (fun k ↦ (a k : EReal)) atTop (𝓝 e))
    (n : ℕ) (u : Fin n → ℝ≥0) (f : C((Fin n → EReal), ℝ)) :
    Tendsto (fun k ↦ ∫ w, f (fun i ↦ w.1 (u i)) ∂P (a k : EReal)) atTop
      (𝓝 (∫ w, f (fun i ↦ w.1 (u i)) ∂μ)) := by
  let G : ContinuousPath EReal → ℝ := fun w ↦ f (fun i ↦ w.1 (u i))
  let s : ℕ → ContinuousPath EReal → ℝ≥0 := fun k w ↦ (firstHitTime (a k : EReal) w.1).untopD 0
  have hG_meas : Measurable G := by
    refine f.continuous.measurable.comp ?_
    exact measurable_pi_iff.2 fun i ↦ (measurable_pi_apply (u i)).comp measurable_subtype_coe
  have hs_meas : ∀ k, Measurable (s k) := fun k ↦
    (HitEvents.hit (a k : EReal)).measurable'.untopD 0
  have hT_meas : ∀ k, Measurable (fun w : ContinuousPath EReal ↦ w.shift (s k w)) := fun k ↦
    TimeValues.shift.comp ((hs_meas k).prodMk measurable_id)
  let F : ℕ → ContinuousPath EReal → ℝ := fun k w ↦ G (w.shift (s k w))
  have hF_meas : ∀ k, AEStronglyMeasurable (F k) μ := fun k ↦
    (hG_meas.comp (hT_meas k)).aestronglyMeasurable
  have hF_lim : ∀ᵐ w ∂μ, Tendsto (fun k ↦ F k w) atTop (𝓝 (G w)) := by
    have hconv_s := tendsto_untopD_firstHitTime hp he μ hμae ha_mem ha_lim
    filter_upwards [hconv_s] with w hw
    have hcoord : Tendsto (fun k ↦ (fun i : Fin n ↦ (w.shift (s k w)).1 (u i))) atTop
        (𝓝 (fun i : Fin n ↦ w.1 (u i))) := by
      rw [tendsto_pi_nhds]
      intro i
      change Tendsto (fun k ↦ w.1 (u i + s k w)) atTop (𝓝 (w.1 (u i)))
      have h2 : Tendsto (fun k ↦ u i + s k w) atTop (𝓝 (u i)) := by
        simpa [add_zero] using (tendsto_const_nhds (x := u i)).add hw
      exact (w.2.continuousAt (x := u i)).tendsto.comp h2
    exact (f.continuous.tendsto (fun i : Fin n ↦ w.1 (u i))).comp hcoord
  have hF_bound : ∀ k, ∀ᵐ w ∂μ, ‖F k w‖ ≤ ‖f‖ := fun k ↦
    Eventually.of_forall fun w ↦ ContinuousMap.norm_coe_le_norm f _
  have hF_int : Integrable (fun _ : ContinuousPath EReal ↦ ‖f‖) μ := integrable_const _
  have hdc := tendsto_integral_of_dominated_convergence (μ := μ) (F := F) (f := G)
    (fun _ ↦ ‖f‖) hF_meas hF_int hF_bound hF_lim
  have hEq : ∀ k, ∫ w, G w ∂P (a k : EReal) = ∫ w, F k w ∂μ := by
    intro k
    have hmap : μ.map (fun w : ContinuousPath EReal ↦ w.shift (s k w)) = P (a k : EReal) :=
      hμshift (a k) (ha_mem k)
    rw [← hmap]
    exact MeasureTheory.integral_map (hT_meas k).aemeasurable hG_meas.aestronglyMeasurable
  exact hdc.congr' (Eventually.of_forall fun k ↦ (hEq k).symm)

/-- [kallenberg2021], Theorem 33.13: the law of a diffusion started at an entrance boundary leaves
the boundary at once, stays in the closure of the interval and never returns to the boundary, and is
the limit in law of the diffusions started from interior points approaching the boundary, for every
continuous function of finitely many coordinates. -/
theorem entrance (hp : IsRegularDiffusion I P) (he : IsEntranceBoundary I P e) :
    ∃ μ : Measure (ContinuousPath EReal), IsProbabilityMeasure μ ∧
      (∀ᵐ w ∂μ, w.1 0 = e ∧ ∀ t, 0 < t → w.1 t ∈ closure ((↑) '' I : Set EReal) ∧ w.1 t ≠ e) ∧
      ∀ (n : ℕ) (u : Fin n → ℝ≥0) (f : C((Fin n → EReal), ℝ)),
        Tendsto (fun z ↦ ∫ w, f (fun i ↦ w.1 (u i)) ∂P z) (𝓝[((↑) '' interior I : Set EReal)] e)
          (𝓝 (∫ w, f (fun i ↦ w.1 (u i)) ∂μ)) := by
  obtain ⟨μ, hμprob, hμae, hμshift⟩ := DescentPath.sew hp he
  refine ⟨μ, hμprob, hμae, fun n u f ↦ ?_⟩
  refine tendsto_iff_seq_tendsto.2 fun z hz ↦ ?_
  obtain ⟨hzne, hzm⟩ := tendsto_nhdsWithin_iff.1 hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hzm
  let a : ℕ → ℝ := fun j ↦ (hN (j + N) (Nat.le_add_left N j)).choose
  have ha_mem : ∀ j, a j ∈ interior I := fun j ↦
    (hN (j + N) (Nat.le_add_left N j)).choose_spec.1
  have ha_eq : ∀ j, (a j : EReal) = z (j + N) := fun j ↦
    (hN (j + N) (Nat.le_add_left N j)).choose_spec.2
  have ha_lim : Tendsto (fun j ↦ (a j : EReal)) atTop (𝓝 e) := by
    have hfun : (fun j ↦ (a j : EReal)) = fun j ↦ z (j + N) := funext ha_eq
    rw [hfun]
    exact hzne.comp (tendsto_add_atTop_nat N)
  have hmain := tendsto_integral_comp_shift hp he μ hμae (fun y hy ↦ (hμshift y hy).2) ha_mem ha_lim n u f
  have hmain_z : Tendsto (fun j ↦ ∫ w, f (fun i ↦ w.1 (u i)) ∂P (z (j + N))) atTop
      (𝓝 (∫ w, f (fun i ↦ w.1 (u i)) ∂μ)) :=
    hmain.congr' (Eventually.of_forall fun j ↦ by rw [ha_eq j])
  exact (tendsto_add_atTop_iff_nat N).1 hmain_z

end EntranceLimit

end Kallenberg.Internal.OneDimensionalDiffusions
