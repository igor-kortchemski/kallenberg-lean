/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.WalkBlocks
public import Kallenberg.Internal.FunctionalConvergence.InterpolatedWalkConvergence
-- `import all` for the private `iIndepFun_sum_sub_sum`
import all Kallenberg.Internal.FunctionalConvergence.InterpolatedWalkConvergence
import Kallenberg.Internal.RandomWalk.Returns
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-! # Auxiliary results: Ordered increments and finite projections

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.WalkFinite

/-- If random walks `Y n` on `ℝᵈ` converge in distribution at the blocks `⌊r n⌋₊` to a Lévy process
`Z` at time `1`, with `r n → ∞`, then their finite-dimensional projections at the times
`⌊r n * t⌋₊` converge to those of `Z`. -/
theorem tendstoInFiniteDimDistribution_grid {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ∀ n, ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))}
    {r : ℕ → ℝ≥0}
    (hy : ∀ n, IsRandomWalk (Y n) (P n))
    (hz : IsLevyProcess (fun t ω => Z ω t) P')
    (hr : Tendsto r atTop atTop)
    (h : TendstoInDistribution (fun n => Y n ⌊r n⌋₊) atTop (fun ω => Z ω 1) P P') :
    TendstoInFiniteDimDistribution (fun n t => Y n ⌊r n * t⌋₊) atTop (fun t ω => Z ω t) Set.univ P P' := by
  intro k times _
  let E := EuclideanSpace ℝ (Fin d)
  let σ := Tuple.sort times
  let s : Fin (k + 1) → ℝ≥0 := Fin.cons 0 (times ∘ σ)
  have hs0 : s 0 = 0 := rfl
  have hss (i : Fin k) : s i.succ = times (σ i) := rfl
  have hs : Monotone s := by
    intro a b hab
    induction a using Fin.cases with
    | zero => exact zero_le
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd hab (not_le.2 (Fin.succ_pos a))
      | succ b => exact Tuple.monotone_sort times (Fin.succ_le_succ_iff.1 hab)
  let c (n : ℕ) (i : Fin (k + 1)) : ℕ := ⌊r n * s i⌋₊
  have hc (n : ℕ) : Monotone (c n) := fun a b hab ↦ Nat.floor_mono (mul_le_mul_right (hs hab) _)
  let ζ : ∀ n, ℕ → Ω n → E := fun n j ω => Y n (j + 1) ω - Y n j ω
  let X : ∀ n, Fin k → Ω n → E := fun n i ω =>
    ∑ j ∈ Finset.range (c n i.succ), ζ n j ω - ∑ j ∈ Finset.range (c n i.castSucc), ζ n j ω
  let W : Fin k → Ω' → E := fun i ω => Z ω (s i.succ) - Z ω (s i.castSucc)
  have hζ_ae (n j : ℕ) : AEMeasurable (ζ n j) (P n) :=
    (hy n).identDistrib_step j |>.aemeasurable_fst
  have hX_indep (n : ℕ) : iIndepFun (X n) (P n) :=
    Kallenberg.Internal.FunctionalConvergence.iIndepFun_sum_sub_sum (hy n).iIndepFun_step (hζ_ae n) (hc n)
  have hW_indep : iIndepFun W P' := by
    simpa [W] using hz.hasIndepIncrements k s hs
  have hXlaw (i : Fin k) (n : ℕ) :
      IdentDistrib (X n i) (fun ω => Y n (c n i.succ - c n i.castSucc) ω) (P n) (P n) := by
    have hshift₀ := (Kallenberg.Internal.RandomWalk.identDistrib_shift (hy n) (c n i.castSucc)).comp
      (measurable_pi_apply (c n i.succ - c n i.castSucc))
    have hshift : IdentDistrib (fun ω => Y n (c n i.succ) ω - Y n (c n i.castSucc) ω)
        (fun ω => Y n (c n i.succ - c n i.castSucc) ω) (P n) (P n) := by
      simpa [Function.comp_def, Nat.add_sub_of_le (hc n i.castSucc_le_succ)] using hshift₀
    have hae : X n i =ᵐ[P n] fun ω => Y n (c n i.succ) ω - Y n (c n i.castSucc) ω := by
      filter_upwards [Kallenberg.Internal.RandomWalk.ae_forall_eq_sum_steps (hy n)] with ω hω
      show (∑ j ∈ Finset.range (c n i.succ), (Y n (j + 1) ω - Y n j ω)) -
          (∑ j ∈ Finset.range (c n i.castSucc), (Y n (j + 1) ω - Y n j ω)) =
        Y n (c n i.succ) ω - Y n (c n i.castSucc) ω
      rw [← hω (c n i.succ), ← hω (c n i.castSucc)]
    exact (IdentDistrib.of_ae_eq hshift.aemeasurable_fst hae.symm).symm.trans hshift
  have hWlaw (i : Fin k) :
      IdentDistrib (W i) (fun ω => Z ω (s i.succ - s i.castSucc)) P' P' := by
    have hle : s i.castSucc ≤ s i.succ := hs i.castSucc_le_succ
    have hstat : IdentDistrib (W i) (fun ω => Z ω (s i.succ - s i.castSucc) - Z ω 0) P' P' := by
      simpa [W, add_tsub_cancel_of_le hle, zero_add] using
        hz.hasStationaryIncrements (s i.castSucc) 0 (s i.succ - s i.castSucc)
    have h0 : (fun ω => Z ω (s i.succ - s i.castSucc) - Z ω 0) =ᵐ[P']
        (fun ω => Z ω (s i.succ - s i.castSucc)) := by
      filter_upwards [hz.zero] with ω hω
      simp [hω]
    exact hstat.trans (IdentDistrib.of_ae_eq hstat.aemeasurable_snd h0)
  have hXi (i : Fin k) : TendstoInDistribution (fun n ω => X n i ω) atTop (W i) P P' := by
    have hblock_i : TendstoInDistribution (fun n ω => Y n (c n i.succ - c n i.castSucc) ω) atTop
        (fun ω => Z ω (s i.succ - s i.castSucc)) P P' := by
      refine Kallenberg.Internal.FunctionalConvergence.WalkBlocks.tendstoInDistribution_of_block_ratio hy hz hr h
        (fun n => c n i.succ - c n i.castSucc) (s i.succ - s i.castSucc) ?_
      have hle : s i.castSucc ≤ s i.succ := hs i.castSucc_le_succ
      rw [NNReal.coe_sub hle]
      refine ((Kallenberg.Internal.FunctionalConvergence.WalkBlocks.tendsto_floor_mul_div hr
          (tendsto_const_nhds (x := s i.succ))).sub
        (Kallenberg.Internal.FunctionalConvergence.WalkBlocks.tendsto_floor_mul_div hr
          (tendsto_const_nhds (x := s i.castSucc)))).congr fun n => ?_
      rw [Nat.cast_sub (hc n i.castSucc_le_succ), sub_div]
    refine { forall_aemeasurable := fun n => (hXlaw i n).aemeasurable_fst
             aemeasurable_limit := (hWlaw i).aemeasurable_fst
             tendsto := ?_ }
    have hf : (fun n => (⟨(P n).map (X n i), inferInstance⟩ : ProbabilityMeasure E)) =
        (fun n => (⟨(P n).map (fun ω => Y n (c n i.succ - c n i.castSucc) ω), inferInstance⟩ :
          ProbabilityMeasure E)) := by
      funext n
      exact Subtype.ext (hXlaw i n).map_eq
    have hν : (⟨P'.map (W i), inferInstance⟩ : ProbabilityMeasure E) =
        (⟨P'.map (fun ω => Z ω (s i.succ - s i.castSucc)), inferInstance⟩ : ProbabilityMeasure E) :=
      Subtype.ext (hWlaw i).map_eq
    rw [hf, hν]
    exact hblock_i.tendsto
  have hpi_left (n : ℕ) :
      ProbabilityMeasure.pi (fun i : Fin k => (⟨(P n).map (X n i), inferInstance⟩ : ProbabilityMeasure E)) =
        (⟨(P n).map (fun ω i => X n i ω), inferInstance⟩ : ProbabilityMeasure (Fin k → E)) := by
    apply Subtype.ext
    change Measure.pi (fun i : Fin k => (P n).map (X n i)) = (P n).map (fun ω i => X n i ω)
    exact ((iIndepFun_iff_map_fun_eq_pi_map (μ := P n) (f := X n)
      (fun i => (hXi i).forall_aemeasurable n)).1 (hX_indep n)).symm
  have hpi_right :
      ProbabilityMeasure.pi (fun i : Fin k => (⟨P'.map (W i), inferInstance⟩ : ProbabilityMeasure E)) =
        (⟨P'.map (fun ω i => W i ω), inferInstance⟩ : ProbabilityMeasure (Fin k → E)) := by
    apply Subtype.ext
    change Measure.pi (fun i : Fin k => P'.map (W i)) = P'.map (fun ω i => W i ω)
    exact ((iIndepFun_iff_map_fun_eq_pi_map (μ := P') (f := W)
      (fun i => (hXi i).aemeasurable_limit)).1 hW_indep).symm
  have hvec : TendstoInDistribution (fun n ω i => X n i ω) atTop (fun ω i => W i ω) P P' := by
    refine { forall_aemeasurable := fun n => aemeasurable_pi_iff.2 fun i => (hXi i).forall_aemeasurable n
             aemeasurable_limit := aemeasurable_pi_iff.2 fun i => (hXi i).aemeasurable_limit
             tendsto := ?_ }
    let ν : Fin k → ProbabilityMeasure E := fun i => ⟨P'.map (W i), inferInstance⟩
    let f : ℕ → Fin k → ProbabilityMeasure E := fun n i => ⟨(P n).map (X n i), inferInstance⟩
    have hpi_tendsto : Tendsto f atTop (𝓝 ν) :=
      (tendsto_pi_nhds (f := f) (g := ν)).2 fun i => (hXi i).tendsto
    have hpi : Tendsto (fun n => ProbabilityMeasure.pi (f n)) atTop (𝓝 (ProbabilityMeasure.pi ν)) :=
      ((ProbabilityMeasure.continuous_pi (α := fun _ : Fin k => E)).tendsto ν).comp hpi_tendsto
    rw [show (fun n => (⟨(P n).map (fun ω i => X n i ω), inferInstance⟩ : ProbabilityMeasure (Fin k → E)))
          = (fun n => ProbabilityMeasure.pi (f n)) by
        funext n; exact (hpi_left n).symm,
        show (⟨P'.map (fun ω i => W i ω), inferInstance⟩ : ProbabilityMeasure (Fin k → E))
          = ProbabilityMeasure.pi ν by exact hpi_right.symm]
    exact hpi
  let g : (Fin k → E) → (Fin k → E) := fun y i => ∑ j ∈ Finset.Iic (σ.symm i), y j
  have hg : Continuous g := by fun_prop
  refine (hvec.continuous_comp hg).congr (fun n => ?_) ?_
  · filter_upwards [Kallenberg.Internal.RandomWalk.ae_forall_eq_sum_steps (hy n)] with ω hω
    funext i
    simp only [Function.comp_apply, g, X]
    rw [Fin.sum_Iic_sub (σ.symm i) (fun a => ∑ j ∈ Finset.range (c n a), ζ n j ω)]
    have hc0 : c n 0 = 0 := by simp [c, hs0]
    have hcsucc : c n (σ.symm i).succ = ⌊r n * times i⌋₊ := by
      simp [c, hss, σ]
    rw [hc0, hcsucc]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    exact (hω ⌊r n * times i⌋₊).symm
  · filter_upwards [hz.zero] with ω hω
    funext i
    simp only [Function.comp_apply, g, W]
    rw [Fin.sum_Iic_sub (σ.symm i) (fun a => Z ω (s a))]
    have hssucc : s (σ.symm i).succ = times i := by simp [hss, σ]
    rw [hssucc, hs0, hω, sub_zero]

end Kallenberg.Internal.FunctionalConvergence.WalkFinite
