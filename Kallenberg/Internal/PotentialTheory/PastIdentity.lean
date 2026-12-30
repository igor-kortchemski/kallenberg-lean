/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.PotentialTheory.SpatialSlices
public import Kallenberg.Internal.PotentialTheory.StoppedSlices
public import Kallenberg.Internal.PotentialTheory.BackwardMesh
-- `import all` for the private `abs_backward_le`
import all Kallenberg.Internal.PotentialTheory.BackwardMesh

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.Basic
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration

/-! # Auxiliary results: Backward martingale identity on every past event

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.CauchyUniqueness`.

For a weak solution and a bounded solution `u` of the Cauchy problem on `[0, ε]`, the values
`u (T - t) (x t)`, for `T - ε ≤ t ≤ T`, have the same integral on every event of the past of `t` as
the terminal value `f (x T)`. -/

@[expose] public section

open ContinuousMap Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

namespace PastIdentity

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations Kallenberg.Internal.PotentialTheory.SliceEstimate

/-- Suppose that for each `z ∈ [0, ε]` the corresponding compensated primitive with parameter `z`
stopped at `τ` is a martingale. If `s ≤ T` and `T - s ≤ ε`, every dyadic sum of the increments over
`[s, T]` is integrable on each event measurable at time `s` and has integral zero there. -/
private lemma integral_total_eq_zero {E Ω : Type} [TopologicalSpace E] {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : Ω → C(ℝ≥0, E)} {u V : ℝ → E → ℝ} {ε : ℝ} {τ : Ω → ℝ≥0}
    (hm : ∀ z ∈ Set.Icc 0 ε, Martingale (fun t ω ↦ compensated u V (X ω) (τ ω) z t) 𝓕 P)
    {s T : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) (n : ℕ) :
    Integrable (fun ω ↦ BackwardMesh.total u V (X ω) s T (τ ω) n) (P.restrict A) ∧
      ∫ ω in A, BackwardMesh.total u V (X ω) s T (τ ω) n ∂P = 0 := by
  have hz : ∀ k ∈ Finset.range (2 ^ n), (T : ℝ) - ↑(BackwardMesh.grid s T n k) ∈ Set.Icc 0 ε := by
    intro k hk
    have h1 : s ≤ BackwardMesh.grid s T n k := le_self_add
    have h2 : BackwardMesh.grid s T n k ≤ T :=
      (add_le_add_right (dyadicPartition_le_top _ n (Finset.mem_range.1 hk).le) s).trans (add_tsub_cancel_of_le hs).le
    have h1' : (s : ℝ) ≤ BackwardMesh.grid s T n k := NNReal.coe_le_coe.2 h1
    have h2' : (BackwardMesh.grid s T n k : ℝ) ≤ T := NNReal.coe_le_coe.2 h2
    exact ⟨sub_nonneg.2 h2', by linarith⟩
  have hi : ∀ k ∈ Finset.range (2 ^ n), ∀ t, Integrable (fun ω ↦
      compensated u V (X ω) (τ ω) ((T : ℝ) - ↑(BackwardMesh.grid s T n k)) t) (P.restrict A) :=
    fun k hk t ↦ ((hm _ (hz k hk)).integrable t).integrableOn
  have hi' : ∀ k ∈ Finset.range (2 ^ n), Integrable (fun ω ↦
      compensated u V (X ω) (τ ω) ((T : ℝ) - ↑(BackwardMesh.grid s T n k)) (BackwardMesh.grid s T n (k + 1)) -
        compensated u V (X ω) (τ ω) ((T : ℝ) - ↑(BackwardMesh.grid s T n k)) (BackwardMesh.grid s T n k))
      (P.restrict A) := fun k hk ↦ (hi k hk _).sub (hi k hk _)
  unfold BackwardMesh.total
  dsimp only
  refine ⟨integrable_finsetSum _ hi', ?_⟩
  rw [integral_finsetSum _ hi']
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hsp : s ≤ BackwardMesh.grid s T n k := le_self_add
  have hpq : BackwardMesh.grid s T n k ≤ BackwardMesh.grid s T n (k + 1) :=
    add_le_add_right (dyadicPartition_mono _ n k.le_succ) s
  rw [integral_sub (hi k hk _) (hi k hk _), sub_eq_zero]
  exact ((hm _ (hz k hk)).setIntegral_eq hpq (𝓕.mono hsp A hA)).symm

/-- Let `Q` be the law of a weak solution of the equation `(σ, b)`, and `u` a solution on `[0, ε]`,
bounded by `c`, of the Cauchy problem `∂_t u = A u`, `u 0 = f`, for the operator `A` of `(σ σᵀ, b)`.
If `s ≤ T` and `T - s ≤ ε`, then `f (x T)` and `u (T - s) (x s)` have the same integral under `Q` on
every event of the evaluation filtration at time `s`. -/
theorem onPast {d r : ℕ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)}
    (hQ : IsWeakSolutionLaw (stateFunctional σ) (stateFunctional b) Q)
    {ε : ℝ} (hε : 0 < ε) {f : (Fin d → ℝ) → ℝ} {u : ℝ → (Fin d → ℝ) → ℝ}
    {c : ℝ} (hb : ∀ z ∈ Set.Icc 0 ε, ∀ y, |u z y| ≤ c)
    (hu : IsCauchySolutionOn (fun g x ↦ secondOrderOperator (σ x * (σ x).transpose) (b x) g x)
      0 f u (Set.Icc 0 ε))
    {s T : ℝ≥0} (hs : s ≤ T) (he : (T : ℝ) - ↑s ≤ ε)
    {D : Set C(ℝ≥0, Fin d → ℝ)} (hD : MeasurableSet[evalFiltration (Fin d → ℝ) s] D) :
    (∫ x in D, f (x T) ∂Q) = ∫ x in D, u ((T : ℝ) - ↑s) (x s) ∂Q := by
  obtain ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩ := hQ
  have : 𝓕.IsRightContinuous := hX.isRightContinuous
  have hXa : Adapted 𝓕 fun t ω ↦ X ω t := hX.adapted
  have hXm : Measurable X := measurable_of_adapted_eval hXa
  have hA : MeasurableSet[𝓕 s] (X ⁻¹' D) := measurable_evalFiltration_of_adapted hXa s hD
  have hf : u 0 = f := funext hu.initial
  have h0 : (0 : ℝ) ∈ Set.Icc 0 ε := ⟨le_rfl, hε.le⟩
  have hsT : (T : ℝ) - ↑s ∈ Set.Icc 0 ε := ⟨sub_nonneg.2 (NNReal.coe_le_coe.2 hs), he⟩
  have hcont : ∀ z ∈ Set.Icc 0 ε, Continuous (u z) := fun z hz ↦ (hu.contDiffOneTwoOn.contDiff z hz).continuous
  have hmeas : ∀ z ∈ Set.Icc 0 ε, ∀ t : ℝ≥0, Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ u z (x t) :=
    fun z hz t ↦ (hcont z hz).measurable.comp (ContinuousMap.measurable_eval t)
  have hD' : MeasurableSet D := (evalFiltration (Fin d → ℝ)).le s _ hD
  rw [← hf, setIntegral_map hD' (hmeas 0 h0 T).aestronglyMeasurable hXm.aemeasurable,
    setIntegral_map hD' (hmeas _ hsT s).aestronglyMeasurable hXm.aemeasurable]
  obtain ⟨V, hv, hd, hml⟩ := SpatialSlices.slices hX hε hu
  obtain ⟨τ, hτ, hloc⟩ := StoppedSlices.localize hX.isCompleteFor hXa isCompact_Icc hb hv hml T
  -- the stopped difference, for a fixed stop index, is a limit of dyadic sums with zero integral
  have hstop (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ backward u (X ω) s T (τ k ω) T - backward u (X ω) s T (τ k ω) s)
        (P.restrict (X ⁻¹' D)) ∧
      ∫ ω in X ⁻¹' D, (backward u (X ω) s T (τ k ω) T - backward u (X ω) s T (τ k ω) s) ∂P = 0 := by
    obtain ⟨K, hk, hK, hmart⟩ := hloc k
    have hz := integral_total_eq_zero (X := X) (τ := τ k) hmart hs he hA
    have hlim ω := BackwardMesh.limit hb hv hd (X ω) hs he hk (hK ω)
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hz n).1.aestronglyMeasurable)
      (.of_forall fun ω ↦ (hlim ω).1), ?_⟩
    have ht := tendsto_integral_of_dominated_convergence (μ := P.restrict (X ⁻¹' D))
      (fun _ ↦ 2 * c + 2 * K * (T : ℝ)) (fun n ↦ (hz n).1.aestronglyMeasurable) (integrable_const _)
      (fun n ↦ .of_forall fun ω ↦ (hlim ω).2 n) (.of_forall fun ω ↦ (hlim ω).1)
    simp only [(hz _).2] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  -- the stop is removed
  have hW (k : ℕ) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) : |backward u (X ω) s T (τ k ω) t| ≤ c :=
    BackwardMesh.abs_backward_le hb (X ω) hs he ht
  have ht := tendsto_integral_of_dominated_convergence (μ := P.restrict (X ⁻¹' D))
    (f := fun ω ↦ u 0 (X ω T) - u ((T : ℝ) - ↑s) (X ω s))
    (fun _ ↦ c + c) (fun k ↦ (hstop k).1) (integrable_const _)
    (fun k ↦ .of_forall fun ω ↦ (abs_sub _ _).trans (add_le_add (hW k ω T le_rfl) (hW k ω s hs)))
    (by
      filter_upwards [ae_restrict_of_ae hτ] with ω hω
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hω] with k hk
      simp only [backward, hk, min_self, max_eq_right hs, min_eq_left hs, max_self, sub_self])
  simp only [(hstop _).2] at ht
  have hint : ∀ z ∈ Set.Icc 0 ε, ∀ t : ℝ≥0, Integrable (fun ω ↦ u z (X ω t)) (P.restrict (X ⁻¹' D)) :=
    fun z hz t ↦ (integrable_const c).mono' ((hmeas z hz t).comp hXm).aestronglyMeasurable
      (.of_forall fun ω ↦ hb z hz _)
  have h := tendsto_nhds_unique ht tendsto_const_nhds
  rw [integral_sub (hint 0 h0 T) (hint _ hsT s)] at h
  exact sub_eq_zero.1 h

end PastIdentity

end Kallenberg.Internal.PotentialTheory
