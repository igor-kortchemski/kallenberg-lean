/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.SurvivingLaws
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: From surviving prefixes to stopped paths

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.LastExitReversal`.

The last exit time `γ` is approximated from below by the preceding point of the mesh `1 / (n + 1)`.
On each cell of the mesh, the identity for the finite-dimensional tests on survival gives the
reversal of the path stopped at that point; the mesh then tends to `0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory

/-- The last point of the mesh `1 / (n + 1)` strictly before `s`, and `0` for `s = 0`. -/
private noncomputable def meshBefore (n : ℕ) (s : ℝ≥0) : ℝ≥0 := ((⌈s * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma measurable_meshBefore (n : ℕ) : Measurable (meshBefore n) := by
  have h : Measurable fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ≥0) / (n + 1) := measurable_from_top
  exact h.comp (Nat.measurable_ceil.comp (measurable_id.mul_const _))

private lemma meshBefore_le (n : ℕ) (s : ℝ≥0) : meshBefore n s ≤ s := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  rw [meshBefore, div_le_iff₀ hn]
  rcases Nat.eq_zero_or_pos ⌈s * (n + 1)⌉₊ with h | h
  · simp [h]
  · exact (Nat.lt_ceil.1 (Nat.sub_lt h one_pos)).le

private lemma le_meshBefore_add (n : ℕ) (s : ℝ≥0) : s ≤ meshBefore n s + 1 / (n + 1) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  rw [meshBefore, ← add_div, le_div_iff₀ hn]
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast (by omega : ⌈s * (n + 1)⌉₊ ≤ ⌈s * (n + 1)⌉₊ - 1 + 1)

private lemma tendsto_meshBefore (s : ℝ≥0) : Tendsto (fun n ↦ meshBefore n s) atTop (𝓝 s) := by
  have h0 : Tendsto (fun n : ℕ ↦ s - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (s - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [tsub_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
    (fun n ↦ tsub_le_iff_right.2 (le_meshBefore_add n s)) fun n ↦ meshBefore_le n s

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The event that `γ` is in a cell of the mesh is the difference of two events of survival. -/
private lemma survival_eq_union {Ω : Type*} (γ : Ω → WithTop ℝ≥0) (n k : ℕ) :
    {ω | (((k : ℝ≥0) / (n + 1) : ℝ≥0) : WithTop ℝ≥0) < γ ω} =
      {ω | ⌈(γ ω).untopD 0 * (n + 1)⌉₊ = k + 1} ∪ {ω | ((((k + 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0) : WithTop ℝ≥0) < γ ω} := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, Nat.ceil_eq_iff k.succ_ne_zero, Nat.succ_eq_add_one, add_tsub_cancel_right]
  induction γ ω using WithTop.recTopCoe with
  | top => exact ⟨fun _ ↦ Or.inr (WithTop.coe_lt_top _), fun _ ↦ WithTop.coe_lt_top _⟩
  | coe r =>
    rw [WithTop.untopD_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe, div_lt_iff₀ hn, div_lt_iff₀ hn]
    refine ⟨fun h ↦ (le_or_gt _ _).imp (fun h' ↦ ⟨h, h'⟩) id, fun h ↦ h.elim And.left fun h ↦ lt_trans ?_ h⟩
    exact_mod_cast k.lt_succ_self

/-- The reversal of the finite-dimensional tests, for the path stopped at the last point of the mesh
before the last exit time. -/
private lemma lintegral_meshBefore (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) {ι : Type} [Fintype ι] (t : ι → ℝ≥0)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) (n : ℕ) :
    ∫⁻ ω, (f fun i ↦ ω.1 (min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i)) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q =
      ∫⁻ ω, (f fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i)) : ℝ≥0∞)
        ∂(equilibriumMeasure Q D K).bind Q := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hlast : Measurable (lastExitTime D K) := RandomEvaluation.last hD hK.1.isClosed
  set P := (equilibriumMeasure Q D K).bind Q
  let N : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℕ := fun ω ↦ ⌈(lastExitTime D K ω).untopD 0 * (n + 1)⌉₊
  have hN : Measurable N := Nat.measurable_ceil.comp ((hlast.untopD 0).mul_const _)
  have hcell : ∀ k, MeasurableSet {ω | N ω = k} := fun k ↦ hN (measurableSet_singleton k)
  have hdisj : Pairwise (Function.onFun Disjoint fun k ↦ {ω | N ω = k}) := fun j k hjk ↦
    Set.disjoint_left.2 fun ω (h1 : N ω = j) (h2 : N ω = k) ↦ hjk (h1.symm.trans h2)
  have huniv : ⋃ k, {ω | N ω = k} = Set.univ := Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.2 ⟨N ω, rfl⟩
  rw [← setLIntegral_univ, ← setLIntegral_univ (μ := P) (fun ω ↦ (f fun i ↦ ω.1 (_ - _) : ℝ≥0∞)), ← huniv,
    lintegral_iUnion hcell hdisj, lintegral_iUnion hcell hdisj]
  refine tsum_congr fun k ↦ ?_
  cases k with
  | zero =>
    refine setLIntegral_congr_fun (hcell 0) fun ω (hω : N ω = 0) ↦ ?_
    have hn : (0 : ℝ≥0) < n + 1 := by positivity
    have h0 : (lastExitTime D K ω).untopD 0 = 0 :=
      (mul_eq_zero.1 (le_antisymm (Nat.ceil_eq_zero.1 hω) zero_le)).resolve_right hn.ne'
    have h1 : meshBefore n 0 = 0 := le_antisymm (meshBefore_le n 0) zero_le
    simp only [h0, h1, zero_tsub, min_eq_left (zero_le (a := t _))]
  | succ k =>
    -- on this cell the point of the mesh is `k / (n + 1)`
    have hr : ∀ ω, N ω = k + 1 → meshBefore n ((lastExitTime D K ω).untopD 0) = (k : ℝ≥0) / (n + 1) := fun ω hω ↦ by
      change (((N ω - 1 : ℕ) : ℝ≥0)) / (n + 1) = _
      rw [hω, add_tsub_cancel_right]
    let v : ι → ℝ≥0 := fun i ↦ min ((k : ℝ≥0) / (n + 1)) (t i)
    have hle : (k : ℝ≥0) / (n + 1) ≤ ((k + 1 : ℕ) : ℝ≥0) / (n + 1) := by
      gcongr
      exact k.le_succ
    have h1 := SurvivingLaws.prefix hQ hD hG hK v _ (fun i ↦ min_le_left _ _) f
    have h2 := SurvivingLaws.prefix hQ hD hG hK v _ (fun i ↦ (min_le_left _ _).trans hle) f
    have hS : MeasurableSet {ω | ((((k + 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω} :=
      measurableSet_lt measurable_const hlast
    have hd : Disjoint {ω | N ω = k + 1} {ω | ((((k + 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω} := by
      refine Set.disjoint_left.2 fun ω (hω : N ω = k + 1) hlt ↦ ?_
      have hn : (0 : ℝ≥0) < n + 1 := by positivity
      rw [Set.mem_ofPred_eq] at hlt
      have hle' := ((Nat.ceil_eq_iff k.succ_ne_zero).1 hω).2
      induction hγ : lastExitTime D K ω using WithTop.recTopCoe with
      | top => simp [N, hγ] at hω
      | coe r =>
        rw [hγ, WithTop.coe_lt_coe, div_lt_iff₀ hn] at hlt
        rw [hγ, WithTop.untopD_coe] at hle'
        exact absurd hlt (not_lt.2 hle')
    rw [survival_eq_union (lastExitTime D K) n k, lintegral_union hS hd, lintegral_union hS hd, h2] at h1
    have hfin : ∫⁻ ω in {ω | ((((k + 1 : ℕ) : ℝ≥0) / (n + 1) : ℝ≥0) : WithTop ℝ≥0) < lastExitTime D K ω},
        (f (fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - v i)) : ℝ≥0∞) ∂P ≠ ⊤ := by
      refine ((lintegral_mono fun ω ↦ ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f _)).trans_lt ?_).ne
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
    have h3 := (ENNReal.add_left_inj hfin).1 h1
    refine (setLIntegral_congr_fun (hcell (k + 1)) fun ω hω ↦ ?_).trans
      (h3.trans (setLIntegral_congr_fun (hcell (k + 1)) fun ω hω ↦ ?_))
    · simp only [hr ω hω, v]
    · simp only [hr ω hω, v]

/-- Reversal of the finite-dimensional laws at the last exit time: let `K` be a compact subset of
the Greenian open set `D`, with regular boundary, and `γ` its last exit time, replaced by `0` where
it is infinite. Under the mixture of the laws of the Brownian family by the equilibrium measure of
`K`, a bounded continuous test of the path stopped at `γ`, at finitely many times, has the same
integral as the same test of the path reversed at `γ`. -/
theorem StoppedLaws.lintegral_stopped_eq_reversed (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) {ι : Type} [Fintype ι] (t : ι → ℝ≥0)
    (f : (ι → EuclideanSpace ℝ (Fin d)) →ᵇ ℝ≥0) :
    ∫⁻ ω, (f fun i ↦ ω.1 (min ((lastExitTime D K ω).untopD 0) (t i)) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q =
      ∫⁻ ω, (f fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - t i) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hγ : Measurable fun ω ↦ (lastExitTime D K ω).untopD 0 := (RandomEvaluation.last hD hK.1.isClosed).untopD 0
  have hfc : Measurable fun z : ι → EuclideanSpace ℝ (Fin d) ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  have hb : ∀ z, (f z : ℝ≥0∞) ≤ (nndist f 0 : ℝ≥0) := fun z ↦
    ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound f z)
  have hbfin : ∫⁻ _, ((nndist f 0 : ℝ≥0) : ℝ≥0∞) ∂(equilibriumMeasure Q D K).bind Q ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
  have hmin : ∀ n i, Measurable fun ω ↦ min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i) := fun n i ↦
    ((measurable_meshBefore n).comp hγ).min measurable_const
  have hlim : ∀ (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) i,
      Tendsto (fun n ↦ min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i)) atTop
        (𝓝 (min ((lastExitTime D K ω).untopD 0) (t i))) := fun ω i ↦ (tendsto_meshBefore _).min tendsto_const_nhds
  have h1 := tendsto_lintegral_of_dominated_convergence (μ := (equilibriumMeasure Q D K).bind Q)
    (F := fun n ω ↦ (f fun i ↦ ω.1 (min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i)) : ℝ≥0∞))
    (f := fun ω ↦ (f fun i ↦ ω.1 (min ((lastExitTime D K ω).untopD 0) (t i)) : ℝ≥0∞)) _
    (fun n ↦ hfc.comp (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval_time (hmin n i)))
    (fun n ↦ ae_of_all _ fun ω ↦ hb _) hbfin
    (ae_of_all _ fun ω ↦ ((ENNReal.continuous_coe.comp f.continuous).tendsto _).comp
      (tendsto_pi_nhds.2 fun i ↦ (ω.2.tendsto _).comp (hlim ω i)))
  have h2 := tendsto_lintegral_of_dominated_convergence (μ := (equilibriumMeasure Q D K).bind Q)
    (F := fun n ω ↦ (f fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 -
      min (meshBefore n ((lastExitTime D K ω).untopD 0)) (t i)) : ℝ≥0∞))
    (f := fun ω ↦ (f fun i ↦ ω.1 ((lastExitTime D K ω).untopD 0 - t i) : ℝ≥0∞)) _
    (fun n ↦ hfc.comp (measurable_pi_iff.2 fun i ↦ Internal.LocalTime.measurable_continuousPath_eval_time (hγ.sub (hmin n i))))
    (fun n ↦ ae_of_all _ fun ω ↦ hb _) hbfin
    (ae_of_all _ fun ω ↦ ((ENNReal.continuous_coe.comp f.continuous).tendsto _).comp
      (tendsto_pi_nhds.2 fun i ↦ (ω.2.tendsto _).comp (by
        have h := (tendsto_const_nhds (x := (lastExitTime D K ω).untopD 0)).sub (hlim ω i)
        rwa [tsub_min] at h)))
  exact tendsto_nhds_unique (h1.congr fun n ↦ lintegral_meshBefore hQ hD hG hK t f n) h2

/-- [kallenberg2021], Theorem 34.18: let `K` be a compact subset of the Greenian open set `D`, with
regular boundary, `γ = γ_K^D` the last exit time and `μ = μ_K^D` the equilibrium measure. Under
`P_μ = ∫ P_x μ(dx)`, which is not normalized, the stopped process `t ↦ X_{γ ∧ t}` and the reversed
one `t ↦ X_{(γ - t)₊}` have the same law. The laws are measures on the product space; both maps take
their values in the continuous paths, and the equality determines their laws on the space of
continuous paths. The subtraction is that of `ℝ≥0`. On the event `γ = ∞`, of measure `0`, `γ` is
replaced by `0`. -/
theorem map_stopped_lastExitTime_eq_map_reversed (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) :
    ((equilibriumMeasure Q D K).bind Q).map (fun ω (t : ℝ≥0) ↦ ω.1 (min ((lastExitTime D K ω).untopD 0) t)) =
      ((equilibriumMeasure Q D K).bind Q).map fun ω (t : ℝ≥0) ↦ ω.1 ((lastExitTime D K ω).untopD 0 - t) := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hγ : Measurable fun ω ↦ (lastExitTime D K ω).untopD 0 := (RandomEvaluation.last hD hK.1.isClosed).untopD 0
  have hX : ∀ t : ℝ≥0, Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 (min ((lastExitTime D K ω).untopD 0) t) := fun t ↦
    Internal.LocalTime.measurable_continuousPath_eval_time (hγ.min measurable_const)
  have hY : ∀ t : ℝ≥0, Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      ω.1 ((lastExitTime D K ω).untopD 0 - t) := fun t ↦
    Internal.LocalTime.measurable_continuousPath_eval_time (hγ.sub_const t)
  refine (map_eq_iff_forall_finset_map_restrict_eq (measurable_pi_iff.2 hX).aemeasurable
    (measurable_pi_iff.2 hY).aemeasurable).2 fun I ↦ ?_
  have hXI : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      I.restrict fun t : ℝ≥0 ↦ ω.1 (min ((lastExitTime D K ω).untopD 0) t) := measurable_pi_iff.2 fun i ↦ hX i
  have hYI : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      I.restrict fun t : ℝ≥0 ↦ ω.1 ((lastExitTime D K ω).untopD 0 - t) := measurable_pi_iff.2 fun i ↦ hY i
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f ↦ ?_
  have hfc : Measurable fun z : I → EuclideanSpace ℝ (Fin d) ↦ (f z : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  rw [lintegral_map hfc hXI, lintegral_map hfc hYI]
  exact StoppedLaws.lintegral_stopped_eq_reversed hQ hD hG hK (fun i : I ↦ (i : ℝ≥0)) f

end Kallenberg.Internal.PotentialTheory
