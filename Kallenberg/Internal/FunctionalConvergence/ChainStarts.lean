/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
-- `import all` for the private `measurable_floorMap`
import all Kallenberg.Internal.FunctionalConvergence.ChainModels
import Kallenberg.Internal.FunctionalConvergence.MovingStarts
import Kallenberg.Markov.Recurrence
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Kallenberg.Feller.Generator
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Kallenberg.Internal.Feller.ZeroAtInfty
import Kallenberg.Feller.Regularization
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Auxiliary results: Local and global recovery of transition powers

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

/-- The transition powers converge along a convergent sequence of starting points, for limits
started in `A`. -/
private lemma tendsto_transitionOp_pow_of_markovChainPathsTendstoFrom
    {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)] {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {A : Set (OnePoint S)} (hA : MeasurableSet A)
    (hT : IsFellerSemigroup T) (hM : MarkovChainPathsTendstoFrom.{u, v, w} A κ h T)
    {x : ℕ → S} {z : OnePoint S} (hx : Tendsto (fun n ↦ (x n : OnePoint S)) atTop (𝓝 z)) (hz : z ∈ A)
    {r : ℕ → ℝ≥0} {t : ℝ≥0} (hr : Tendsto r atTop (𝓝 t)) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ (κ n ^ ⌊r n / h n⌋₊).transitionOp f (x n)) atTop
      (𝓝 ((T t f).toOnePoint z)) := by
  classical
  obtain ⟨Q, hQ, -⟩ := Kallenberg.existsUnique_isFellerFamily hT
  have : IsMarkovKernel Q := (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1
  let X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S) :=
    fun n y ↦ ⟨fun s ↦ (y ⌊s / h n⌋₊ : OnePoint S),
      isCadlag_comp_floor_div (fun k ↦ (y k : OnePoint S)) (h n)⟩
  have hX : ∀ n y s, X n y s = (y ⌊s / h n⌋₊ : OnePoint S) := fun _ _ _ ↦ rfl
  have hcan := (markovChainPathsTendstoFrom_iff_canonical hQ hA hX).1 hM
  have hνconv : TendstoInDistribution (fun (_ : ℕ) (y : S) ↦ (y : OnePoint S)) atTop (fun y ↦ y)
      (fun n ↦ Measure.dirac (x n)) (Measure.dirac z) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ ↦ OnePoint.continuous_coe.measurable.aemeasurable) aemeasurable_id).2 fun g ↦ ?_
    simp only [integral_dirac]
    exact (g.continuous.tendsto z).comp hx
  have hpathconv := hcan (fun n ↦ Measure.dirac (x n)) (Measure.dirac z)
    ((ae_dirac_iff hA).2 hz) hνconv
  have hdirac : ∀ n, (Measure.dirac (x n)).bind (κ n).pathKernel = (κ n).pathKernel (x n) :=
    fun n ↦ Measure.dirac_bind (κ n).pathKernel.measurable (x n)
  have hdiracQ : (Measure.dirac z).bind Q = Q z := Measure.dirac_bind Q.measurable z
  simp only [hdirac, hdiracQ] at hpathconv
  have hXm : ∀ n, Measurable (X n) := ChainModels.measurable_floorMap hX
  have htest := MovingStarts.test hQ z hXm hpathconv hr f
  have hInt (n : ℕ) :
      ∫ w, f.toOnePoint (X n w (r n)) ∂(κ n).pathKernel (x n) =
        (κ n ^ ⌊r n / h n⌋₊).transitionOp f (x n) := by
    simp only [hX]
    have hmeas : Measurable (fun w : ℕ → S ↦ (w ⌊r n / h n⌋₊ : S)) := measurable_pi_apply _
    have hmap : ((κ n).pathKernel (x n)).map (fun w : ℕ → S ↦ (w ⌊r n / h n⌋₊ : S)) =
        (κ n ^ ⌊r n / h n⌋₊) (x n) :=
      ProbabilityTheory.Kernel.map_eval_pathKernel (κ := κ n) ⌊r n / h n⌋₊ (x n)
    change ∫ w, f.toOnePoint ((w ⌊r n / h n⌋₊ : S) : OnePoint S) ∂(κ n).pathKernel (x n) =
      ∫ y, f y ∂(κ n ^ ⌊r n / h n⌋₊) (x n)
    rw [← hmap]
    exact (integral_map hmeas.aemeasurable f.continuous.measurable.aestronglyMeasurable).symm
  exact htest.congr hInt

/-- For the path convergence in [kallenberg2021], Theorem 17.28 (iv), let `S` be locally compact,
let `T` be a Feller semigroup, and let `κ n` be probability kernels. If the path convergence
condition holds for limits started in `S`, then `(κ n)^[t / h n] f (x) → T t f (x)` uniformly for
`(t, x)` in compact subsets of `ℝ₊ × S`, for every `f ∈ C₀(S)`. It is not needed that `h n > 0` or
that `h n → 0`. -/
theorem tendstoLocallyUniformly_of_markovChainPathsTendstoFrom
    {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} [LocallyCompactSpace S] [∀ n, IsMarkovKernel (κ n)]
    (hT : IsFellerSemigroup T) (hconv : MarkovChainPathsTendstoFrom.{u, v, w} (Set.range ((↑) : S → OnePoint S)) κ h T) (f : C₀(S, ℝ)) :
    TendstoLocallyUniformly (fun n (p : ℝ≥0 × S) ↦ (κ n ^ ⌊p.1 / h n⌋₊).transitionOp f p.2) (fun p ↦ T p.1 f p.2) atTop := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.2 fun p ↦ ?_
  have h1 : Tendsto (fun q : ℕ × (ℝ≥0 × S) ↦ (κ q.1 ^ ⌊q.2.1 / h q.1⌋₊).transitionOp f q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (T p.1 f p.2)) := by
    refine Kallenberg.Internal.LimitTheorems.tendsto_uncurry_of_diagonal
      (fun n (q : ℝ≥0 × S) ↦ (κ n ^ ⌊q.1 / h n⌋₊).transitionOp f q.2) p (T p.1 f p.2) ?_
    intro s hs
    have hx : Tendsto (fun n ↦ ((s n).2 : OnePoint S)) atTop (𝓝 ((p.2 : S) : OnePoint S)) :=
      (OnePoint.continuous_coe.tendsto p.2).comp ((continuous_snd.tendsto p).comp hs)
    have hr : Tendsto (fun n ↦ (s n).1) atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hs
    have h := tendsto_transitionOp_pow_of_markovChainPathsTendstoFrom
      OnePoint.isOpen_range_coe.measurableSet hT hconv hx ⟨p.2, rfl⟩ hr f
    simpa only [ZeroAtInftyContinuousMap.toOnePoint_coe] using h
  have hcont : Continuous fun q : ℝ≥0 × S ↦ T q.1 f q.2 :=
    Kallenberg.Internal.Feller.continuous_eval_zeroAtInfty.comp
      ((((Kallenberg.continuous_and_sub_eq_integral hT).1 f).comp continuous_fst).prodMk continuous_snd)
  exact (((hcont.tendsto p).comp tendsto_snd).prodMk_nhds h1).mono_right (nhds_le_uniformity _)

namespace ChainStarts

/-- If the path laws of the Markov chains converge for all convergent initial laws, then for every
fixed time `t` and every `f ∈ C₀(S)`, the transition powers `(κ n)^[t / h n] f` converge uniformly
on `S` to `T t f`. -/
theorem tendstoUniformly_transitionOp_pow {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace S] [BorelSpace S]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)] {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hc : MarkovChainPathsTendstoFrom.{u, v, w} Set.univ κ h T) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hconv
  rw [not_eventually] at hconv
  push Not at hconv
  obtain ⟨m, hm_mono, hm_bad⟩ := extraction_of_frequently_atTop hconv
  choose x hx_bad using hm_bad
  obtain ⟨z, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq (fun k ↦ (x k : OnePoint S))
  let y : ℕ → S := fun j ↦ x (φ j)
  let n : ℕ → ℕ := fun j ↦ m (φ j)
  have hy_lim : Tendsto (fun j ↦ (y j : OnePoint S)) atTop (𝓝 z) := hφ_lim
  have hn_mono : StrictMono n := hm_mono.comp hφ_mono
  have hn_atTop : Tendsto n atTop atTop := hn_mono.tendsto_atTop
  have hbad : ∀ j, ε ≤ dist (T t f (y j)) ((κ (n j) ^ ⌊t / h (n j)⌋₊).transitionOp f (y j)) :=
    fun j ↦ hx_bad (φ j)
  have hex : ∀ k : ℕ, ∃ j, k < n j := by
    intro k
    have h := hn_atTop.eventually (eventually_ge_atTop (k + 1))
    obtain ⟨j, hj⟩ := eventually_atTop.mp h
    exact ⟨j, Nat.lt_of_succ_le (hj j le_rfl)⟩
  let s : ℕ → S := fun k ↦
    if hk : ∃ j, n j = k then y hk.choose else y (Nat.find (hex k))
  have hs_at (j : ℕ) : s (n j) = y j := by
    let hk : ∃ j', n j' = n j := ⟨j, rfl⟩
    have hs_eq : s (n j) = y hk.choose := by
      dsimp only [s]
      exact dite_eq_left hk
    rw [hs_eq]
    exact congrArg y (hn_mono.injective hk.choose_spec)
  have hs_tendsto : Tendsto (fun k ↦ (s k : OnePoint S)) atTop (𝓝 z) := by
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hy_lim.eventually hU)
    change ∀ᶠ k in atTop, (s k : OnePoint S) ∈ U
    rw [eventually_atTop]
    refine ⟨n J, fun k hk => ?_⟩
    dsimp only [s]
    split_ifs with hk_mem
    · have hnj : n hk_mem.choose = k := hk_mem.choose_spec
      have hJle : J ≤ hk_mem.choose := by
        by_contra hlt
        have hlt' : hk_mem.choose < J := Nat.lt_of_not_ge hlt
        have hlt'' := hn_mono hlt'
        omega
      exact hJ hk_mem.choose hJle
    · have hspec : k < n (Nat.find (hex k)) := Nat.find_spec (hex k)
      have hk_lt : n J < n (Nat.find (hex k)) := lt_of_le_of_lt hk hspec
      have hJlt : J < Nat.find (hex k) := hn_mono.lt_iff_lt.mp hk_lt
      exact hJ (Nat.find (hex k)) (le_of_lt hJlt)
  have hseq := tendsto_transitionOp_pow_of_markovChainPathsTendstoFrom
    (A := Set.univ) (x := s) (z := z) (r := fun _ ↦ t) (t := t)
    MeasurableSet.univ hT hc hs_tendsto (Set.mem_univ z) tendsto_const_nhds f
  have hF_n : Tendsto (fun j ↦ (κ (n j) ^ ⌊t / h (n j)⌋₊).transitionOp f (y j)) atTop
      (𝓝 ((T t f).toOnePoint z)) := by
    have h := hseq.comp hn_atTop
    refine h.congr' (Eventually.of_forall fun j => ?_)
    simp only [Function.comp_apply]
    rw [hs_at]
  have hG_n : Tendsto (fun j ↦ T t f (y j)) atTop (𝓝 ((T t f).toOnePoint z)) := by
    have h := ((T t f).toOnePoint.continuous.tendsto z).comp hy_lim
    exact h
  have hdist : Tendsto (fun j ↦ dist (T t f (y j)) ((κ (n j) ^ ⌊t / h (n j)⌋₊).transitionOp f (y j)))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun j ↦ dist (T t f (y j)) ((κ (n j) ^ ⌊t / h (n j)⌋₊).transitionOp f (y j)))
        atTop (𝓝 (dist ((T t f).toOnePoint z) ((T t f).toOnePoint z))) :=
      (continuous_dist.tendsto _).comp (hG_n.prodMk_nhds hF_n)
    simpa only [dist_self] using hcomp
  obtain ⟨j, hj⟩ := (hdist.eventually (Iio_mem_nhds hε)).exists
  exact not_lt_of_ge (hbad j) hj

end ChainStarts

end Kallenberg.Internal.FunctionalConvergence
