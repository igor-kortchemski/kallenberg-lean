/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.PathLaws
-- `import all` for the private `hasTransitionKernels_timeChange`, `timeChange`
import all Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.Feller.Compactification
public import Kallenberg.Feller.Core
public import Kallenberg.Feller.Generator
public import Kallenberg.Internal.Feller.BoundedMeasurable
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.BoundedRateJumpProcesses
public import Kallenberg.FunctionalConvergence.PathSpaceChecks
public import Kallenberg.Internal.FunctionalConvergence.ChainModels
public import Kallenberg.Internal.FunctionalConvergence.CompactProducts
public import Kallenberg.Internal.FunctionalConvergence.MeshFlow
public import Kallenberg.Internal.FunctionalConvergence.StoppedDistances
public import Kallenberg.Internal.FunctionalConvergence.TransitionTests

/-! # Auxiliary results: Compactified floor chains under varying laws

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`.

Uniform convergence of the powers of the kernels at each fixed time is first made uniform for
bounded times. The conditional means of a continuous function of a later value of the chain are then
close to the extended semigroup, uniformly in the present state. This gives the convergence of the
finite-dimensional distributions and the condition of Aldous, whatever the initial laws are. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

namespace ChainPaths

section Estimates

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Convergence of the kernel powers at each positive time, uniformly on the state space, is also
uniform for bounded times. -/
private lemma eventually_abs_floor_sub_le [∀ n, IsMarkovKernel (κ n)] (hT : IsFellerSemigroup T) (hpos : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0))
    (hconv : ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop)
    (f : C₀(S, ℝ)) (r : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ≤ r, ∀ x, |(κ n ^ ⌊t / h n⌋₊).transitionOp f x - T t f x| ≤ ε := by
  obtain ⟨J, V, hJ, hV, hpow⟩ := TransitionTests.exists_boundedMeasurable_embedding_and_contraction κ
  have hcomplete : CompleteSpace (boundedMeasurable S) := Kallenberg.Internal.Feller.completeSpace_boundedMeasurable
  have hval : ∀ n k (g : C₀(S, ℝ)) t x, ((V n ^ k) (J g) - J (T t g)).1 x = (κ n ^ k).transitionOp g x - T t g x := by
    intro n k g t x
    have h1 : (fun y ↦ (J g).1 y) = g := funext (hJ g)
    have h2 := hpow n k (J g) x
    rw [h1] at h2
    rw [← h2, ← hJ (T t g) x]
    rfl
  have hcore : (semigroupGenerator T).HasCore (semigroupGenerator T).domain :=
    ((hasCore_tfae (isClosed_semigroupGenerator hT) le_rfl).out 1 3 rfl rfl).2 fun g ↦
      ⟨fun _ ↦ g, tendsto_const_nhds, tendsto_const_nhds⟩
  have hflow := ((MeshFlow.tfae_approximatedOn hT J hV hpos hh hcore).out 2 3 rfl rfl).1 (fun t ht g ↦ by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformly_iff.1 (hconv t ht g) (δ / 2) (by positivity)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : 0 ≤ δ / 2) fun x ↦ ?_) (half_lt_self hδ)
    have h1 := (hn x).le
    rw [dist_comm, Real.dist_eq, ← hval] at h1
    exact h1) f r
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hflow ε hε] with n hn t ht x
  have h1 := hn t ht
  rw [dist_comm, dist_eq_norm] at h1
  rw [← hval]
  exact (Kallenberg.Internal.Feller.abs_apply_le_norm _ x).trans h1.le

/-- The powers `κ n ^ k` are close to `T t`, uniformly on the state space, for `t` bounded and
`k * h n` close to `t`. -/
private lemma eventually_abs_pow_sub_le [∀ n, IsMarkovKernel (κ n)] (hT : IsFellerSemigroup T) (hpos : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0))
    (hconv : ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop)
    (f : C₀(S, ℝ)) (r : ℝ≥0) {δ : ℕ → ℝ≥0} (hδ : Tendsto δ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (k : ℕ) (t : ℝ≥0), t ≤ r → dist ((k : ℝ≥0) * h n) t ≤ δ n → ∀ x, |(κ n ^ k).transitionOp f x - T t f x| ≤ ε := by
  have hK : IsCompact (Set.Iic (r + 1)) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous ((continuous_and_sub_eq_integral hT).1 f).continuousOn
  obtain ⟨ρ, hρ, hball⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (half_pos hε)
  have hδ' : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := (NNReal.continuous_coe.tendsto 0).comp hδ
  filter_upwards [eventually_abs_floor_sub_le hT hpos hh hconv f (r + 1) (half_pos hε), hδ'.eventually_lt_const hρ,
    hδ'.eventually_lt_const one_pos] with n hn hnρ hn1 k t ht hkt x
  have hkr : (k : ℝ≥0) * h n ≤ r + 1 := by
    rw [NNReal.dist_eq] at hkt
    have h1 := (abs_le.1 hkt).2
    have h2 : (t : ℝ) ≤ r := ht
    rw [← NNReal.coe_le_coe]
    push_cast at h1 ⊢
    linarith
  have h1 := hn _ hkr x
  rw [mul_div_cancel_right₀ _ (hpos n).ne', Nat.floor_natCast] at h1
  have h2 := hball _ hkr t (ht.trans le_self_add) (hkt.trans_lt hnρ)
  rw [dist_eq_norm] at h2
  have h3 := (Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty (T (k * h n) f - T t f) x).trans h2.le
  rw [ZeroAtInftyContinuousMap.sub_apply, Real.norm_eq_abs] at h3
  linarith [abs_sub_le ((κ n ^ k).transitionOp f x) (T (k * h n) f x) (T t f x)]

end Estimates

/-- The number of steps of the mesh `h` between two times, multiplied by `h`, differs by at most `h`
from the elapsed time. -/
private lemma dist_floor_sub_le {h : ℝ≥0} (hpos : 0 < h) {s t : ℝ≥0} (hst : s ≤ t) :
    dist (((⌊t / h⌋₊ - ⌊s / h⌋₊ : ℕ) : ℝ≥0) * h) (t - s) ≤ h := by
  have key : ∀ r : ℝ≥0, (⌊r / h⌋₊ : ℝ) * h ≤ r ∧ (r : ℝ) < (⌊r / h⌋₊ : ℝ) * h + h := by
    intro r
    have h1 : (⌊r / h⌋₊ : ℝ≥0) * h ≤ r := (le_div_iff₀ hpos).1 (Nat.floor_le zero_le)
    have h2 : r < (⌊r / h⌋₊ + 1 : ℝ≥0) * h := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one _)
    rw [add_mul, one_mul] at h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hle : ⌊s / h⌋₊ ≤ ⌊t / h⌋₊ := Nat.floor_mono (by gcongr)
  rw [NNReal.dist_eq, NNReal.coe_sub hst, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_sub hle, sub_mul, abs_le]
  constructor <;> linarith [(key s).1, (key s).2, (key t).1, (key t).2]

/-- For a chain in `S`, the conditional mean of a continuous function `g` on `S ∪ {∞}` of a later
value is `g ∞` plus the kernel power applied to `g - g ∞`. -/
private lemma condExp_chain {S : Type u} [TopologicalSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℕ m} {Y : ℕ → Ω → S} {κ : Kernel S S}
    (hY : HasTransitionKernels Y F (fun i j ↦ κ ^ (j - i)) P) {i j : ℕ} (hij : i ≤ j) (g : C(OnePoint S, ℝ)) :
    P[fun w ↦ g (Y j w) | F i] =ᵐ[P] fun ω ↦ g OnePoint.infty + (κ ^ (j - i)).transitionOp g.toZeroAtInfty (Y i ω) := by
  have hbound : ∀ x : S, |g.toZeroAtInfty x| ≤ ‖g.toZeroAtInfty‖ := Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty _
  have hm : Measurable fun x : S ↦ g x := (g.continuous.comp OnePoint.continuous_coe).measurable
  have hg : ∀ x : S, g x = g OnePoint.infty + g.toZeroAtInfty x := fun x ↦ by simp
  have hstep := TransitionTests.condExp_comp_eq_transitionOp hY hij hm ⟨|g OnePoint.infty| + ‖g.toZeroAtInfty‖, fun x ↦ by
    rw [hg x]
    exact (abs_add_le _ _).trans (by gcongr; exact hbound x)⟩
  have hMarkov : IsMarkovKernel (κ ^ (j - i)) := hY.isMarkovKernel hij
  filter_upwards [hstep] with ω hω
  refine hω.trans ?_
  have hint : Integrable (fun y ↦ g.toZeroAtInfty y) ((κ ^ (j - i)) (Y i ω)) :=
    Integrable.of_bound g.toZeroAtInfty.continuous.measurable.aestronglyMeasurable _ (ae_of_all _ hbound)
  simp only [Kernel.transitionOp, hg]
  rw [integral_add (integrable_const _) hint]
  simp

end ChainPaths

/-- For the implication (ii) ⇒ (iv) in [kallenberg2021], Theorem 17.28, suppose `S` is locally
compact, `h n > 0`, and `h n → 0`. If `(κ n)^[t / h n] f → T t f` uniformly on `S` for every
`f ∈ C₀(S)` and `t > 0`, then `MarkovChainPathsTendstoFrom A κ h T` holds for every set `A` in
`S ∪ {∞}`. It is not needed that the transition operators preserve `C₀(S)`. The Feller semigroup
requirement on `T` and the probability kernel requirements on `κ n` come from the process
assumptions in the path convergence condition. -/
theorem markovChainPathsTendstoFrom_of_tendstoUniformly {S : Type u} [TopologicalSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {κ : ℕ → Kernel S S} {h : ℕ → ℝ≥0}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} [LocallyCompactSpace S] (hpos : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hconv : ∀ t, 0 < t → ∀ f : C₀(S, ℝ), TendstoUniformly (fun n ↦ (κ n ^ ⌊t / h n⌋₊).transitionOp f) (T t f) atTop) (A : Set (OnePoint S)) :
    MarkovChainPathsTendstoFrom.{u, v, w} A κ h T := by
  intro Ω m P Ω' m' P' hP hP' F G Y X Z hY hX hZ _ h0
  have hT := hZ.isFellerSemigroup
  obtain ⟨μ, hμ, hZk⟩ := hZ.exists_kernels
  have hκ : ∀ n, IsMarkovKernel (κ n) := fun n ↦ by
    simpa using (hY n).isMarkovKernel zero_le_one
  -- The exact floor paths.
  let W : ∀ n, Ω n → CadlagMap ℝ≥0 (OnePoint S) := fun n ω ↦
    ⟨fun t ↦ (Y n ⌊t / h n⌋₊ ω : OnePoint S), isCadlag_comp_floor_div (fun k ↦ (Y n k ω : OnePoint S)) (h n)⟩
  have hφ : ∀ n, Monotone fun t : ℝ≥0 ↦ ⌊t / h n⌋₊ := fun n s t hst ↦ Nat.floor_mono (by gcongr)
  let H : ∀ n, Filtration ℝ≥0 (m n) := fun n ↦ Kallenberg.Internal.Markov.timeChange (F n) (hφ n)
  have hWa : ∀ n, Adapted (H n) fun t ω ↦ W n ω t := fun n t ↦
    OnePoint.continuous_coe.measurable.comp ((Kallenberg.Internal.Markov.hasTransitionKernels_timeChange (hY n) (hφ n)).adapted t)
  have hWm : ∀ n, Measurable (W n) := fun n ↦
    Kallenberg.measurable_cadlagMap_iff.2 fun t ↦ (hWa n t).mono ((H n).le t) le_rfl
  have hZm : Measurable Z := Kallenberg.measurable_cadlagMap_iff.2 fun t ↦ hZk.adapted.measurable
  have hcond : ∀ n (s t : ℝ≥0), s ≤ t → ∀ g : C(OnePoint S, ℝ), ∀ᵐ ω ∂P n, ((P n)[fun w ↦ g (W n w t) | H n s]) ω =
      g OnePoint.infty + (κ n ^ (⌊t / h n⌋₊ - ⌊s / h n⌋₊)).transitionOp g.toZeroAtInfty (Y n ⌊s / h n⌋₊ ω) := fun n s t hst g ↦
    ChainPaths.condExp_chain (hY n) (hφ n hst) g
  let : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  have hfin : TendstoInFiniteDimDistribution (fun n t ω ↦ W n ω t) atTop (fun t ω ↦ Z ω t) Set.univ P P' := by
    refine CompactProducts.tendstoInFiniteDimDistribution_of_condExp hWa hZk.adapted ?_ fun s t hst g ε hε ↦ ?_
    · have hzero : ∀ n, (fun ω ↦ W n ω 0) = fun ω ↦ (Y n 0 ω : OnePoint S) := fun n ↦ by
        funext ω
        change ((Y n ⌊0 / h n⌋₊ ω : S) : OnePoint S) = _
        rw [zero_div, Nat.floor_zero]
      exact h0.congr (fun n ↦ ae_of_all _ fun ω ↦ (congrFun (hzero n) ω).symm) ae_eq_rfl
    · let b := compactifiedSemigroup T (t - s) (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g)
      refine ⟨b.toContinuousMap, ?_, ?_⟩
      · have hb : ∃ C, ∀ x, |g x| ≤ C := ⟨‖g‖, g.norm_coe_le_norm⟩
        filter_upwards [TransitionTests.condExp_comp_eq_transitionOp hZk hst g.continuous.measurable hb] with ω hω
        have h1 : b (Z ω s) = (μ (t - s)).transitionOp g (Z ω s) := compactifiedSemigroup_eq_transitionOp hμ (t - s) _ _
        have h2 : (P'[(g : OnePoint S → ℝ) ∘ (fun ω ↦ Z ω t) | G s]) ω - b (Z ω s) = 0 := by
          rw [h1, sub_eq_zero]
          exact hω
        change |(P'[(g : OnePoint S → ℝ) ∘ (fun ω ↦ Z ω t) | G s]) ω - b (Z ω s)| ≤ ε
        rw [h2, abs_zero]
        exact hε.le
      · filter_upwards [ChainPaths.eventually_abs_pow_sub_le hT hpos hh hconv g.toZeroAtInfty (t - s) hh hε] with n hn
        filter_upwards [hcond n s t hst g] with ω hω
        have h1 : b (W n ω s) = g OnePoint.infty + T (t - s) g.toZeroAtInfty (Y n ⌊s / h n⌋₊ ω) := rfl
        change |((P n)[fun w ↦ g (W n w t) | H n s]) ω - b (W n ω s)| ≤ ε
        rw [hω, h1, add_sub_add_left_eq_sub]
        exact hn _ _ le_rfl (ChainPaths.dist_floor_sub_le (hpos n) hst) _
  have hald := StoppedDistances.aldous hWm hWa fun g ε hε d hd ↦ by
    have hsum : Tendsto (fun n ↦ d n + h n) atTop (𝓝 0) := by simpa using hd.add hh
    filter_upwards [ChainPaths.eventually_abs_pow_sub_le hT hpos hh hconv g.toZeroAtInfty 0 hsum hε] with n hn s
    filter_upwards [hcond n s (s + d n) le_self_add g] with ω hω
    have h1 : g (W n ω s) = g OnePoint.infty + T 0 g.toZeroAtInfty (Y n ⌊s / h n⌋₊ ω) := by
      rw [hT.zero, ContinuousLinearMap.id_apply, ContinuousMap.toZeroAtInfty_apply, add_sub_cancel]
      rfl
    rw [hω, h1, add_sub_add_left_eq_sub]
    refine hn _ 0 le_rfl ?_ _
    have h2 := ChainPaths.dist_floor_sub_le (hpos n) (le_self_add : s ≤ s + d n)
    rw [add_tsub_cancel_left] at h2
    refine (dist_triangle _ (d n) _).trans ?_
    have h3 : dist (d n) 0 = d n := by simp [NNReal.dist_eq]
    rw [h3, NNReal.coe_add]
    linarith
  exact (StoppedDistances.tendstoInDistribution_of_aldousCondition hWm hZm hfin hald).congr
    (fun n ↦ by
      filter_upwards [hX n] with ω hω
      exact CadlagMap.ext fun t ↦ (hω t).symm)
    ae_eq_rfl

end Kallenberg.Internal.FunctionalConvergence
