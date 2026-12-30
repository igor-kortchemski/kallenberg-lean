/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.LifetimeLimit
public import Kallenberg.Internal.StochasticGeometry.PrefixChain
import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticGeometry.KilledTests
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-! # Auxiliary results: Continuous absorbed path from consistent prefixes

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: for
every initial point there is a law on the continuous paths in `S ∪ {∞}` that solves the martingale
problem for all times. The consistent stopped solutions of `PrefixChain.build` are patched before
the limit `z` of their times, and the path stays at `∞` from `z` on. Countably many test functions
separate the points of `S ∪ {∞}`. Each of them has a left limit at `z` along the path, by
`LifetimeLimit.limit`, so the path converges in the compact space `S ∪ {∞}`, and the limit can only
be `∞`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal Topology Manifold BoundedContinuousFunction

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace MaximalLaw

open SpliceMartingale StochasticEquations

/-! ### The patched path -/

section Paths

variable {Z : Type*} [TopologicalSpace Z] {e : Z} {y : ℕ → C(ℝ≥0, Z)} {r : ℕ → ℝ≥0}

open scoped Classical in
/-- The path that follows `y n` up to the time `r n`, for every `n`, and stays at `e` after all
these times. -/
private noncomputable def patch (e : Z) (y : ℕ → C(ℝ≥0, Z)) (r : ℕ → ℝ≥0) (s : ℝ≥0) : Z :=
  if h : ∃ n, s ≤ r n then y (Nat.find h) s else e

private lemma patch_eq (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i))) {n : ℕ} {s : ℝ≥0} (hs : s ≤ r n) : patch e y r s = y n s := by
  classical
  have h : ∃ n, s ≤ r n := ⟨n, hs⟩
  rw [patch, dite_eq_left_of_eq_true (eq_true h), hy _ n (Nat.find_min' h hs), min_eq_left (Nat.find_spec h)]

private lemma patch_of_lt {s : ℝ≥0} (hs : ∀ n, r n < s) : patch e y r s = e := by
  classical
  have h : ¬ ∃ n, s ≤ r n := fun ⟨n, hn⟩ ↦ (hs n).not_ge hn
  rw [patch, dite_eq_right_of_eq_false (eq_false h)]

/-- The patched path is a pointwise limit. -/
private lemma tendsto_patch (hr : Monotone r) (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i))) (s : ℝ≥0) :
    Tendsto (fun n ↦ if s ≤ r n then y n s else e) atTop (𝓝 (patch e y r s)) := by
  by_cases h : ∃ n, s ≤ r n
  · obtain ⟨n, hn⟩ := h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have h1 := hn.trans (hr hk)
    rw [ite_eq_left h1, patch_eq hy h1]
  · have h1 (n : ℕ) : r n < s := not_le.1 fun hn ↦ h ⟨n, hn⟩
    rw [patch_of_lt h1]
    exact tendsto_const_nhds.congr fun n ↦ (ite_eq_right (h1 n).not_ge).symm

private lemma integrableOn_patch (hr : Monotone r) (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i))) (g : Z →ᵇ ℝ) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ g (patch e y r s)) (Set.Ioc 0 t) lebesgueNNReal := by
  have hm : Measurable fun s ↦ g (patch e y r s) := by
    refine measurable_of_tendsto_metrizable (f := fun n s ↦ if s ≤ r n then g (y n s) else g e) (fun n ↦ ?_) (tendsto_pi_nhds.2 fun s ↦ ?_)
    · have h1 : Continuous fun s ↦ g (y n s) := by fun_prop
      exact Measurable.ite measurableSet_Iic h1.measurable measurable_const
    · refine ((g.continuous.tendsto _).comp (tendsto_patch (e := e) hr hy s)).congr fun n ↦ ?_
      exact apply_ite g _ _ _
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < ⊤ := by simp [Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact Measure.integrableOn_of_bounded (M := ‖g‖) hfin.ne hm.aestronglyMeasurable (.of_forall fun s ↦ g.norm_coe_le_norm _)

/-- The process `J` at `t` only depends on the path up to `t`. -/
private lemma J_congr_path (f g : Z →ᵇ ℝ) {t : ℝ≥0} {p q : C(ℝ≥0, Z)} (h : ∀ s ≤ t, p s = q s) : J f g t p = J f g t q := by
  rw [J, J, h t le_rfl, h 0 zero_le, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [h s hs.2]]

/-- If the process `J` along the paths `y n` is given by one continuous function, then `f` has a
left limit along the patched path. -/
private lemma exists_leftLimit (hr : Monotone r) (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i))) {f g : Z →ᵇ ℝ} {l : ℝ≥0 → ℝ}
    (hl : Continuous l) {z : ℝ≥0} (hz : Tendsto r atTop (𝓝 z)) (h : ∀ n, ∀ t ≤ r n, t ≤ z → J f g t (y n) = l t) :
    ∃ b, Tendsto (fun t ↦ f (patch e y r t)) (𝓝[<] z) (𝓝 b) := by
  have h1 := continuous_integral_Ioc (integrableOn_patch (e := e) hr hy g)
  refine ⟨_, ((((hl.add continuous_const).add h1).tendsto z).mono_left nhdsWithin_le_nhds).congr' (f₁ := fun t ↦ l t + f (y 0 0) + _) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t < z := ht
  obtain ⟨n, hn⟩ := (hz.eventually (Ioi_mem_nhds ht')).exists
  have hn' : t ≤ r n := le_of_lt hn
  have h2 : y 0 0 = y n 0 := by rw [hy 0 n (Nat.zero_le n), min_eq_left zero_le]
  have h3 : ∫ s in Set.Ioc 0 t, g (patch e y r s) ∂lebesgueNNReal = ∫ s in Set.Ioc 0 t, g (y n s) ∂lebesgueNNReal :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [patch_eq hy (hs.2.trans hn')]
  rw [patch_eq hy hn', ← h n t hn' ht'.le, J, h2, h3]
  ring

/-- In a compact space, a function converges if its images by a family of continuous functions that
separates the points converge. -/
private lemma exists_tendsto [CompactSpace Z] {α ι : Type*} {F : Filter α} [NeBot F] {x : α → Z} {φ : ι → Z →ᵇ ℝ}
    (hφ : ∀ a b, a ≠ b → ∃ i, φ i a ≠ φ i b) (h : ∀ i, ∃ b, Tendsto (fun t ↦ φ i (x t)) F (𝓝 b)) : ∃ a, Tendsto x F (𝓝 a) := by
  choose b hb using h
  have h1 (a : Z) (ha : ClusterPt a (map x F)) (i : ι) : φ i a = b i := by
    have h2 : ClusterPt (φ i a) (𝓝 (b i)) := (ha.map (φ i).continuous.continuousAt tendsto_map).mono (hb i)
    have h3 : NeBot (𝓝 (φ i a) ⊓ 𝓝 (b i)) := h2
    exact eq_of_nhds_neBot h3
  obtain ⟨a, ha⟩ := exists_clusterPt_of_compactSpace (map x F)
  refine ⟨a, le_nhds_of_unique_clusterPt fun a' ha' ↦ ?_⟩
  by_contra hne
  obtain ⟨i, hi⟩ := hφ a' a hne
  exact hi ((h1 a' ha' i).trans (h1 a ha i).symm)

/-- If a time is after all times `r n`, these times converge to a smaller time. -/
private lemma exists_limit (hr : StrictMono r) {t : ℝ≥0} (ht : ∀ n, r n < t) : ∃ z ≤ t, Tendsto r atTop (𝓝 z) ∧ ∀ n, r n < z := by
  have hb : BddAbove (Set.range r) := ⟨t, by rintro _ ⟨n, rfl⟩; exact (ht n).le⟩
  exact ⟨⨆ n, r n, ciSup_le fun n ↦ (ht n).le, tendsto_atTop_ciSup hr.monotone hb, fun n ↦ (hr n.lt_succ_self).trans_le (le_ciSup hb (n + 1))⟩

private lemma patch_of_ge {z : ℝ≥0} (hz : ∀ n, r n < z) {s : ℝ≥0} (hs : z ≤ s) : patch e y r s = e := patch_of_lt fun n ↦ (hz n).trans_le hs

/-- The patched path is continuous if it tends to `e` at a finite limit of the times. -/
private lemma continuous_patch (hr : StrictMono r) (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i)))
    (h : ∀ z, Tendsto r atTop (𝓝 z) → Tendsto (patch e y r) (𝓝[<] z) (𝓝 e)) : Continuous (patch e y r) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : ∃ n, t ≤ r n
  · obtain ⟨n, hn⟩ := ht
    refine (y (n + 1)).continuous.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (hn.trans_lt (hr n.lt_succ_self))] with s hs
    exact (patch_eq hy (le_of_lt hs)).symm
  · obtain ⟨z, hzt, hz, hrz⟩ := exists_limit hr fun n ↦ not_le.1 fun hn ↦ ht ⟨n, hn⟩
    rcases hzt.eq_or_lt with rfl | hlt
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, patch_of_ge hrz le_rfl]
        exact h z hz
      · exact continuousWithinAt_const.congr (fun s hs ↦ patch_of_ge hrz (le_of_lt hs)) (patch_of_ge hrz le_rfl)
    · refine (continuousAt_const (y := e)).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with s hs
      exact (patch_of_ge hrz (le_of_lt hs)).symm

/-- The process `J` along a path that agrees with the patched path is a limit. -/
private lemma tendsto_J (hr : StrictMono r) (hy : ∀ i j, i ≤ j → ∀ t, y i t = y j (min t (r i))) (f : Z →ᵇ ℝ) {g : Z →ᵇ ℝ} (hg : g e = 0)
    {p : C(ℝ≥0, Z)} (hp : ∀ t, p t = patch e y r t) (t : ℝ≥0) : Tendsto (fun n ↦ J f g (min t (r n)) (y n)) atTop (𝓝 (J f g t p)) := by
  have h1 (n : ℕ) : J f g (min t (r n)) p = J f g (min t (r n)) (y n) :=
    J_congr_path f g fun s hs ↦ by rw [hp, patch_eq hy (hs.trans (min_le_right _ _))]
  simp only [← h1]
  by_cases ht : ∃ n, t ≤ r n
  · obtain ⟨n, hn⟩ := ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    rw [min_eq_left (hn.trans (hr.monotone hk))]
  · have ht' (n : ℕ) : r n < t := not_le.1 fun hn ↦ ht ⟨n, hn⟩
    obtain ⟨z, hzt, hz, hrz⟩ := exists_limit hr ht'
    have h2 (s : ℝ≥0) (hs : z ≤ s) : p s = e := (hp s).trans (patch_of_ge hrz hs)
    have h3 : J f g z p = J f g t p := by
      rw [J, J, h2 z le_rfl, h2 t hzt]
      congr 1
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Set.Ioc_subset_Ioc_right hzt) fun s hs ↦ ?_).symm
      have h4 : z ≤ s := by
        by_contra h5
        exact hs.2 ⟨hs.1.1, (not_le.1 h5).le⟩
      rw [h2 s h4, hg]
    rw [← h3]
    refine (((continuous_J f g p).tendsto z).comp hz).congr fun n ↦ ?_
    rw [min_eq_right (ht' n).le]
    rfl

end Paths

/-! ### Martingales -/

section Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- For a complete filtration, an almost sure limit of `𝓕 t`-measurable functions is
`𝓕 t`-measurable. -/
private lemma measurable_of_tendsto_ae (h𝓕 : 𝓕.IsCompleteFor P) (t : ℝ≥0) {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] {F : ℕ → Ω → β} {G : Ω → β}
    (hF : ∀ n, Measurable[𝓕 t] (F n)) (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω))) : Measurable[𝓕 t] G := by
  have h1 : (P.trim (𝓕.le t)).IsComplete := ⟨fun A hA ↦ h𝓕.measurableSet_of_null t A (measure_eq_zero_of_trim_eq_zero _ hA)⟩
  have h2 : ∀ᵐ ω ∂P.trim (𝓕.le t), Tendsto (fun n ↦ F n ω) atTop (𝓝 (G ω)) := by
    rw [ae_iff] at h ⊢
    rwa [trim_measurableSet_eq _ (h𝓕.measurableSet_of_null t _ h)]
  exact @measurable_of_tendsto_metrizable_ae _ _ (𝓕 t) _ _ _ _ (P.trim (𝓕.le t)) h1 _ _ hF h2

variable [IsProbabilityMeasure P]

/-- A martingale stopped at a fixed time is a martingale. -/
private lemma martingale_min {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M 𝓕 P) (T : ℝ≥0) : Martingale (fun t ↦ M (min t T)) 𝓕 P := by
  refine ⟨fun t ↦ (hM.stronglyMeasurable _).mono (𝓕.mono (min_le_left _ _)), fun s t hst ↦ ?_⟩
  change P[M (min t T) | 𝓕 s] =ᵐ[P] M (min s T)
  rcases le_total s T with h | h
  · rw [min_eq_left h]
    exact hM.condExp_ae_eq (le_min hst h)
  · rw [min_eq_right h, min_eq_right (h.trans hst),
      condExp_of_stronglyMeasurable (𝓕.le s) ((hM.stronglyMeasurable T).mono (𝓕.mono h)) (hM.integrable T)]

/-- An almost sure limit of martingales that are uniformly bounded at every time is a martingale. -/
private lemma martingale_of_tendsto {N : ℕ → ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → ℝ} (hN : ∀ n, Martingale (N n) 𝓕 P) {C : ℝ≥0 → ℝ}
    (hC : ∀ n t ω, ‖N n t ω‖ ≤ C t) (hM : StronglyAdapted 𝓕 M) (h : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ N n t ω) atTop (𝓝 (M t ω))) :
    Martingale M 𝓕 P := by
  have hint (t : ℝ≥0) : Integrable (M t) P := by
    refine .of_bound ((hM t).mono (𝓕.le t)).aestronglyMeasurable (C t) ?_
    filter_upwards [h] with ω hω using le_of_tendsto' (hω t).norm fun n ↦ hC n t ω
  refine ⟨hM, fun s t hst ↦ ?_⟩
  have hfg (n : ℕ) : P[N n t | 𝓕 s] =ᵐ[P] P[N n s | 𝓕 s] := by
    rw [condExp_of_stronglyMeasurable (𝓕.le s) ((hN n).stronglyMeasurable s) ((hN n).integrable s)]
    exact (hN n).condExp_ae_eq hst
  have h1 := tendsto_condExp_unique (m := 𝓕 s) (μ := P) (fun n ↦ N n t) (fun n ↦ N n s) _ _ (fun n ↦ (hN n).integrable t)
    (fun n ↦ (hN n).integrable s) (h.mono fun ω hω ↦ hω t) (h.mono fun ω hω ↦ hω s) (fun _ ↦ C t) (integrable_const _) (fun _ ↦ C s)
    (integrable_const _) (fun n ↦ .of_forall (hC n t)) (fun n ↦ .of_forall (hC n s)) hfg
  rwa [condExp_of_stronglyMeasurable (𝓕.le s) (hM s) (hint s)] at h1

variable [𝓕.IsRightContinuous] {Z : Type*} [TopologicalSpace Z]

/-- A test function along the patched path has almost surely a left limit at a finite limit of the
times. -/
private lemma ae_exists_leftLimit (h𝓕 : 𝓕.IsCompleteFor P) (e : Z) {Y : ℕ → Ω → C(ℝ≥0, Z)} {r : ℕ → Ω → ℝ≥0}
    (hr : ∀ n, IsStoppingTime 𝓕 fun ω ↦ (r n ω : WithTop ℝ≥0))
    (hY : ∀ᵐ ω ∂P, StrictMono (fun n ↦ r n ω) ∧ ∀ i j, i ≤ j → ∀ t, Y i ω t = Y j ω (min t (r i ω))) (f g : Z →ᵇ ℝ)
    (hM : ∀ n, Martingale (fun t ω ↦ J f g (min t (r n ω)) (Y n ω)) 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ z, Tendsto (fun n ↦ r n ω) atTop (𝓝 z) →
      ∃ b, Tendsto (fun t ↦ f (patch e (fun n ↦ Y n ω) (fun n ↦ r n ω) t)) (𝓝[<] z) (𝓝 b) := by
  have key (T : ℕ) : ∃ L, Martingale L 𝓕 P ∧
      (∀ n, Indistinguishable P (fun t ω ↦ J f g (min (min t (T : ℝ≥0)) (r n ω)) (Y n ω)) (stoppedProcess L fun ω ↦ (r n ω : WithTop ℝ≥0))) ∧
        ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω := by
    refine LifetimeLimit.limit h𝓕 (fun n ω ↦ (r n ω : WithTop ℝ≥0)) hr ?_ _ (fun n ↦ martingale_min (hM n) T) (fun n ↦ .of_forall fun ω ↦ ?_)
      ⟨2 * ‖f‖ + ‖g‖ * (T : ℝ≥0), .of_forall fun ω n t ↦ ?_⟩ fun i j hij ↦ ?_
    · filter_upwards [hY] with ω hω i j hij using WithTop.coe_le_coe.2 (hω.1.monotone hij)
    · exact (continuous_J f g (Y n ω)).comp (by fun_prop)
    · refine (norm_J_le f g _ _).trans ?_
      gcongr
      exact (min_le_left _ _).trans (min_le_right _ _)
    · filter_upwards [hY] with ω hω t
      have h1 : r i ω ≤ r j ω := hω.1.monotone hij
      have h2 : min (min (min t (r i ω)) (T : ℝ≥0)) (r j ω) = min (min t (T : ℝ≥0)) (r i ω) := by
        rw [min_right_comm t (r i ω), min_assoc, min_eq_left h1]
      simp only [stoppedProcess, Internal.StochasticCalculus.untopA_min_coe, h2]
      exact J_congr_path f g fun s hs ↦ by rw [hω.2 i j hij s, min_eq_left (hs.trans (min_le_right _ _))]
  choose L _ hL2 hL3 using key
  filter_upwards [hY, ae_all_iff.2 fun T ↦ ae_all_iff.2 (hL2 T), ae_all_iff.2 hL3] with ω hω h1 h2 z hz
  obtain ⟨T, hT⟩ := exists_nat_ge z
  refine exists_leftLimit (g := g) hω.1.monotone hω.2 (h2 T) hz fun n t htn htz ↦ ?_
  have h3 := h1 T n t
  simp only [stoppedProcess, Internal.StochasticCalculus.untopA_min_coe] at h3
  rwa [min_eq_left (htz.trans hT), min_eq_left htn] at h3

end Martingales

/-! ### The law of the solution -/

open CompactOperator DenseJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [BoundarylessManifold I S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
variable (I S) in
/-- Countably many smooth functions with compact support, extended by `0` at `∞`, separate the
points of `S ∪ {∞}`. -/
private lemma exists_countable_tests : ∃ T : Set {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}, T.Countable ∧
    ∀ a b : OnePoint S, a ≠ b → ∃ f ∈ T, a.elim 0 f.1 ≠ b.elim 0 f.1 := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let O : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f} → Set (OnePoint S × OnePoint S) := fun f ↦ {p | p.1.elim 0 f.1 ≠ p.2.elim 0 f.1}
  have hO (f) : IsOpen (O f) := by
    have h1 := continuous_elim f.1.contMDiff.continuous f.2
    exact isOpen_ne_fun (h1.comp continuous_fst) (h1.comp continuous_snd)
  obtain ⟨T, hT, hTO⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  -- a point of `S` is separated from every other point
  have key (x : S) (b : OnePoint S) (hb : (x : OnePoint S) ≠ b) : ∃ f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}, f.1 x ≠ b.elim 0 f.1 := by
    have h1 : IsOpen (((↑) : S → OnePoint S) ⁻¹' {b}ᶜ) := isOpen_compl_singleton.preimage OnePoint.continuous_coe
    obtain ⟨q, hq1, hq2, -, hq4⟩ := SmoothCutoff.cutoff I (isCompact_singleton (x := x)) h1 (Set.singleton_subset_iff.2 hb)
    refine ⟨⟨q, hq1⟩, ?_⟩
    have h2 : q x = 1 := hq4.self_of_nhdsSet x rfl
    have h3 : b.elim 0 q = 0 := by
      induction b using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change q z = 0
        exact image_eq_zero_of_notMem_tsupport fun hz ↦ hq2 hz rfl
    change q x ≠ b.elim 0 q
    rw [h2, h3]
    exact one_ne_zero
  refine ⟨T, hT, fun a b hab ↦ ?_⟩
  have h1 : (a, b) ∈ ⋃ f, O f := by
    rw [Set.mem_iUnion]
    induction a using OnePoint.rec with
    | coe x => exact key x b hab
    | infty =>
      induction b using OnePoint.rec with
      | infty => exact absurd rfl hab
      | coe z =>
        obtain ⟨f, hf⟩ := key z OnePoint.infty hab.symm
        exact ⟨f, hf.symm⟩
  rw [← hTO] at h1
  obtain ⟨f, hf, h2⟩ := Set.mem_iUnion₂.1 h1
  exact ⟨f, hf, h2⟩

omit [MeasurableSpace S] [BorelSpace S] in
/-- For every point `x` of `S` there is a probability law on the continuous paths in `S ∪ {∞}`,
started from `x`, that solves the martingale problem of the operator `f ↦ ½ c(∇f) + df(a)` for all
times, for the raw filtration of the evaluations. -/
theorem existsLaw (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (x : S) :
    ∃ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P ∧ Full D a c (evalFiltration (OnePoint S)) P id ∧ ∀ᵐ p ∂P, p 0 = ↑x := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨Ω, m, P, 𝓕, Y, r, hP, hrc, h𝓕, hY, hae⟩ := PrefixChain.build D a c hc hn x
  let F (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}) : OnePoint S →ᵇ ℝ :=
    .mkOfCompact ⟨_, continuous_elim f.1.contMDiff.continuous f.2⟩
  let G (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport f}) : OnePoint S →ᵇ ℝ := .mkOfCompact ⟨_, continuous_elim_op D a c hc f.1 f.2⟩
  have hM (f) (n : ℕ) : Martingale (fun t ω ↦ J (F f) (G f) (min t (r n ω)) (Y n ω)) 𝓕 P := (hY n).2.2 f.1 f.2
  obtain ⟨T, hT, hTs⟩ := exists_countable_tests I S
  have hTc : Countable T := hT.to_subtype
  have hlim : ∀ᵐ ω ∂P, ∀ f : T, ∀ z, Tendsto (fun n ↦ r n ω) atTop (𝓝 z) →
      ∃ b, Tendsto (fun t ↦ F f (patch OnePoint.infty (fun n ↦ Y n ω) (fun n ↦ r n ω) t)) (𝓝[<] z) (𝓝 b) :=
    ae_all_iff.2 fun f ↦ ae_exists_leftLimit h𝓕 _ (fun n ↦ (hY n).2.1) (hae.mono fun ω hω ↦ ⟨hω.1, hω.2.2.1⟩) _ _ (hM f)
  -- the patched path is continuous
  have hcont : ∀ᵐ ω ∂P, Continuous (patch OnePoint.infty (fun n ↦ Y n ω) fun n ↦ r n ω) := by
    filter_upwards [hae, hlim] with ω ⟨h1, _, h3, h4⟩ h5
    refine continuous_patch h1 h3 fun z hz ↦ ?_
    have hrz (n : ℕ) : r n ω < z := (h1 n.lt_succ_self).trans_le (h1.monotone.ge_of_tendsto hz (n + 1))
    have hzne : NeBot (𝓝[<] z) := nhdsLT_neBot_of_exists_lt ⟨_, hrz 0⟩
    obtain ⟨b, hb⟩ := exists_tendsto (φ := fun f : T ↦ F f) (fun a b hab ↦ by
      obtain ⟨f, hf, h6⟩ := hTs a b hab
      exact ⟨⟨f, hf⟩, h6⟩) fun f ↦ h5 f z hz
    have h6 : Tendsto (fun n ↦ Y n ω (r n ω)) atTop (𝓝 b) :=
      (hb.comp (tendsto_nhdsWithin_iff.2 ⟨hz, .of_forall hrz⟩)).congr fun n ↦ patch_eq h3 le_rfl
    induction b using OnePoint.rec with
    | infty => exact hb
    | coe b => exact absurd h6 (h4 z hz b)
  let W : Ω → C(ℝ≥0, OnePoint S) := fun ω ↦
    if h : Continuous (patch OnePoint.infty (fun n ↦ Y n ω) fun n ↦ r n ω) then ⟨_, h⟩ else ContinuousMap.const _ ↑x
  have hW : ∀ᵐ ω ∂P, ∀ t, W ω t = patch OnePoint.infty (fun n ↦ Y n ω) (fun n ↦ r n ω) t := by
    filter_upwards [hcont] with ω hω t
    simp only [W, dite_eq_left_of_eq_true (eq_true hω)]
    rfl
  have hWa : Adapted 𝓕 fun t ω ↦ W ω t := by
    intro t
    refine measurable_of_tendsto_ae h𝓕 t (F := fun n ω ↦ if t ≤ r n ω then Y n ω t else OnePoint.infty) (fun n ↦ ?_) ?_
    · have h1 : MeasurableSet[𝓕 t] {ω | t ≤ r n ω} := by
        have h2 := ((hY n).2.1.measurableSet_lt t).compl
        have h3 : {ω | t ≤ r n ω} = {ω | (r n ω : WithTop ℝ≥0) < t}ᶜ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, WithTop.coe_lt_coe, not_lt]
        rwa [h3]
      have h4 : Measurable[𝓕 t] fun ω ↦ Y n ω t := (hY n).1 t
      exact Measurable.ite h1 h4 measurable_const
    · filter_upwards [hae, hW] with ω h1 h2
      rw [h2 t]
      exact tendsto_patch h1.1.monotone h1.2.2.1 t
  have hWm : Measurable W := measurable_iff_eval.2 fun t ↦ (hWa t).mono (𝓕.le t) le_rfl
  have hWt (t : ℝ≥0) : Measurable[𝓕 t, evalFiltration (OnePoint S) t] W := measurable_iff_comap_le.2 (comap_evalFiltration_le hWa t)
  refine ⟨P.map W, (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance, ⟨fun t ↦ ?_, ?_, fun f hf ↦ ?_⟩, ?_⟩
  · exact measurable_iff_comap_le.2 (comap_eval_le t)
  · refine (ae_map_iff hWm.aemeasurable (KilledTests.measurableSet_isFellerPath I)).2 ?_
    filter_upwards [hae, hW] with ω h1 h2
    have h3 : ∀ t, W ω t = OnePoint.infty → ∀ u, t ≤ u → W ω u = OnePoint.infty := by
      intro t ht u hu
      have h4 (n : ℕ) : r n ω < t := by
        by_contra h5
        rw [h2, patch_eq h1.2.2.1 (not_lt.1 h5)] at ht
        exact (h1.2.1 n).2 t ht
      rw [h2]
      exact patch_of_ge h4 hu
    refine ⟨(W ω).continuous.isCadlag, fun t ht ↦ h3 t ?_⟩
    rwa [((W ω).continuous.continuousWithinAt (s := Set.Iic t)).leftLim_eq, or_self] at ht
  · refine martingale_map hWm hWt (N := J (F ⟨f, hf⟩) (G ⟨f, hf⟩)) (stronglyAdapted_J _ _) ?_
    refine martingale_of_tendsto (hM ⟨f, hf⟩) (C := fun t ↦ 2 * ‖F ⟨f, hf⟩‖ + ‖G ⟨f, hf⟩‖ * t) (fun n t ω ↦ ?_)
      (fun t ↦ (stronglyAdapted_J _ _ t).comp_measurable (hWt t)) ?_
    · refine (norm_J_le _ _ _ _).trans ?_
      gcongr
      exact min_le_left _ _
    · filter_upwards [hae, hW] with ω h1 h2 t
      exact tendsto_J h1.1 h1.2.2.1 _ rfl h2 t
  · refine (ae_map_iff hWm.aemeasurable (measurable_eval 0 (measurableSet_singleton _))).2 ?_
    filter_upwards [hae, hW] with ω h1 h2
    rw [h2, patch_eq h1.2.2.1 (n := 0) zero_le]
    exact (h1.2.1 0).1

end MaximalLaw

end Kallenberg.Internal.StochasticGeometry
