/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
-- opened for the private lemma `pathIntegral_congr_on_Icc`
import all Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
-- opened for the private lemma `locallyBoundedVariationOn_sum`
import all Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.PositiveMatrix
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! # Auxiliary results: Simultaneous linear and positive versions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`.

The covariation process of all smooth bilinear forms together is computed path by path, from one
countable atlas with a partition of unity and one matrix of scalar covariations for each chart. On a
time interval `[0, t]` the path meets finitely many functions of the partition, so that the series
is a finite sum there. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### The series along one path -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ}

/-- The coefficient `p r b(∂_i, ∂_j)` of the form `p r b` in the coordinates `z r`. -/
private noncomputable def PathwiseBracket.coeff (p : ℕ → C^∞⟮I, S; ℝ⟯) (z : ℕ → LocalCoordinates I S n) (b : SmoothBilinearForm I S) (r : ℕ)
    (i j : Fin n) (x : S) : ℝ :=
  p r x * b x ((z r).coordVector i x) ((z r).coordVector j x)

/-- The sum of the first `M` terms of the series that defines `b[X]` along the path `x`. The path
`c r i j` stands for the covariation of the coordinates `i` and `j` of the chart `r`. -/
private noncomputable def PathwiseBracket.prefixSum (p : ℕ → C^∞⟮I, S; ℝ⟯) (z : ℕ → LocalCoordinates I S n) (c : ℕ → Fin n → Fin n → ℝ≥0 → ℝ)
    (x : ℝ≥0 → S) (M : ℕ) (b : SmoothBilinearForm I S) (t : ℝ≥0) : ℝ :=
  ∑ r ∈ Finset.range M, ∑ i, ∑ j, pathIntegral (fun s ↦ PathwiseBracket.coeff p z b r i j (x s)) (c r i j) t

/-- All partial sums of length at least `M` of the functions `p r` are `1` along the path `x` on
`[0, t]`. -/
private def PathwiseBracket.IsPlateau (p : ℕ → C^∞⟮I, S; ℝ⟯) (x : ℝ≥0 → S) (t : ℝ≥0) (M : ℕ) : Prop :=
  ∀ m ≥ M, ∀ s ≤ t, ∑ r ∈ Finset.range m, p r (x s) = 1

open Classical in
/-- The value at `t` of the series that defines `b[X]` along the path `x`, computed with a prefix
that is long enough on `[0, t]`. -/
private noncomputable def PathwiseBracket.series (p : ℕ → C^∞⟮I, S; ℝ⟯) (z : ℕ → LocalCoordinates I S n) (c : ℕ → Fin n → Fin n → ℝ≥0 → ℝ)
    (x : ℝ≥0 → S) (b : SmoothBilinearForm I S) (t : ℝ≥0) : ℝ :=
  if h : ∃ M, PathwiseBracket.IsPlateau p x t M then PathwiseBracket.prefixSum p z c x h.choose b t else 0

/-- The properties of a path `x` and of the covariation paths `c` that are used for all forms
together. They do not depend on a form. -/
private structure PathwiseBracket.IsGood (c : ℕ → Fin n → Fin n → ℝ≥0 → ℝ) (x : ℝ≥0 → S) : Prop where
  continuous_path : Continuous x
  continuous : ∀ r i j, Continuous (c r i j)
  locallyBoundedVariationOn : ∀ r i j, LocallyBoundedVariationOn (c r i j) Set.univ
  monotone : ∀ (r : ℕ) (a : Fin n → Fin n → ℝ≥0 → ℝ), (∀ i j, Continuous (a i j)) →
    (∀ t (v : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, a i j t * (v i * v j)) → Monotone fun t ↦ ∑ i, ∑ j, pathIntegral (a i j) (c r i j) t

variable {p : ℕ → C^∞⟮I, S; ℝ⟯} {z : ℕ → LocalCoordinates I S n} {c : ℕ → Fin n → Fin n → ℝ≥0 → ℝ} {x : ℝ≥0 → S}

private lemma PathwiseBracket.continuous_coeff (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (b : SmoothBilinearForm I S) (r : ℕ) (i j : Fin n) :
    Continuous (PathwiseBracket.coeff p z b r i j) :=
  (AtlasSeries.weight (z r).toOpenPartialHomeomorph.open_source (hp r) (FrameComponents.two_component (z r) b i j)).continuous

private lemma PathwiseBracket.integrableOn (y : ℝ≥0 → ℝ) {v : ℝ≥0 → ℝ} (hv : Continuous v) (t : ℝ≥0) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure y) := by
  have := isLocallyFiniteMeasure_pathVariationMeasure y
  exact hv.integrableOn_Ioc

private lemma PathwiseBracket.prefixSum_add (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x) (M : ℕ)
    (b b' : SmoothBilinearForm I S) (t : ℝ≥0) :
    PathwiseBracket.prefixSum p z c x M (b + b') t = PathwiseBracket.prefixSum p z c x M b t + PathwiseBracket.prefixSum p z c x M b' t := by
  simp only [PathwiseBracket.prefixSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine Eq.trans ?_ (pathIntegral_add (hx.locallyBoundedVariationOn r i j) (hx.continuous r i j).isRightContinuous
    (PathwiseBracket.integrableOn _ ((PathwiseBracket.continuous_coeff hp b r i j).comp hx.continuous_path) t)
    (PathwiseBracket.integrableOn _ ((PathwiseBracket.continuous_coeff hp b' r i j).comp hx.continuous_path) t))
  exact pathIntegral_congr _ fun s _ _ ↦ mul_add _ _ _

private lemma PathwiseBracket.prefixSum_smul (M : ℕ) (k : ℝ) (b : SmoothBilinearForm I S) (t : ℝ≥0) :
    PathwiseBracket.prefixSum p z c x M (k • b) t = k * PathwiseBracket.prefixSum p z c x M b t := by
  simp only [PathwiseBracket.prefixSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pathIntegral_const_mul]
  exact pathIntegral_congr _ fun s _ _ ↦ mul_left_comm _ _ _

/-- The prefix as one sum over the triples `(r, i, j)`. -/
private lemma PathwiseBracket.prefixSum_eq_sum (M : ℕ) (b : SmoothBilinearForm I S) (t : ℝ≥0) :
    PathwiseBracket.prefixSum p z c x M b t =
      ∑ q : Fin M × Fin n × Fin n, pathIntegral (fun s ↦ PathwiseBracket.coeff p z b q.1 q.2.1 q.2.2 (x s)) (c q.1 q.2.1 q.2.2) t := by
  simp only [PathwiseBracket.prefixSum, Finset.sum_range, Fintype.sum_prod_type]

/-- A longer prefix has the same value, since the additional functions of the partition vanish along
the path. -/
private lemma PathwiseBracket.prefixSum_eq_of_le {T : ℝ≥0} {M m : ℕ} (hM : PathwiseBracket.IsPlateau p x T M) (hm : M ≤ m)
    (b : SmoothBilinearForm I S) {t : ℝ≥0} (ht : t ≤ T) :
    PathwiseBracket.prefixSum p z c x m b t = PathwiseBracket.prefixSum p z c x M b t := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h0 : ∀ s ≤ T, p m (x s) = 0 := fun s hs ↦ by
      have h1 := hM (m + 1) (hm.trans (Nat.le_succ m)) s hs
      rw [Finset.sum_range_succ, hM m hm s hs] at h1
      linarith
    rw [← ih, PathwiseBracket.prefixSum, Finset.sum_range_succ]
    refine add_eq_left.2 (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [pathIntegral_congr (w := fun _ ↦ (0 : ℝ) * 0) _ fun s _ hs ↦ ?_, pathIntegral_const_mul, zero_mul]
    rw [PathwiseBracket.coeff, h0 s (hs.trans ht), zero_mul, zero_mul]

/-- On `[0, T]` the series is given by any prefix that is long enough there. -/
private lemma PathwiseBracket.series_eq {T : ℝ≥0} {M : ℕ} (hM : PathwiseBracket.IsPlateau p x T M) (b : SmoothBilinearForm I S)
    {t : ℝ≥0} (ht : t ≤ T) : PathwiseBracket.series p z c x b t = PathwiseBracket.prefixSum p z c x M b t := by
  have hMt : PathwiseBracket.IsPlateau p x t M := fun m hm s hs ↦ hM m hm s (hs.trans ht)
  have h : ∃ M, PathwiseBracket.IsPlateau p x t M := ⟨M, hMt⟩
  rw [PathwiseBracket.series, dite_eq_left h, ← PathwiseBracket.prefixSum_eq_of_le h.choose_spec (le_max_left _ M) b le_rfl,
    PathwiseBracket.prefixSum_eq_of_le hMt (le_max_right _ M) b le_rfl]

private lemma PathwiseBracket.continuous_prefixSum (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x) (M : ℕ)
    (b : SmoothBilinearForm I S) : Continuous (PathwiseBracket.prefixSum p z c x M b) := by
  refine continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_pathIntegral (hx.locallyBoundedVariationOn r i j) (hx.continuous r i j)
    (PathwiseBracket.integrableOn _ ((PathwiseBracket.continuous_coeff hp b r i j).comp hx.continuous_path))

private lemma PathwiseBracket.locallyBoundedVariationOn_prefixSum (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x)
    (M : ℕ) (b : SmoothBilinearForm I S) : LocallyBoundedVariationOn (PathwiseBracket.prefixSum p z c x M b) Set.univ := by
  refine locallyBoundedVariationOn_sum _ fun r ↦ locallyBoundedVariationOn_sum _ fun i ↦
    locallyBoundedVariationOn_sum _ fun j ↦ ?_
  exact locallyBoundedVariationOn_pathIntegral (hx.locallyBoundedVariationOn r i j) (hx.continuous r i j).isRightContinuous
    (PathwiseBracket.integrableOn _ ((PathwiseBracket.continuous_coeff hp b r i j).comp hx.continuous_path))

/-- A prefix is nondecreasing if the form is non-negative definite. -/
private lemma PathwiseBracket.monotone_prefixSum (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hp0 : ∀ r y, 0 ≤ p r y)
    (hx : PathwiseBracket.IsGood c x) (M : ℕ) {b : SmoothBilinearForm I S} (hb : ∀ (y : S) (u : TangentSpace I y), 0 ≤ b y u u) :
    Monotone (PathwiseBracket.prefixSum p z c x M b) := by
  refine Monotone.finsetSum fun r _ ↦ ?_
  refine hx.monotone r (fun i j s ↦ PathwiseBracket.coeff p z b r i j (x s))
    (fun i j ↦ (PathwiseBracket.continuous_coeff hp b r i j).comp hx.continuous_path) fun t v ↦ ?_
  have h := mul_nonneg (hp0 r (x t)) (hb (x t) (∑ i, v i • (z r).coordVector i (x t)))
  refine h.trans_eq ?_
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
    PathwiseBracket.coeff]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma PathwiseBracket.series_add (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M)
    (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x)
    (b b' : SmoothBilinearForm I S) (t : ℝ≥0) :
    PathwiseBracket.series p z c x (b + b') t = PathwiseBracket.series p z c x b t + PathwiseBracket.series p z c x b' t := by
  obtain ⟨M, hM⟩ := hpl t
  simp only [PathwiseBracket.series_eq hM _ le_rfl, PathwiseBracket.prefixSum_add hp hx]

private lemma PathwiseBracket.series_smul (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M) (k : ℝ) (b : SmoothBilinearForm I S) (t : ℝ≥0) :
    PathwiseBracket.series p z c x (k • b) t = k * PathwiseBracket.series p z c x b t := by
  obtain ⟨M, hM⟩ := hpl t
  simp only [PathwiseBracket.series_eq hM _ le_rfl, PathwiseBracket.prefixSum_smul]

private lemma PathwiseBracket.continuous_series (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M)
    (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x)
    (b : SmoothBilinearForm I S) : Continuous (PathwiseBracket.series p z c x b) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨M, hM⟩ := hpl (t + 1)
  refine (PathwiseBracket.continuous_prefixSum hp hx M b).continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs using (PathwiseBracket.series_eq hM b (le_of_lt hs)).symm

private lemma PathwiseBracket.locallyBoundedVariationOn_series (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M)
    (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x)
    (b : SmoothBilinearForm I S) : LocallyBoundedVariationOn (PathwiseBracket.series p z c x b) Set.univ := by
  intro s t hs ht
  obtain ⟨M, hM⟩ := hpl t
  rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (f' := PathwiseBracket.prefixSum p z c x M b) fun r hr ↦
    PathwiseBracket.series_eq hM b hr.2.2]
  exact PathwiseBracket.locallyBoundedVariationOn_prefixSum hp hx M b s t hs ht

private lemma PathwiseBracket.monotone_series (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M)
    (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hp0 : ∀ r y, 0 ≤ p r y)
    (hx : PathwiseBracket.IsGood c x) {b : SmoothBilinearForm I S} (hb : ∀ (y : S) (u : TangentSpace I y), 0 ≤ b y u u) :
    Monotone (PathwiseBracket.series p z c x b) := by
  intro s t hst
  obtain ⟨M, hM⟩ := hpl t
  rw [PathwiseBracket.series_eq hM b hst, PathwiseBracket.series_eq hM b le_rfl]
  exact PathwiseBracket.monotone_prefixSum hp hp0 hx M hb hst

/-- Multiplication of the form by a function `f` is integration of `f` along the path. -/
private lemma PathwiseBracket.series_mul (hpl : ∀ t, ∃ M, PathwiseBracket.IsPlateau p x t M)
    (hp : ∀ r, tsupport (p r) ⊆ (z r).source) (hx : PathwiseBracket.IsGood c x) (f : C^∞⟮I, S; ℝ⟯)
    {b b' : SmoothBilinearForm I S} (hb : ∀ y, b' y = f y • b y) (t : ℝ≥0) :
    PathwiseBracket.series p z c x b' t = pathIntegral (fun s ↦ f (x s)) (PathwiseBracket.series p z c x b) t := by
  obtain ⟨M, hM⟩ := hpl t
  rw [pathIntegral_congr_on_Icc (PathwiseBracket.locallyBoundedVariationOn_series hpl hp hx b)
    (PathwiseBracket.continuous_series hpl hp hx b).isRightContinuous (PathwiseBracket.locallyBoundedVariationOn_prefixSum hp hx M b)
    (PathwiseBracket.continuous_prefixSum hp hx M b).isRightContinuous fun s hs ↦ PathwiseBracket.series_eq hM b hs,
    PathwiseBracket.series_eq hM b' le_rfl, PathwiseBracket.prefixSum_eq_sum,
    show PathwiseBracket.prefixSum p z c x M b = _ from funext (PathwiseBracket.prefixSum_eq_sum M b)]
  refine Eq.trans ?_ (IntegralOrder.weightedSum (fun q : Fin M × Fin n × Fin n ↦ c q.1 q.2.1 q.2.2)
    (fun q s ↦ PathwiseBracket.coeff p z b q.1 q.2.1 q.2.2 (x s)) (fun s ↦ f (x s)) (fun q ↦ hx.continuous _ _ _)
    (fun q ↦ hx.locallyBoundedVariationOn _ _ _) (fun q ↦ (PathwiseBracket.continuous_coeff hp b _ _ _).comp hx.continuous_path)
    (f.contMDiff.continuous.comp hx.continuous_path) t).symm
  refine Finset.sum_congr rfl fun q _ ↦ pathIntegral_congr _ fun s _ _ ↦ ?_
  simp only [PathwiseBracket.coeff, hb]
  exact mul_left_comm _ _ _

end Path

/-! ### Versions for all forms together -/

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Almost every path has the properties that are used for all forms together. -/
private lemma PathwiseBracket.ae_isGood (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {n : ℕ}
    {F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯} {C : ℕ → Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ r i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F r i (X t ω)) (fun t ω ↦ F r j (X t ω)) (C r i j)) :
    ∀ᵐ ω ∂P, PathwiseBracket.IsGood (fun r i j s ↦ C r i j s ω) fun s ↦ X s ω := by
  have h1 : ∀ᵐ ω ∂P, ∀ r i j, Continuous (fun s ↦ C r i j s ω) ∧ LocallyBoundedVariationOn (fun s ↦ C r i j s ω) Set.univ := by
    refine ae_all_iff.2 fun r ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ ?_
    obtain ⟨_, _, _, _, _, _, hcov⟩ := hC r i j
    exact hcov.continuous.and hcov.hasLocallyFiniteVariation
  have h2 := ae_all_iff.2 fun r ↦ PositiveMatrix.positive h𝓕 (Y := fun t ω i ↦ F r i (X t ω))
    (fun i ↦ hX.isContinuousSemimartingale (F r i)) (hC r)
  filter_upwards [hX.continuous, h1, h2] with ω hc h1 h2
  exact ⟨hc, fun r i j ↦ (h1 r i j).1, fun r i j ↦ (h1 r i j).2, h2⟩

/-- [kallenberg2021], Theorem 35.1, with one null set for all forms and functions: there are
versions `B(b)` of `b[X]`, for all smooth bilinear forms `b` together, such that `B` is linear for
every `ω` and all times, and such that almost surely, for all `f` and `b` together,
`B(f b) = f(X) · B(b)`, and `B(b)` is nondecreasing if `b` is non-negative definite. For given `f`
and `g`, (i) holds for this `B` up to a null set, by `isManifoldCovariation_tensorForm_iff`. It is
not stated outside one null set, since `[f(X), g(X)]` is itself defined up to a null set that
depends on `f` and `g`. -/
theorem exists_linearMap_isManifoldCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    ∃ B : SmoothBilinearForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ), (∀ b : SmoothBilinearForm I S, IsManifoldCovariation I 𝓕 P X b (B b)) ∧
      ∀ᵐ ω ∂P, (∀ (f : C^∞⟮I, S; ℝ⟯) (b b' : SmoothBilinearForm I S), (∀ x, b' x = f x • b x) →
          ∀ t, B b' t ω = finiteVariationIntegral (fun s ω ↦ f (X s ω)) (B b) t ω) ∧
        ∀ b : SmoothBilinearForm I S, (∀ (x : S) (u : TangentSpace I x), 0 ≤ b x u u) → Monotone fun t ↦ B b t ω := by
  classical
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, hp0, hpc, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  have hp : ∀ r, tsupport (p r) ⊆ (z r).source := fun r ↦ (hpc r).2
  choose C hC using fun r i j ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hX.isContinuousSemimartingale (F r i))
    (hX.isContinuousSemimartingale (F r j))).1
  let G : Ω → Prop := fun ω ↦ PathwiseBracket.IsGood (fun r i j s ↦ C r i j s ω) fun s ↦ X s ω
  have hG : ∀ᵐ ω ∂P, G ω := PathwiseBracket.ae_isGood h𝓕 hX hC
  have hpl : ∀ ω, G ω → ∀ t, ∃ M, PathwiseBracket.IsPlateau p (fun s ↦ X s ω) t M := by
    intro ω hω t
    obtain ⟨M, hM⟩ := hsum ((fun s ↦ X s ω) '' Set.Icc 0 t) (isCompact_Icc.image hω.continuous_path)
    exact ⟨M, fun m hm s hs ↦ hM m hm _ ⟨s, ⟨zero_le, hs⟩, rfl⟩⟩
  let B : SmoothBilinearForm I S →ₗ[ℝ] (ℝ≥0 → Ω → ℝ) :=
    { toFun := fun b t ω ↦ if G ω then PathwiseBracket.series p z (fun r i j s ↦ C r i j s ω) (fun s ↦ X s ω) b t else 0
      map_add' := by
        intro b b'
        funext t ω
        by_cases hω : G ω
        · simpa [hω] using PathwiseBracket.series_add (hpl ω hω) hp hω b b' t
        · simp [hω]
      map_smul' := by
        intro k b
        funext t ω
        by_cases hω : G ω
        · simpa [hω] using PathwiseBracket.series_smul (hpl ω hω) k b t
        · simp [hω] }
  have hB : ∀ ω, G ω → ∀ b, (fun t ↦ B b t ω) = PathwiseBracket.series p z (fun r i j s ↦ C r i j s ω) (fun s ↦ X s ω) b :=
    fun ω hω b ↦ funext fun t ↦ ite_eq_left hω
  refine ⟨B, fun b ↦ ?_, ?_⟩
  · obtain ⟨⟨V, hV⟩, hiff⟩ := exists_isManifoldCovariation_and_unique h𝓕 hX b
    have hVB : Indistinguishable P V (B b) := by
      choose a ha hrep using BracketVersions.prefixRep_triples hp hF b
      have h := ae_all_iff.2 fun M ↦ BracketVersions.integral_eq hV (hrep M) fun q ↦ hC q.1 q.2.1 q.2.2
      filter_upwards [hG, h, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation] with ω hω h cV zV vV t
      obtain ⟨M, hM⟩ := hpl ω hω t
      refine Eq.trans ?_ (((h M t).trans ?_).trans (congrFun (hB ω hω b) t).symm)
      · refine Eq.symm ((pathIntegral_congr _ (w := fun _ ↦ 1) fun s _ hs ↦ ?_).trans ?_)
        · exact (BracketVersions.prefix_apply p M _).trans (hM M le_rfl s hs)
        · rw [(pathIntegral_spec vV cV.isRightContinuous).2.1, zV, sub_zero]
      · rw [PathwiseBracket.series_eq hM b le_rfl, PathwiseBracket.prefixSum_eq_sum]
        exact Finset.sum_congr rfl fun q _ ↦ pathIntegral_congr _ fun s _ _ ↦ ha M q _
    refine (hiff V (B b) hV).2 ⟨fun t ↦ ?_, hVB.symm⟩
    exact (stronglyAdapted_of_indistinguishable h𝓕 (fun t ↦ (hV.adapted t).stronglyMeasurable) hVB t).measurable
  · filter_upwards [hG] with ω hω
    refine ⟨fun f b b' hb t ↦ ?_, fun b hb ↦ ?_⟩
    · rw [finiteVariationIntegral, hB ω hω b]
      exact (congrFun (hB ω hω b') t).trans (PathwiseBracket.series_mul (hpl ω hω) hp hω f hb t)
    · rw [hB ω hω b]
      exact PathwiseBracket.monotone_series (hpl ω hω) hp hp0 hω hb

end Covariation

end Kallenberg.Internal.StochasticGeometry
