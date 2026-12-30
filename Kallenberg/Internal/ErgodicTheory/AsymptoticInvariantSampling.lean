/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Auxiliary results

Samples of a stationary process at asymptotically invariant times: the common argument, and real
time.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

open MeasurableSpace (measurableJointAEInvariants)

section ConvexHull

variable {𝕋 V : Type*} [AddCommGroup 𝕋] {mV : MeasurableSpace V} {Q : Measure V} [IsProbabilityMeasure Q] {T : 𝕋 → V → V}

/-- On a probability space, the mean of `|G|` is at most the norm of `G` in `L^2`. -/
private theorem integral_abs_le_norm (G : Lp ℝ 2 Q) : ∫ x, |G x| ∂Q ≤ ‖G‖ := by
  have h1 : ∫ x, |G x| ∂Q = (eLpNorm G 1 Q).toReal := by
    rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable G)]
    exact integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable G)
  rw [h1, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top G) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- The conditional expectation of `F` given the almost invariant sets is in the closed convex hull
in `L^2` of the functions `F ∘ T s`. It is the element of least norm. -/
private theorem exists_mem_closure_convexHull (hadd : ∀ s t, T (s + t) = T s ∘ T t) (hT : ∀ s, MeasurePreserving (T s) Q Q)
    (F : Lp ℝ 2 Q) : ∃ h ∈ closure (convexHull ℝ (Set.range fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (T s) (hT s) F)),
      (∀ t, Lp.compMeasurePreservingₗᵢ ℝ (T t) (hT t) h = h) ∧ h =ᵐ[Q] Q[F | measurableJointAEInvariants T Q] := by
  set U : 𝕋 → Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q := fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (T s) (hT s) with hU
  set R : Set (Lp ℝ 2 Q) := Set.range fun s ↦ U s F with hR
  have hcoe (s : 𝕋) (u : Lp ℝ 2 Q) : U s u =ᵐ[Q] u ∘ T s := Lp.coeFn_compMeasurePreserving u (hT s)
  have hUU (s t : 𝕋) : U t (U s F) = U (s + t) F := by
    refine Lp.ext ?_
    have h1 := (hT t).quasiMeasurePreserving.ae (hcoe s F)
    filter_upwards [hcoe t (U s F), h1, hcoe (s + t) F] with x h2 h3 h4
    rw [h2, h4, Function.comp_apply, h3, hadd]
    rfl
  have hconv : Convex ℝ (closure (convexHull ℝ R)) := (convex_convexHull ℝ R).closure
  have hne : (closure (convexHull ℝ R)).Nonempty := ⟨U 0 F, subset_closure (subset_convexHull ℝ R ⟨0, rfl⟩)⟩
  have hmap (t : 𝕋) : ∀ u ∈ closure (convexHull ℝ R), U t u ∈ closure (convexHull ℝ R) := by
    have h1 : Set.MapsTo (U t) (convexHull ℝ R) (convexHull ℝ R) := by
      refine Set.mapsTo_iff_image_subset.2 ?_
      have h2 : (U t) '' convexHull ℝ R = convexHull ℝ ((U t) '' R) := (U t).toLinearMap.image_convexHull R
      rw [h2]
      refine convexHull_mono ?_
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s + t, (hUU s t).symm⟩
    exact h1.closure (U t).continuous
  obtain ⟨h, hh, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne isClosed_closure.isComplete hconv 0
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hconv hh).1 hmin
  have hfix (t : 𝕋) : U t h = h := by
    have h1 := hinner _ (hmap t h hh)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
    have h2 := norm_sub_sq_real h (U t h)
    rw [(U t).norm_map] at h2
    have h3 : ‖h - U t h‖ ^ 2 ≤ 0 := by linarith
    have h4 : ‖h - U t h‖ = 0 := by
      have := sq_nonneg ‖h - U t h‖
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 this)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h4)).symm
  refine ⟨h, hh, hfix, ?_⟩
  have hJ : measurableJointAEInvariants T Q ≤ mV := inf_le_left
  have hE (u : Lp ℝ 2 Q) : condExpL2 ℝ ℝ hJ u =ᵐ[Q] Q[u | measurableJointAEInvariants T Q] := by
    have h1 := (Lp.memLp u).condExpL2_ae_eq_condExp (𝕜 := ℝ) hJ
    rwa [Lp.toLp_coeFn] at h1
  have hi (u : Lp ℝ 2 Q) : Integrable u Q := (Lp.memLp u).integrable one_le_two
  have hsub : closure (convexHull ℝ R) ⊆ {u | condExpL2 ℝ ℝ hJ u = condExpL2 ℝ ℝ hJ F} := by
    refine closure_minimal (convexHull_min ?_ ?_) ?_
    · rintro _ ⟨s, rfl⟩
      refine Subtype.ext (Lp.ext ?_)
      exact (hE _).trans ((condExp_congr_ae (hcoe s F)).trans ((condExp_comp_measurableJointAEInvariants hT s (hi F)).trans (hE F).symm))
    · exact (convex_singleton (condExpL2 ℝ ℝ hJ F)).is_linear_preimage (condExpL2 ℝ ℝ hJ).toLinearMap.isLinear
    · exact isClosed_eq (condExpL2 ℝ ℝ hJ).continuous continuous_const
  have h1 : Q[h | measurableJointAEInvariants T Q] = h := by
    refine condExp_of_stronglyMeasurable hJ (measurable_measurableJointAEInvariants (Lp.stronglyMeasurable h).measurable
      fun s ↦ ?_).stronglyMeasurable (hi h)
    have h2 := hcoe s h
    rw [hfix s] at h2
    exact h2.symm
  have h2 : condExpL2 ℝ ℝ hJ h = condExpL2 ℝ ℝ hJ F := hsub hh
  have h3 := hE h
  rw [h2, h1] at h3
  exact h3.symm.trans (hE F)

/-- For every `δ > 0` there is a convex combination of functions `F ∘ T (s i)` whose translates by
all the `T t` are at distance at most `δ` in `L^1` from the conditional expectation of `F` given the
almost invariant sets. -/
private theorem exists_convexCombination (hadd : ∀ s t, T (s + t) = T s ∘ T t) (hT : ∀ s, MeasurePreserving (T s) Q Q)
    {F : V → ℝ} (hF : MemLp F 2 Q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (κ : Type) (I : Finset κ) (c : κ → ℝ) (s : κ → 𝕋), (∀ i ∈ I, 0 ≤ c i) ∧ ∑ i ∈ I, c i = 1 ∧
      ∀ t, ∫ x, |∑ i ∈ I, c i * F (T (s i + t) x) - (Q[F | measurableJointAEInvariants T Q]) x| ∂Q ≤ δ := by
  obtain ⟨h, hh, hfix, hcond⟩ := exists_mem_closure_convexHull hadd hT (hF.toLp F)
  obtain ⟨v, hv, hvh⟩ := Metric.mem_closure_iff.1 hh δ hδ
  rw [convexHull_eq] at hv
  obtain ⟨κ, I, c, z, hc0, hc1, hz, rfl⟩ := hv
  choose! s hs using hz
  refine ⟨κ, I, c, s, hc0, hc1, fun t ↦ ?_⟩
  set U : 𝕋 → Lp ℝ 2 Q →ₗᵢ[ℝ] Lp ℝ 2 Q := fun s ↦ Lp.compMeasurePreservingₗᵢ ℝ (T s) (hT s) with hU
  have hcoe (s : 𝕋) (u : Lp ℝ 2 Q) : U s u =ᵐ[Q] u ∘ T s := Lp.coeFn_compMeasurePreserving u (hT s)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hc1, dist_comm, dist_eq_norm, ← (U t).norm_map] at hvh
  refine le_trans (le_of_eq ?_) ((integral_abs_le_norm _).trans hvh.le)
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ x ∂Q, ∀ i ∈ I, z i (T t x) = F (T (s i + t) x) := by
    refine (Finset.eventually_all I).2 fun i hi ↦ ?_
    have h2 := (hT t).quasiMeasurePreserving.ae (hcoe (s i) (hF.toLp F))
    have h3 := ((hT (s i)).comp (hT t)).quasiMeasurePreserving.ae hF.coeFn_toLp
    filter_upwards [h2, h3] with x h4 h5
    rw [← hs i hi, hadd]
    exact h4.trans h5
  have h2 : ∀ᵐ x ∂Q, (∑ i ∈ I, c i • z i : Lp ℝ 2 Q) (T t x) = ∑ i ∈ I, c i * z i (T t x) := by
    refine (hT t).quasiMeasurePreserving.ae (p := fun y ↦ (∑ i ∈ I, c i • z i : Lp ℝ 2 Q) y = ∑ i ∈ I, c i * z i y) ?_
    have h3 : ∀ᵐ y ∂Q, ∀ i ∈ I, (c i • z i : Lp ℝ 2 Q) y = c i * z i y :=
      (Finset.eventually_all I).2 fun i _ ↦ Lp.coeFn_smul (c i) (z i)
    filter_upwards [Lp.coeFn_finsetSum I fun i ↦ c i • z i, h3] with y h4 h5
    rw [h4, Finset.sum_apply]
    exact Finset.sum_congr rfl h5
  have h3 : h =ᵐ[Q] Q[F | measurableJointAEInvariants T Q] := hcond.trans (condExp_congr_ae hF.coeFn_toLp)
  have h4 : U t (∑ i ∈ I, c i • z i - h) = U t (∑ i ∈ I, c i • z i) - h := by rw [map_sub, hfix t]
  rw [h4]
  filter_upwards [h1, h2, h3, Lp.coeFn_sub (U t (∑ i ∈ I, c i • z i)) h, hcoe t (∑ i ∈ I, c i • z i)] with x e1 e2 e3 e4 e5
  rw [e4, Pi.sub_apply, e5, Function.comp_apply, e2, e3, Finset.sum_congr rfl fun i hi ↦ by rw [← e1 i hi]]

end ConvexHull

section Products

/-- Products of numbers of `[0, 1]` differ by at most the sum of the differences of the factors. -/
private theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1) : |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have h1 := ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    have hA0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).1
    have hA1 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).1)
      fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).2
    have hbj := hb j (Finset.mem_insert_self j s)
    have h2 : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i = (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hA0]
      exact mul_le_of_le_one_right (abs_nonneg _) hA1
    · rw [abs_mul, abs_of_nonneg hbj.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hbj.2).trans h1

variable {𝕋 Ω : Type*} [AddCommGroup 𝕋] [MeasurableSpace 𝕋] [MeasurableAdd₂ 𝕋] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Let `g j`, `j < k`, be processes with values in `[0, 1]`. Suppose that some convex combinations
of translates of `g j` are close to `H j` in `L^1`, uniformly over all the translates. Then the mean
of `∏ g j (t j)`, integrated over the times `t` with asymptotically invariant laws, tends to the
mean of `∏ H j`. -/
private theorem tendsto_integral_prod {k : ℕ} {g : Fin k → 𝕋 → Ω → ℝ} (hg : ∀ j, Measurable fun q : 𝕋 × Ω ↦ g j q.1 q.2)
    (hg01 : ∀ j s ω, 0 ≤ g j s ω ∧ g j s ω ≤ 1) {H : Fin k → Ω → ℝ} (hH : ∀ j, Measurable (H j))
    (hH01 : ∀ᵐ ω ∂P, ∀ j, 0 ≤ H j ω ∧ H j ω ≤ 1)
    (happ : ∀ j, ∀ δ : ℝ, 0 < δ → ∃ (κ : Type) (I : Finset κ) (c : κ → ℝ) (s : κ → 𝕋), (∀ i ∈ I, 0 ≤ c i) ∧ ∑ i ∈ I, c i = 1 ∧
      ∀ t, ∫ ω, |∑ i ∈ I, c i * g j (s i + t) ω - H j ω| ∂P ≤ δ)
    {ν : ℕ → Measure (Fin k → 𝕋)} [∀ n, IsProbabilityMeasure (ν n)] (hν : Measure.IsAsymptoticallyInvariant ν atTop) :
    Tendsto (fun n ↦ ∫ t, ∫ ω, ∏ j, g j (t j) ω ∂P ∂ν n) atTop (𝓝 (∫ ω, ∏ j, H j ω ∂P)) := by
  set Φ : (Fin k → 𝕋) → ℝ := fun t ↦ ∫ ω, ∏ j, g j (t j) ω ∂P with hΦ
  set L : ℝ := ∫ ω, ∏ j, H j ω ∂P with hL
  have hgm (j : Fin k) (s : 𝕋) : Measurable (g j s) := (hg j).comp measurable_prodMk_left
  have hprod01 (t : Fin k → 𝕋) (ω : Ω) : 0 ≤ ∏ j, g j (t j) ω ∧ ∏ j, g j (t j) ω ≤ 1 :=
    ⟨Finset.prod_nonneg fun j _ ↦ (hg01 j _ ω).1, Finset.prod_le_one₀ (fun j _ ↦ (hg01 j _ ω).1) fun j _ ↦ (hg01 j _ ω).2⟩
  have hprodi (t : Fin k → 𝕋) : Integrable (fun ω ↦ ∏ j, g j (t j) ω) P :=
    .of_bound (Finset.measurable_fun_prod _ fun j _ ↦ hgm j (t j)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hprod01 t ω).1]; exact (hprod01 t ω).2)
  have hΦm : Measurable Φ := by
    have h1 : Measurable fun q : (Fin k → 𝕋) × Ω ↦ ∏ j, g j (q.1 j) q.2 :=
      Finset.measurable_fun_prod _ fun j _ ↦ (hg j).comp
        (f := fun q : (Fin k → 𝕋) × Ω ↦ (q.1 j, q.2)) (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hΦ1 (t : Fin k → 𝕋) : |Φ t| ≤ 1 := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω ↦ ∏ j, g j (t j) ω) (C := 1)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hprod01 t ω).1]; exact (hprod01 t ω).2)
    simpa using h1
  have hshift (r : Fin k → 𝕋) : Tendsto (fun n ↦ |∫ t, Φ t ∂ν n - ∫ t, Φ (t + r) ∂ν n|) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * 1)) (hν.2 r) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h1
    have h2 : Tendsto (fun n ↦ ‖∫ t, Φ t ∂ν n - ∫ t, Φ (t + r) ∂ν n‖ₑ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
      have h3 : ∫ t, Φ (t + r) ∂ν n = ∫ t, Φ t ∂(ν n ∗ Measure.dirac r) := by
        rw [Measure.conv_dirac, integral_map (measurable_add_const r).aemeasurable hΦm.aestronglyMeasurable]
      rw [h3]
      exact enorm_integral_sub_integral_le_mul_etvDist _ _ hΦm hΦ1
    have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h4
    exact h4.congr fun n ↦ (toReal_enorm _).trans (Real.norm_eq_abs _)
  refine Metric.tendsto_atTop'.2 fun ε hε ↦ ?_
  set δ : ℝ := ε / (2 * (k + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hkδ : k * δ < ε / 2 := by
    have h1 : (k + 1) * δ = ε / 2 := by rw [hδ]; field_simp
    linarith
  choose κ I c s hc0 hc1 hcs using fun j ↦ happ j δ hδ0
  set A : Finset ((j : Fin k) → κ j) := Fintype.piFinset I with hA
  set C : ((j : Fin k) → κ j) → ℝ := fun p ↦ ∏ j, c j (p j) with hC
  set r : ((j : Fin k) → κ j) → Fin k → 𝕋 := fun p j ↦ s j (p j) with hr
  have hC0 : ∀ p ∈ A, 0 ≤ C p := fun p hp ↦ Finset.prod_nonneg fun j _ ↦ hc0 j _ (Fintype.mem_piFinset.1 hp j)
  have hC1 : ∑ p ∈ A, C p = 1 := by
    rw [hA, hC, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun j _ ↦ hc1 j
  have hHi : Integrable (fun ω ↦ ∏ j, H j ω) P := by
    refine .of_bound (Finset.measurable_fun_prod _ fun j _ ↦ hH j).aestronglyMeasurable 1 ?_
    filter_upwards [hH01] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hω j).1)]
    exact Finset.prod_le_one₀ (fun j _ ↦ (hω j).1) fun j _ ↦ (hω j).2
  have hS01 (t : Fin k → 𝕋) (ω : Ω) (j : Fin k) :
      0 ≤ ∑ i ∈ I j, c j i * g j (s j i + t j) ω ∧ ∑ i ∈ I j, c j i * g j (s j i + t j) ω ≤ 1 := by
    refine ⟨Finset.sum_nonneg fun i hi ↦ mul_nonneg (hc0 j i hi) (hg01 j _ ω).1, ?_⟩
    rw [← hc1 j]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_of_le_one_right (hc0 j i hi) (hg01 j _ ω).2
  have hSi (t : Fin k → 𝕋) (j : Fin k) : Integrable (fun ω ↦ |∑ i ∈ I j, c j i * g j (s j i + t j) ω - H j ω|) P := by
    refine .of_bound ((Finset.measurable_fun_sum _ fun i _ ↦ (hgm j _).const_mul _).sub (hH j)).aestronglyMeasurable.norm 1 ?_
    filter_upwards [hH01] with ω hω
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [(hω j).1, (hω j).2, (hS01 t ω j).1, (hS01 t ω j).2]
  have hkey (t : Fin k → 𝕋) : |∑ p ∈ A, C p * Φ (t + r p) - L| ≤ k * δ := by
    have h1 : ∑ p ∈ A, C p * Φ (t + r p) = ∫ ω, ∏ j, ∑ i ∈ I j, c j i * g j (s j i + t j) ω ∂P := by
      simp only [hΦ, ← integral_const_mul]
      rw [← integral_finsetSum _ fun p _ ↦ (hprodi (t + r p)).const_mul (C p)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hC, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Pi.add_apply, add_comm (t j)]
    have hi : Integrable (fun ω ↦ ∏ j, ∑ i ∈ I j, c j i * g j (s j i + t j) ω) P := by
      refine .of_bound (Finset.measurable_fun_prod _ fun j _ ↦ Finset.measurable_fun_sum _ fun i _ ↦
        (hgm j _).const_mul _).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hS01 t ω j).1)]
      exact Finset.prod_le_one₀ (fun j _ ↦ (hS01 t ω j).1) fun j _ ↦ (hS01 t ω j).2
    rw [h1, hL, ← integral_sub hi hHi]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |∏ j, ∑ i ∈ I j, c j i * g j (s j i + t j) ω - ∏ j, H j ω| ∂P
        ≤ ∫ ω, ∑ j, |∑ i ∈ I j, c j i * g j (s j i + t j) ω - H j ω| ∂P := by
          refine integral_mono_ae (hi.sub hHi).abs (integrable_finsetSum _ fun j _ ↦ hSi t j) ?_
          filter_upwards [hH01] with ω hω
          exact abs_prod_sub_prod_le _ (fun j _ ↦ hS01 t ω j) fun j _ ↦ hω j
      _ = ∑ j, ∫ ω, |∑ i ∈ I j, c j i * g j (s j i + t j) ω - H j ω| ∂P := integral_finsetSum _ fun j _ ↦ hSi t j
      _ ≤ ∑ _j : Fin k, δ := Finset.sum_le_sum fun j _ ↦ hcs j (t j)
      _ = k * δ := by simp
  have hsum : Tendsto (fun n ↦ ∑ p ∈ A, C p * |∫ t, Φ t ∂ν n - ∫ t, Φ (t + r p) ∂ν n|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum A fun p _ ↦ (hshift (r p)).const_mul (C p)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop'.1 hsum) (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  have h1' := (le_abs_self _).trans_lt h1
  have hΦi (p : (j : Fin k) → κ j) : Integrable (fun t ↦ C p * Φ (t + r p)) (ν n) :=
    (Integrable.of_bound (hΦm.comp (measurable_add_const (r p))).aestronglyMeasurable 1 (.of_forall fun t ↦ hΦ1 _)).const_mul _
  have h2 : |∑ p ∈ A, C p * ∫ t, Φ (t + r p) ∂ν n - L| ≤ k * δ := by
    have h3 : ∑ p ∈ A, C p * ∫ t, Φ (t + r p) ∂ν n - L = ∫ t, (∑ p ∈ A, C p * Φ (t + r p) - L) ∂ν n := by
      rw [integral_sub (integrable_finsetSum _ fun p _ ↦ hΦi p) (integrable_const L), integral_finsetSum _ fun p _ ↦ hΦi p]
      simp [integral_const_mul]
    rw [h3]
    simpa using norm_integral_le_of_norm_le_const (μ := ν n) (f := fun t ↦ ∑ p ∈ A, C p * Φ (t + r p) - L) (.of_forall hkey)
  have h4 : ∫ t, Φ t ∂ν n - L = ∑ p ∈ A, C p * (∫ t, Φ t ∂ν n - ∫ t, Φ (t + r p) ∂ν n) + (∑ p ∈ A, C p * ∫ t, Φ (t + r p) ∂ν n - L) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hC1]
    ring
  have h5 : |∑ p ∈ A, C p * (∫ t, Φ t ∂ν n - ∫ t, Φ (t + r p) ∂ν n)| ≤ ∑ p ∈ A, C p * |∫ t, Φ t ∂ν n - ∫ t, Φ (t + r p) ∂ν n| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hC0 p hp)]
  rw [Real.dist_eq, h4]
  exact (abs_add_le _ _).trans_lt (by linarith)

end Products

section Boxes

variable {S : Type*}

/-- The sets `{x | x i ∈ B i for i < k}` of sequences, with `B i` open, form a π-system. -/
private theorem isPiSystem_boxes [TopologicalSpace S] :
    IsPiSystem {A : Set (ℕ → S) | ∃ (k : ℕ) (B : ℕ → Set S), (∀ i, IsOpen (B i)) ∧ A = (Finset.range k : Set ℕ).pi B} := by
  classical
  rintro _ ⟨k, B, hB, rfl⟩ _ ⟨l, D, hD, rfl⟩ -
  refine ⟨max k l, fun i ↦ (if i < k then B i else Set.univ) ∩ (if i < l then D i else Set.univ), fun i ↦ ?_, ?_⟩
  · refine IsOpen.inter ?_ ?_
    · split_ifs
      exacts [hB i, isOpen_univ]
    · split_ifs
      exacts [hD i, isOpen_univ]
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.coe_range, Set.mem_Iio, lt_max_iff]
    constructor
    · rintro ⟨h1, h2⟩ i -
      constructor
      · split_ifs with h
        exacts [h1 i h, trivial]
      · split_ifs with h
        exacts [h2 i h, trivial]
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simpa [hi] using (h i (Or.inl hi)).1
      · simpa [hi] using (h i (Or.inr hi)).2

/-- Weak convergence of laws on `S^∞` follows from the convergence of the masses of the boxes of
open sets. -/
private theorem tendsto_probabilityMeasure_of_boxes [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {M : ℕ → ProbabilityMeasure (ℕ → S)} {N : ProbabilityMeasure (ℕ → S)}
    (h : ∀ (k : ℕ) (B : ℕ → Set S), (∀ i, MeasurableSet (B i)) →
      Tendsto (fun n ↦ (M n : Measure (ℕ → S)).real ((Finset.range k : Set ℕ).pi B)) atTop
        (𝓝 ((N : Measure (ℕ → S)).real ((Finset.range k : Set ℕ).pi B)))) : Tendsto M atTop (𝓝 N) := by
  classical
  refine isPiSystem_boxes.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · rintro _ ⟨k, B, hB, rfl⟩
    exact .pi (Finset.countable_toSet _) fun i _ ↦ (hB i).measurableSet
  · intro u hu x hx
    obtain ⟨I, v, hv, hvu⟩ := isOpen_pi_iff.1 hu x hx
    obtain ⟨k, hk⟩ := Finset.exists_nat_subset_range I
    have hB (i : ℕ) : IsOpen (if i ∈ I then v i else Set.univ) := by
      split_ifs with hi
      exacts [(hv i hi).1, isOpen_univ]
    refine ⟨_, ⟨k, fun i ↦ if i ∈ I then v i else Set.univ, hB, rfl⟩, ?_, ?_⟩
    · refine (isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ hB i).mem_nhds fun i _ ↦ ?_
      simp only
      split_ifs with hi
      exacts [(hv i hi).2, trivial]
    · refine fun y hy ↦ hvu fun i hi ↦ ?_
      have h1 := hy i (hk hi)
      simpa [Finset.mem_coe.1 hi] using h1
  · rintro _ ⟨k, B, hB, rfl⟩
    exact NNReal.tendsto_coe.1 (h k B fun i ↦ (hB i).measurableSet)

/-- The indicator of a box is the product of the indicators. -/
private theorem indicator_pi_range (k : ℕ) (B : ℕ → Set S) (x : ℕ → S) :
    ((Finset.range k : Set ℕ).pi B).indicator (fun _ ↦ (1 : ℝ)) x = ∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (x j) := by
  classical
  by_cases hx : x ∈ (Finset.range k : Set ℕ).pi B
  · rw [Set.indicator_of_mem hx]
    exact (Finset.prod_eq_one fun (j : Fin k) _ ↦
      Set.indicator_of_mem (hx j (Finset.mem_coe.2 (Finset.mem_range.2 j.2))) _).symm
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_pi, not_forall] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨i, by simpa using hi⟩ : Fin k)) (Set.indicator_of_notMem hxi _)).symm

variable [MeasurableSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The mass of a box under the law of a sample. -/
private theorem sampleLaw_real_box {𝕋 : Type*} [MeasurableSpace 𝕋] {X : 𝕋 → Ω → S} (hX : Measurable fun q : 𝕋 × Ω ↦ X q.1 q.2)
    (μ : Measure (ℕ → 𝕋)) [IsProbabilityMeasure μ] (k : ℕ) {B : ℕ → Set S} (hB : ∀ i, MeasurableSet (B i)) :
    (sampleLaw X P μ).real ((Finset.range k : Set ℕ).pi B) =
      ∫ t, ∫ ω, ∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (X (t j) ω) ∂P ∂(μ.map fun (t : ℕ → 𝕋) (j : Fin k) ↦ t j) := by
  have hbox : MeasurableSet ((Finset.range k : Set ℕ).pi B) := .pi (Finset.countable_toSet _) fun i _ ↦ hB i
  have hind (j : ℕ) : Measurable ((B j).indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator (hB j)
  have hm : Measurable fun (p : Ω × (ℕ → 𝕋)) (i : ℕ) ↦ X (p.2 i) p.1 :=
    measurable_pi_iff.2 fun i ↦ hX.comp (f := fun p : Ω × (ℕ → 𝕋) ↦ (p.2 i, p.1))
      (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
  have hres : Measurable fun (t : ℕ → 𝕋) (j : Fin k) ↦ t j := measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
  have h1 : Measurable fun q : (Fin k → 𝕋) × Ω ↦ ∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (X (q.1 j) q.2) :=
    Finset.measurable_fun_prod _ fun j _ ↦
      (hind j).comp (hX.comp (f := fun q : (Fin k → 𝕋) × Ω ↦ (q.1 j, q.2))
        (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd))
  have h2 : Measurable fun p : Ω × (ℕ → 𝕋) ↦ ∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (X (p.2 j) p.1) :=
    h1.comp ((hres.comp measurable_snd).prodMk measurable_fst)
  have h01 (p : Ω × (ℕ → 𝕋)) : ‖∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (X (p.2 j) p.1)‖ ≤ 1 := by
    rw [← indicator_pi_range k B fun i ↦ X (p.2 i) p.1]
    exact (norm_indicator_le_norm_self _ _).trans (by simp)
  rw [integral_map hres.aemeasurable h1.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable,
    ← integral_prod_symm (fun p : Ω × (ℕ → 𝕋) ↦ ∏ j : Fin k, (B j).indicator (fun _ ↦ (1 : ℝ)) (X (p.2 j) p.1))
      (.of_bound h2.aestronglyMeasurable 1 (.of_forall h01)), sampleLaw, ← integral_indicator_one hbox]
  rw [integral_map hm.aemeasurable (measurable_one.indicator hbox).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun p ↦ indicator_pi_range k B fun i ↦ X (p.2 i) p.1)

omit [IsProbabilityMeasure P] in
/-- The mass of a box under the mixture `E η^∞`. -/
private theorem bind_infinitePi_real_box {η : Ω → Measure S} (hη : Measurable η) (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω))
    (k : ℕ) {B : ℕ → Set S} (hB : ∀ i, MeasurableSet (B i)) :
    (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω).real ((Finset.range k : Set ℕ).pi B) =
      ∫ ω, ∏ j : Fin k, (η ω).real (B j) ∂P := by
  have hbox : MeasurableSet ((Finset.range k : Set ℕ).pi B) := .pi (Finset.countable_toSet _) fun i _ ↦ hB i
  have hm : Measurable fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω := Kallenberg.Internal.Exchangeability.measurable_infinitePi_const.comp hη
  have hr (j : ℕ) : Measurable fun ω ↦ (η ω).real (B j) := ((Measure.measurable_coe (hB j)).comp hη).ennreal_toReal
  rw [measureReal_def, Measure.bind_apply hbox hm.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ Finset.prod_nonneg fun (j : Fin k) _ ↦ measureReal_nonneg)
      (Finset.measurable_fun_prod _ fun (j : Fin k) _ ↦ hr j).aestronglyMeasurable]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [hη1] with ω hω
  rw [Measure.infinitePi_pi _ fun i _ ↦ hB i, Finset.prod_range, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ measureReal_nonneg]
  exact Finset.prod_congr rfl fun j _ ↦ (ofReal_measureReal (measure_ne_top _ _)).symm

end Boxes

section Sampling

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [TopologicalSpace S] [PolishSpace S]
  [MeasurableSpace S] [BorelSpace S] {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} {P' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (P' n)] {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]

/-- Used for [kallenberg2021], Lemma 27.1, for times in an abelian group `𝕋` such as `ℝ` or `ℤ`. Let
`T s`, `s ∈ 𝕋`, be maps of `V` with `T (s + t) = T s ∘ T t` that preserve the law of `χ`, and
suppose that the process `X_s = φ(T_s χ)` is jointly measurable; the map `(s, x) ↦ T s x` itself
need not be measurable. Let `ξ_n` be a `μ_n`-sample from `X`, where the laws `μ_n` on `𝕋^∞` are
asymptotically invariant, and let `η` be the conditional law of `φ(χ)` given the inverse image under
`χ` of the sets that are invariant up to null sets. Then `ξ_n → ζ` in distribution in `S^∞`, where
`ζ` has the law `E η^∞`. -/
theorem tendstoInDistribution_sample_of_measurePreserving {𝕋 : Type*} [AddCommGroup 𝕋] [MeasurableSpace 𝕋] [MeasurableAdd₂ 𝕋]
    {V : Type*} [MeasurableSpace V] {χ : Ω → V} (hχ : Measurable χ) {T : 𝕋 → V → V} (hadd : ∀ s t, T (s + t) = T s ∘ T t)
    (hTχ : ∀ s, MeasurePreserving (T s) (P.map χ) (P.map χ)) {φ : V → S} (hφ : Measurable φ)
    (hX : Measurable fun q : 𝕋 × Ω ↦ φ (T q.1 (χ q.2)))
    {μ : ℕ → Measure (ℕ → 𝕋)} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw (fun s ω ↦ φ (T s (χ ω))) P (μ n)) (P' n))
    {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw ((MeasurableSpace.measurableJointAEInvariants T (P.map χ)).comap χ) (fun ω ↦ φ (χ ω)) η P)
    {ζ : ℕ → Ω₀ → S} (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  have hχQ : MeasurePreserving χ P (P.map χ) := hχ.measurePreserving P
  have hQ : IsProbabilityMeasure (P.map χ) := (Measure.isProbabilityMeasure_map_iff hχ.aemeasurable).2 inferInstance
  have hJ : measurableJointAEInvariants T (P.map χ) ≤ ‹MeasurableSpace V› := inf_le_left
  have hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω) := by
    have h1 := hη'.condExp_eq Set.univ .univ
    rw [Set.preimage_univ, Set.indicator_univ, condExp_const ((MeasurableSpace.comap_mono hJ).trans hχ.comap_le)] at h1
    filter_upwards [h1] with ω hω
    refine ⟨?_⟩
    have h2 : (η ω Set.univ).toReal = 1 := hω.symm
    exact (ENNReal.toReal_eq_one_iff _).1 h2
  have happ (B : Set S) (hB : MeasurableSet B) (δ : ℝ) (hδ : 0 < δ) :
      ∃ (κ : Type) (I : Finset κ) (c : κ → ℝ) (s : κ → 𝕋), (∀ i ∈ I, 0 ≤ c i) ∧ ∑ i ∈ I, c i = 1 ∧
        ∀ t, ∫ ω, |∑ i ∈ I, c i * B.indicator (fun _ ↦ (1 : ℝ)) (φ (T (s i + t) (χ ω))) - (η ω).real B| ∂P ≤ δ := by
    set F : V → ℝ := fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (φ x) with hF
    have hFm : Measurable F := (measurable_const.indicator hB).comp hφ
    have hF2 : MemLp F 2 (P.map χ) := .of_bound hFm.aestronglyMeasurable 1
      (.of_forall fun x ↦ (norm_indicator_le_norm_self _ _).trans (by simp))
    obtain ⟨κ, I, c, s, hc0, hc1, hcs⟩ := exists_convexCombination hadd hTχ hF2 hδ
    refine ⟨κ, I, c, s, hc0, hc1, fun t ↦ (le_of_eq ?_).trans (hcs t)⟩
    have h1 : P[F ∘ χ | (measurableJointAEInvariants T (P.map χ)).comap χ] =ᵐ[P] fun ω ↦ (η ω).real B := hη'.condExp_eq B hB
    have h2 := condExp_comp_measurePreserving hJ hχQ (hF2.integrable one_le_two)
    have h3 : AEStronglyMeasurable (fun x ↦ |∑ i ∈ I, c i * F (T (s i + t) x) -
        ((P.map χ)[F | measurableJointAEInvariants T (P.map χ)]) x|) (P.map χ) :=
      ((Finset.measurable_fun_sum _ fun i _ ↦ (hFm.comp (hTχ _).measurable).const_mul _).aestronglyMeasurable.sub
        integrable_condExp.aestronglyMeasurable).norm
    rw [integral_map hχ.aemeasurable h3]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with ω h4 h5
    rw [← h4, h5, Function.comp_apply]
  refine ⟨fun n ↦ (hξ n).aemeasurable, hζ.aemeasurable, ?_⟩
  refine tendsto_probabilityMeasure_of_boxes fun k B hB ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, (hξ _).map_eq, hζ.map_eq]
  rw [bind_infinitePi_real_box hη hη1 k hB]
  simp only [sampleLaw_real_box (P := P) (X := fun s ω ↦ φ (T s (χ ω))) hX _ k hB]
  have hres : Measurable fun (t : ℕ → 𝕋) (j : Fin k) ↦ t j := measurable_pi_iff.2 fun j ↦ measurable_pi_apply _
  have hν (n : ℕ) : IsProbabilityMeasure ((μ n).map fun (t : ℕ → 𝕋) (j : Fin k) ↦ t j) :=
    (Measure.isProbabilityMeasure_map_iff hres.aemeasurable).2 inferInstance
  refine tendsto_integral_prod (g := fun j s ω ↦ (B j).indicator (fun _ ↦ (1 : ℝ)) (φ (T s (χ ω))))
    (H := fun j ω ↦ (η ω).real (B j)) (fun j ↦ (measurable_const.indicator (hB j)).comp hX) (fun j s ω ↦ ?_)
    (fun j ↦ ((Measure.measurable_coe (hB j)).comp hη).ennreal_toReal) ?_ (fun j ↦ happ (B j) (hB j)) (hμ k)
  · exact ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _, Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩
  · filter_upwards [hη1] with ω hω j
    exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- [kallenberg2021], Lemma 27.1, for `T = ℝ`: let `X` be a stationary, jointly measurable process
on `ℝ` in a Polish space `S`, let `ξ_n` be a `μ_n`-sample from `X`, where the laws `μ_n` on `ℝ^∞`
are asymptotically invariant, and let `η` be the conditional law of `X_0` given `processInvariants`,
the events given by the sets of paths that are invariant up to null events. Then `ξ_n → ζ` in
distribution in `S^∞`, where `ζ` has the law `E η^∞`. -/
theorem tendstoInDistribution_sample_real {X : ℝ → Ω → S} (hX : Measurable fun q : ℝ × Ω ↦ X q.1 q.2) (hst : IsStationaryProcess X P)
    {μ : ℕ → Measure (ℕ → ℝ)} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariantOnSequences μ atTop)
    {ξ : ∀ n, ℕ → Ω' n → S} (hξ : ∀ n, HasLaw (fun ω i ↦ ξ n i ω) (sampleLaw X P (μ n)) (P' n)) {η : Ω → Measure S} (hη : Measurable η)
    (hη' : HasConditionalLaw (processInvariants X P) (X 0) η P) {ζ : ℕ → Ω₀ → S}
    (hζ : HasLaw (fun ω i ↦ ζ i ω) (P.bind fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P₀) :
    TendstoInDistribution (fun n ω i ↦ ξ n i ω) atTop (fun ω i ↦ ζ i ω) P' P₀ := by
  have hχ : Measurable fun ω s ↦ X s ω := measurable_pi_iff.2 fun s ↦ hX.comp measurable_prodMk_left
  have hsh (s : ℝ) : Measurable (shiftPath (S := S) s) := measurable_pi_iff.2 fun r ↦ measurable_pi_apply (r + s)
  have hXeq (s : ℝ) (ω : Ω) : shiftPath s (fun r ↦ X r ω) 0 = X s ω := by simp [shiftPath]
  refine tendstoInDistribution_sample_of_measurePreserving (χ := fun ω s ↦ X s ω) hχ (T := fun s ↦ shiftPath (S := S) s)
    (φ := fun x ↦ x 0) (fun s t ↦ ?_) (fun s ↦ ⟨hsh s, ?_⟩) (measurable_pi_apply 0) ?_ hμ (fun n ↦ ?_) hη hη' hζ
  · ext x r
    simp only [shiftPath, Function.comp_apply, add_assoc]
  · rw [Measure.map_map (hsh s) hχ]
    exact (hst s).map_eq
  · simpa only [hXeq] using hX
  · simpa only [hXeq] using hξ n

end Sampling

end Kallenberg.Internal.ErgodicTheory
