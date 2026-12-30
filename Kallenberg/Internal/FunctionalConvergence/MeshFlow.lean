/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.FunctionalConvergence.MeshAverage
public import Kallenberg.Feller.Core
public import Kallenberg.Feller.Generator
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Approximation by powers of contractions

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.FunctionalConvergence.MeshFlow

section Operators

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A contraction does not increase the norm. -/
private lemma norm_apply_le {U : E →L[ℝ] B} (hU : ‖U‖ ≤ 1) (x : E) : ‖U x‖ ≤ ‖x‖ := by
  simpa using U.le_of_opNorm_le hU x

/-- The powers of a contraction do not increase the norm. -/
private lemma norm_pow_apply_le {U : B →L[ℝ] B} (hU : ‖U‖ ≤ 1) (k : ℕ) (x : B) : ‖(U ^ k) x‖ ≤ ‖x‖ := by
  simpa using (U ^ k).le_of_opNorm_le (MeshAverage.norm_pow_le_one U hU k) x

/-- Bounded operators which converge at each point converge uniformly on compact sets. -/
private lemma eventually_norm_sub_lt {L : ℕ → E →L[ℝ] B} {L' : E →L[ℝ] B} {M : ℝ} (hL : ∀ n, ‖L n‖ ≤ M) (hL' : ‖L'‖ ≤ M)
    (h : ∀ x, Tendsto (fun n ↦ L n x) atTop (𝓝 (L' x))) {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖L n x - L' x‖ < ε := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hL'
  have hδ : 0 < ε / (3 * (M + 1)) := by positivity
  obtain ⟨t, -, ht, hcov⟩ := hK.finite_cover_balls hδ
  have hev : ∀ᶠ n in atTop, ∀ y ∈ t, ‖L n y - L' y‖ < ε / 3 := by
    rw [eventually_all_finite ht]
    intro y _
    have h1 := ((h y).sub_const (L' y)).norm
    rw [sub_self, norm_zero] at h1
    exact h1.eventually_lt_const (by positivity)
  filter_upwards [hev] with n hn x hx
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (hcov hx)
  rw [Metric.mem_ball, dist_eq_norm] at hxy
  have hb : M * ‖x - y‖ ≤ ε / 3 := by
    calc M * ‖x - y‖ ≤ (M + 1) * (ε / (3 * (M + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  have h1 := ((L n).le_of_opNorm_le (hL n) (x - y)).trans hb
  have h2 := (L'.le_of_opNorm_le hL' (x - y)).trans hb
  have hsplit : L n x - L' x = L n (x - y) + (L n y - L' y) - L' (x - y) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  linarith [norm_sub_le (L n (x - y) + (L n y - L' y)) (L' (x - y)), norm_add_le (L n (x - y)) (L n y - L' y), hn y hy]

/-- Accumulation of the one-step errors: if a sequence follows the steps of a contraction up to an
error `δ` at each step, then it follows the powers of the contraction up to `k δ` after `k` steps.
-/
private lemma norm_pow_sub_le {U : B →L[ℝ] B} (hU : ‖U‖ ≤ 1) (x : ℕ → B) {δ : ℝ} (k : ℕ) (h : ∀ i < k, ‖U (x i) - x (i + 1)‖ ≤ δ) :
    ‖(U ^ k) (x 0) - x k‖ ≤ k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih fun i hi ↦ h i (hi.trans k.lt_succ_self)
    have h2 := h k k.lt_succ_self
    have h3 := norm_apply_le hU ((U ^ k) (x 0) - x k)
    have hsplit : (U ^ (k + 1)) (x 0) - x (k + 1) = U ((U ^ k) (x 0) - x k) + (U (x k) - x (k + 1)) := by
      rw [pow_succ', mul_apply_eq_comp, map_sub]
      abel
    rw [hsplit, Nat.cast_succ, add_mul, one_mul]
    linarith [norm_add_le (U ((U ^ k) (x 0) - x k)) (U (x k) - x (k + 1))]

/-- The difference quotient of the exponential at `0`, along positive steps which tend to `0`. -/
private lemma tendsto_quotient_exp {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n ↦ (h n : ℝ)⁻¹ * (Real.exp (h n) - 1)) atTop (𝓝 1) := by
  have h1 := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at h1
  refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩)
  · exact (NNReal.continuous_coe.tendsto 0).comp hh
  · exact (NNReal.coe_pos.2 (hp n)).ne'

end Operators

section Feller

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {J : C₀(S, ℝ) →L[ℝ] B}
  {U R : ℕ → B →L[ℝ] B} {h : ℕ → ℝ≥0} {D : Submodule ℝ C₀(S, ℝ)}

/-- The resolvent at `1` is a contraction. -/
private lemma norm_resolvent_le (hT : IsFellerSemigroup T) : ‖fellerResolvent T 1‖ ≤ 1 := by
  simpa using ((smul_fellerResolvent_injective_contraction_tendsto hT).1 1 one_pos).2.1

/-- The resolvent at `1` inverts `I - A`. -/
private lemma resolvent_sub_generator (hT : IsFellerSemigroup T) (f : (semigroupGenerator T).domain) :
    fellerResolvent T 1 ((f : C₀(S, ℝ)) - semigroupGenerator T f) = f :=
  (((existsUnique_operator_inverse_resolvent hT).2 1 one_pos).2 f _).2 (by rw [one_smul])

/-- Convergence of the powers at positive times gives convergence of the discounted averages to the
resolvent. -/
private lemma tendsto_average [CompleteSpace B] (hT : IsFellerSemigroup T) (hU : ∀ n, ‖U n‖ ≤ 1)
    (hR : ∀ n b, R n b = ∫ t : ℝ≥0, Real.exp (-(t : ℝ)) • (U n ^ ⌊t / h n⌋₊) b ∂lebesgueNNReal)
    (H : ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) (J f)) atTop (𝓝 (J (T t f)))) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ R n (J f)) atTop (𝓝 (J (fellerResolvent T 1 f))) := by
  obtain ⟨hint, hres⟩ := fellerResolvent_eq_integral hT one_pos f
  rw [hres, ← J.integral_comp_comm hint]
  simp_rw [hR, map_smul, neg_one_mul]
  have hexp : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) lebesgueNNReal := by
    simpa only [neg_one_mul] using Internal.Feller.integrable_exp_weight one_pos
  refine tendsto_integral_of_dominated_convergence (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * ‖J f‖) (fun n ↦ ?_)
    (hexp.mul_const _) (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
  · have hfloor : Measurable fun t : ℝ≥0 ↦ ⌊t / h n⌋₊ := (measurable_id.div measurable_const).nat_floor
    have hpow : StronglyMeasurable fun t : ℝ≥0 ↦ (U n ^ ⌊t / h n⌋₊) (J f) :=
      (StronglyMeasurable.of_discrete (f := fun k : ℕ ↦ (U n ^ k) (J f))).comp_measurable hfloor
    exact hexp.aestronglyMeasurable.smul hpow.aestronglyMeasurable
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (norm_pow_apply_le (hU n) _ _) (Real.exp_pos _).le
  · refine Tendsto.const_smul ?_ _
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hT.zero]
    · exact H t (pos_iff_ne_zero.2 ht) f

/-- Approximation of the generator on a core gives convergence of the discounted averages to the
resolvent. -/
private lemma tendsto_average_of_core (hT : IsFellerSemigroup T) (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hd : (semigroupGenerator T).HasCore D) (hR1 : ∀ n, ‖R n‖ ≤ 1) (hRc : ∀ n b, U n (R n b) = R n (U n b))
    (hRe : ∀ n b, U n (R n b) - R n b = (Real.exp (h n) - 1) • (R n b - b))
    (H : ∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D → ∃ g : ℕ → B, Tendsto g atTop (𝓝 (J f)) ∧
      Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (U n (g n) - g n)) atTop (𝓝 (J (semigroupGenerator T f)))) (f : C₀(S, ℝ)) :
    Tendsto (fun n ↦ R n (J f)) atTop (𝓝 (J (fellerResolvent T 1 f))) := by
  have hdense := (hasCore_semigroupGenerator_iff_dense hT one_pos hd.le_domain).1 hd
  -- First the vectors `f - A f`, for `f` in the core.
  have hcore : ∀ f : D, Tendsto (fun n ↦ R n (J ((1 : ℝ) • (f : C₀(S, ℝ)) - semigroupGenerator T ⟨f, hd.le_domain f.2⟩))) atTop
      (𝓝 (J (fellerResolvent T 1 ((1 : ℝ) • (f : C₀(S, ℝ)) - semigroupGenerator T ⟨f, hd.le_domain f.2⟩)))) := by
    intro f
    obtain ⟨g, hg, hAg⟩ := H ⟨f, hd.le_domain f.2⟩ f.2
    have hcg := (tendsto_quotient_exp hp hh).smul hg
    rw [one_smul] at hcg
    rw [one_smul, resolvent_sub_generator hT ⟨f, hd.le_domain f.2⟩, map_sub]
    have hkey : ∀ n, R n (((h n : ℝ)⁻¹ * (Real.exp (h n) - 1)) • g n - (h n : ℝ)⁻¹ • (U n (g n) - g n)) =
        ((h n : ℝ)⁻¹ * (Real.exp (h n) - 1)) • g n := by
      intro n
      rw [map_sub, map_smul, map_smul, map_sub, ← hRc, hRe, smul_smul, smul_sub]
      abel
    have hdiff := (hcg.sub hAg).const_sub (J (f : C₀(S, ℝ)) - J (semigroupGenerator T ⟨f, hd.le_domain f.2⟩))
    rw [sub_self] at hdiff
    have hsmall := squeeze_zero_norm (fun n ↦ norm_apply_le (hR1 n) _) (by simpa using hdiff.norm)
    simp_rw [map_sub (R _) (_ - _), hkey] at hsmall
    simpa using hsmall.add hcg
  -- Then all vectors, by density.
  rw [Metric.tendsto_atTop']
  intro ε hε
  have hδ : 0 < ε / (3 * (‖J‖ + 1)) := by positivity
  obtain ⟨-, ⟨g, rfl⟩, hfg⟩ := hdense.exists_dist_lt f hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop'.1 (hcore g) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h0 := hN n hn
  dsimp only at hfg
  set f' : C₀(S, ℝ) := (1 : ℝ) • (g : C₀(S, ℝ)) - semigroupGenerator T ⟨g, hd.le_domain g.2⟩
  rw [dist_eq_norm] at h0 hfg ⊢
  have hb : ‖J‖ * ‖f - f'‖ ≤ ε / 3 := by
    calc ‖J‖ * ‖f - f'‖ ≤ (‖J‖ + 1) * (ε / (3 * (‖J‖ + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  have h1 := (norm_apply_le (hR1 n) (J (f - f'))).trans ((J.le_opNorm _).trans hb)
  have h2 := (J.le_opNorm (fellerResolvent T 1 (f - f'))).trans
    ((mul_le_mul_of_nonneg_left (norm_apply_le (norm_resolvent_le hT) (f - f')) (norm_nonneg J)).trans hb)
  have hsplit : R n (J f) - J (fellerResolvent T 1 f) = R n (J (f - f')) + (R n (J f') - J (fellerResolvent T 1 f')) -
      J (fellerResolvent T 1 (f - f')) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  linarith [norm_sub_le (R n (J (f - f')) + (R n (J f') - J (fellerResolvent T 1 f'))) (J (fellerResolvent T 1 (f - f'))),
    norm_add_le (R n (J (f - f'))) (R n (J f') - J (fellerResolvent T 1 f'))]

/-- The averages converge to the resolvent uniformly along an orbit on a bounded time set. -/
private lemma eventually_average_orbit (hT : IsFellerSemigroup T) (hR1 : ∀ n, ‖R n‖ ≤ 1)
    (H : ∀ f, Tendsto (fun n ↦ R n (J f)) atTop (𝓝 (J (fellerResolvent T 1 f)))) (g : C₀(S, ℝ)) (u : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ u, ‖R n (J (T s g)) - J (fellerResolvent T 1 (T s g))‖ < ε := by
  have hcomp : IsCompact ((fun s ↦ T s g) '' Set.Iic u) := by
    refine IsCompact.image ?_ ((continuous_and_sub_eq_integral hT).1 g)
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have h1 := eventually_norm_sub_lt (L := fun n ↦ R n ∘L J) (L' := J ∘L fellerResolvent T 1) (M := ‖J‖)
    (fun n ↦ ((R n).opNorm_comp_le J).trans (mul_le_of_le_one_left (norm_nonneg _) (hR1 n)))
    ((J.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_resolvent_le hT))) H hcomp hε
  filter_upwards [h1] with n hn s hs
  exact hn _ ⟨s, hs, rfl⟩

/-- The one-step error along the orbit of a vector in the domain is small compared with the step,
uniformly on bounded time sets. -/
private lemma eventually_step_error (hT : IsFellerSemigroup T) (hp : ∀ n, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) (hR1 : ∀ n, ‖R n‖ ≤ 1)
    (hRe : ∀ n b, U n (R n b) - R n b = (Real.exp (h n) - 1) • (R n b - b))
    (H : ∀ f, Tendsto (fun n ↦ R n (J f)) atTop (𝓝 (J (fellerResolvent T 1 f)))) (g : (semigroupGenerator T).domain) (u : ℝ≥0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≤ u, ‖U n (R n (J (T s g))) - R n (J (T (s + h n) g))‖ ≤ h n * ε := by
  set A := semigroupGenerator T g with hA
  have hquot : Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (T (h n) g - g)) atTop (𝓝 A) :=
    g.2.choose_spec.comp (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hp⟩)
  have hq : ∀ᶠ n in atTop, ‖J‖ * ‖(h n : ℝ)⁻¹ • (T (h n) g - g) - A‖ < ε / 4 := by
    have h1 := (hquot.sub_const A).norm.const_mul ‖J‖
    rw [sub_self, norm_zero, mul_zero] at h1
    exact h1.eventually_lt_const (by positivity)
  have hc : ∀ᶠ n in atTop, |(h n : ℝ)⁻¹ * (Real.exp (h n) - 1) - 1| * (2 * (‖J‖ * ‖(g : C₀(S, ℝ))‖)) < ε / 4 := by
    have h1 := ((tendsto_quotient_exp hp hh).sub_const 1).abs.mul_const (2 * (‖J‖ * ‖(g : C₀(S, ℝ))‖))
    rw [sub_self, abs_zero, zero_mul] at h1
    exact h1.eventually_lt_const (by positivity)
  filter_upwards [hq, hc, eventually_average_orbit hT hR1 H g u (show 0 < ε / 4 by positivity),
    eventually_average_orbit hT hR1 H A u (show 0 < ε / 4 by positivity)] with n hqn hcn h1n h2n s hs
  have h1 := h1n s hs
  have h2 := h2n s hs
  have hpos : (0 : ℝ) < h n := NNReal.coe_pos.2 (hp n)
  set c : ℝ := (h n : ℝ)⁻¹ * (Real.exp (h n) - 1) with hcdef
  set q : C₀(S, ℝ) := (h n : ℝ)⁻¹ • (T (h n) g - g) with hqdef
  have hq' : T (s + h n) g = T s g + (h n : ℝ) • T s q := by
    rw [hqdef, map_smul, smul_inv_smul₀ hpos.ne', map_sub, hT.add, ContinuousLinearMap.comp_apply]
    abel
  have hc' : Real.exp (h n) - 1 = (h n : ℝ) * c := by
    rw [hcdef, mul_inv_cancel_left₀ hpos.ne']
  -- The limit of the normalized error is zero.
  have hlim : fellerResolvent T 1 (T s A) = fellerResolvent T 1 (T s g) - T s g := by
    have h3 : ∀ x, fellerResolvent T 1 (T s x) = T s (fellerResolvent T 1 x) := fun x ↦
      (DFunLike.congr_fun (Internal.Feller.semigroup_comp_resolvent hT one_pos s) x).symm
    have h4 := resolvent_sub_generator hT g
    rw [map_sub] at h4
    rw [h3, h3, ← map_sub, sub_eq_iff_eq_add'.1 h4, add_sub_cancel_right]
  have hsplit : U n (R n (J (T s g))) - R n (J (T (s + h n) g)) = (h n : ℝ) • ((c - 1) • (R n (J (T s g)) - J (T s g)) +
      (R n (J (T s g)) - J (fellerResolvent T 1 (T s g))) - (R n (J (T s A)) - J (fellerResolvent T 1 (T s A))) -
        R n (J (T s (q - A)))) := by
    rw [eq_add_of_sub_eq (hRe n (J (T s g))), hc', hq', hlim]
    simp only [map_add, map_sub, map_smul]
    module
  rw [hsplit, norm_smul, Real.norm_of_nonneg hpos.le]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have hg : ‖J (T s g)‖ ≤ ‖J‖ * ‖(g : C₀(S, ℝ))‖ :=
    (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le hT _ s) (norm_nonneg _))
  have e1 : ‖(c - 1) • (R n (J (T s g)) - J (T s g))‖ ≤ |c - 1| * (2 * (‖J‖ * ‖(g : C₀(S, ℝ))‖)) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    linarith [norm_sub_le (R n (J (T s g))) (J (T s g)), norm_apply_le (hR1 n) (J (T s g))]
  have e2 : ‖R n (J (T s (q - A)))‖ ≤ ‖J‖ * ‖q - A‖ :=
    (norm_apply_le (hR1 n) _).trans
      ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le hT _ s) (norm_nonneg _)))
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  linarith

/-- Uniform convergence on bounded time sets, for the resolvent of a vector in the domain of the
generator. -/
private lemma tendstoUniformlyOn_resolvent (hT : IsFellerSemigroup T) (hU : ∀ n, ‖U n‖ ≤ 1) (hp : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0)) (hR1 : ∀ n, ‖R n‖ ≤ 1)
    (hRe : ∀ n b, U n (R n b) - R n b = (Real.exp (h n) - 1) • (R n b - b))
    (H : ∀ f, Tendsto (fun n ↦ R n (J f)) atTop (𝓝 (J (fellerResolvent T 1 f)))) (g : (semigroupGenerator T).domain) (u : ℝ≥0) :
    TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) (J (fellerResolvent T 1 g))) (fun t ↦ J (T t (fellerResolvent T 1 g)))
      atTop (Set.Iic u) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  have hδ : 0 < ε / (4 * ((u : ℝ) + 1)) := by positivity
  -- Continuity of the orbit at time zero controls the rounding of the time.
  have hcont : ∀ᶠ r in 𝓝 (0 : ℝ≥0), ‖J‖ * ‖T r g - g‖ < ε / 4 := by
    have h1 := ((((continuous_and_sub_eq_integral hT).1 (g : C₀(S, ℝ))).tendsto 0).sub_const (g : C₀(S, ℝ))).norm.const_mul ‖J‖
    rw [hT.zero, ContinuousLinearMap.id_apply, sub_self, norm_zero, mul_zero] at h1
    exact h1.eventually_lt_const hε4
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hcont
  filter_upwards [eventually_step_error hT hp hh hR1 hRe H g u hδ, eventually_average_orbit hT hR1 H g u hε4,
    Metric.tendsto_nhds.1 hh ρ hρ] with n hstep havg hhn t ht
  have hpn := hp n
  set k := ⌊t / h n⌋₊ with hk
  have hkt : (k : ℝ≥0) * h n ≤ t := (le_div_iff₀ hpn).1 (Nat.floor_le zero_le)
  have hku : (k : ℝ≥0) * h n ≤ u := hkt.trans ht
  have htk : t < (k + 1 : ℝ≥0) * h n := (div_lt_iff₀ hpn).1 (Nat.lt_floor_add_one _)
  -- The rounding error.
  have e4 : ‖J (fellerResolvent T 1 (T (k * h n) g - T t g))‖ < ε / 4 := by
    have hr : t - k * h n < h n := by
      rw [tsub_lt_iff_left hkt]
      calc t < (k + 1 : ℝ≥0) * h n := htk
        _ = k * h n + h n := by ring
    have h1 : ‖J‖ * ‖T (t - k * h n) g - g‖ < ε / 4 := by
      refine hball (lt_of_le_of_lt ?_ hhn)
      rw [NNReal.dist_eq, NNReal.dist_eq]
      simpa using hr.le
    have h2 : T (k * h n) g - T t g = T (k * h n) (g - T (t - k * h n) g) := by
      rw [map_sub, ← ContinuousLinearMap.comp_apply, ← hT.add, add_tsub_cancel_of_le hkt]
    have h3 : ‖T (k * h n) g - T t g‖ ≤ ‖T (t - k * h n) g - g‖ := by
      rw [h2, norm_sub_rev (T (t - k * h n) g)]
      exact Internal.Feller.norm_semigroup_le hT _ _
    exact ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_apply_le (norm_resolvent_le hT) _).trans h3)
      (norm_nonneg _))).trans_lt h1
  -- The accumulated one-step errors.
  have e2 : ‖(U n ^ k) (R n (J g)) - R n (J (T (k * h n) g))‖ ≤ ε / 4 := by
    have h1 := norm_pow_sub_le (hU n) (fun i : ℕ ↦ R n (J (T (i * h n) g))) (δ := h n * (ε / (4 * ((u : ℝ) + 1)))) k fun i hi ↦ by
      have hi' : (i : ℝ≥0) * h n ≤ u := le_trans (by gcongr) hku
      have h2 := hstep _ hi'
      have h3 : ((i + 1 : ℕ) : ℝ≥0) * h n = i * h n + h n := by
        push_cast
        ring
      rw [h3]
      exact h2
    simp only [Nat.cast_zero, zero_mul, hT.zero, ContinuousLinearMap.id_apply] at h1
    refine h1.trans ?_
    have hku' : (k : ℝ) * h n ≤ u := by exact_mod_cast hku
    calc (k : ℝ) * (h n * (ε / (4 * ((u : ℝ) + 1)))) = (k * h n) * (ε / (4 * ((u : ℝ) + 1))) := by ring
      _ ≤ ((u : ℝ) + 1) * (ε / (4 * ((u : ℝ) + 1))) := by gcongr; linarith
      _ = ε / 4 := by field_simp
  have e1 : ‖(U n ^ k) (R n (J g) - J (fellerResolvent T 1 g))‖ < ε / 4 := by
    have h1 := havg 0 zero_le
    rw [hT.zero, ContinuousLinearMap.id_apply] at h1
    exact (norm_pow_apply_le (hU n) k _).trans_lt h1
  have e3 := havg _ hku
  have hcomm : T t (fellerResolvent T 1 g) = fellerResolvent T 1 (T t g) :=
    DFunLike.congr_fun (Internal.Feller.semigroup_comp_resolvent hT one_pos t) (g : C₀(S, ℝ))
  have hsplit : (U n ^ k) (J (fellerResolvent T 1 g)) - J (T t (fellerResolvent T 1 g)) =
      ((U n ^ k) (R n (J g)) - R n (J (T (k * h n) g))) + (R n (J (T (k * h n) g)) - J (fellerResolvent T 1 (T (k * h n) g))) +
        J (fellerResolvent T 1 (T (k * h n) g - T t g)) - (U n ^ k) (R n (J g) - J (fellerResolvent T 1 g)) := by
    rw [hcomm]
    simp only [map_sub]
    abel
  rw [dist_comm, dist_eq_norm, hsplit]
  refine (norm_sub_le _ _).trans_lt ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans_lt ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans_lt ?_
  linarith

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Uniform convergence on bounded time sets extends from a dense set to all vectors. -/
private lemma tendstoUniformlyOn_of_dense (hT : IsFellerSemigroup T) (hU : ∀ n, ‖U n‖ ≤ 1) {G : Set C₀(S, ℝ)} (hG : Dense G) (u : ℝ≥0)
    (H : ∀ f ∈ G, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) (J f)) (fun t ↦ J (T t f)) atTop (Set.Iic u)) (f : C₀(S, ℝ)) :
    TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) (J f)) (fun t ↦ J (T t f)) atTop (Set.Iic u) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨g, hgG, hfg⟩ := hG.exists_dist_lt f (show 0 < ε / (3 * (‖J‖ + 1)) by positivity)
  rw [dist_eq_norm] at hfg
  have hb : ‖J‖ * ‖f - g‖ ≤ ε / 3 := by
    calc ‖J‖ * ‖f - g‖ ≤ (‖J‖ + 1) * (ε / (3 * (‖J‖ + 1))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (H g hgG) (ε / 3) (by positivity)] with n hn t ht
  have h1 := hn t ht
  rw [dist_eq_norm] at h1 ⊢
  have h2 := (J.le_opNorm (T t (f - g))).trans
    ((mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le hT (f - g) t) (norm_nonneg J)).trans hb)
  have h3 := (norm_pow_apply_le (hU n) ⌊t / h n⌋₊ (J (f - g))).trans ((J.le_opNorm _).trans hb)
  have hsplit : J (T t f) - (U n ^ ⌊t / h n⌋₊) (J f) = J (T t (f - g)) + (J (T t g) - (U n ^ ⌊t / h n⌋₊) (J g)) -
      (U n ^ ⌊t / h n⌋₊) (J (f - g)) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  linarith [norm_sub_le (J (T t (f - g)) + (J (T t g) - (U n ^ ⌊t / h n⌋₊) (J g))) ((U n ^ ⌊t / h n⌋₊) (J (f - g))),
    norm_add_le (J (T t (f - g))) (J (T t g) - (U n ^ ⌊t / h n⌋₊) (J g))]

/-- The resolvents of the vectors in the domain of the generator are dense. -/
private lemma dense_resolvent_image (hT : IsFellerSemigroup T) :
    Dense (fellerResolvent T 1 '' ((semigroupGenerator T).domain : Set C₀(S, ℝ))) := by
  have h1 : Dense (Set.range (fellerResolvent T 1)) := (range_fellerResolvent_eq_and_dense hT).2 1 one_pos
  rw [((existsUnique_operator_inverse_resolvent hT).2 1 one_pos).1]
  exact DenseRange.dense_image h1 (fellerResolvent T 1).continuous h1

end Feller

/-- Approximation of a Feller semigroup by powers of contractions. Let `T` be a Feller semigroup
with generator `A`, let `D` be a core for `A`, let `J` be a bounded operator from `C₀(S)` to a
Banach space `B`, let `U_n` be contractions of `B`, and let `h_n > 0` tend to `0`. Equivalent are:
for every `f ∈ D` there are `g_n → J f` in `B` with `h_n⁻¹ (U_n g_n - g_n) → J A f`; for every
`t > 0` and `f ∈ C₀(S)`, `U_n ^ [t / h_n] J f → J T_t f`; for every `f ∈ C₀(S)` the last convergence
is uniform for `t` in bounded sets. -/
theorem tfae_approximatedOn {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T) {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (J : C₀(S, ℝ) →L[ℝ] B) {U : ℕ → B →L[ℝ] B} (hU : ∀ n, ‖U n‖ ≤ 1) {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (hh : Tendsto h atTop (𝓝 0)) {D : Submodule ℝ C₀(S, ℝ)} (hd : (semigroupGenerator T).HasCore D) :
    [∀ f : (semigroupGenerator T).domain, (f : C₀(S, ℝ)) ∈ D → ∃ g : ℕ → B, Tendsto g atTop (𝓝 (J f)) ∧
        Tendsto (fun n ↦ (h n : ℝ)⁻¹ • (U n (g n) - g n)) atTop (𝓝 (J (semigroupGenerator T f))),
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ (U n ^ ⌊t / h n⌋₊) (J f)) atTop (𝓝 (J (T t f))),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ (U n ^ ⌊t / h n⌋₊) (J f)) (fun t ↦ J (T t f)) atTop (Set.Iic u)].TFAE := by
  choose R hR1 hRi hRc hRe using fun n ↦ MeshAverage.exists_discounted_average (U n) (hU n) (hp n)
  tfae_have 1 → 3 := fun H f u ↦ by
    have hav := tendsto_average_of_core hT hp hh hd hR1 hRc hRe H
    refine tendstoUniformlyOn_of_dense hT hU (dense_resolvent_image hT) u ?_ f
    rintro - ⟨g, hg, rfl⟩
    exact tendstoUniformlyOn_resolvent hT hU hp hh hR1 hRe hav ⟨g, hg⟩ u
  tfae_have 3 → 2 := fun H t _ f ↦ (H f t).tendsto_at (Set.mem_Iic.2 le_rfl)
  tfae_have 2 → 1 := fun H f _ ↦ by
    have hav := tendsto_average hT hU hRi H ((f : C₀(S, ℝ)) - semigroupGenerator T f)
    rw [resolvent_sub_generator hT f] at hav
    refine ⟨fun n ↦ R n (J ((f : C₀(S, ℝ)) - semigroupGenerator T f)), hav, ?_⟩
    have h1 := (tendsto_quotient_exp hp hh).smul (hav.sub_const (J ((f : C₀(S, ℝ)) - semigroupGenerator T f)))
    rw [one_smul, ← map_sub, sub_sub_cancel] at h1
    simpa only [hRe, smul_smul] using h1
  tfae_finish

end Kallenberg.Internal.FunctionalConvergence.MeshFlow
