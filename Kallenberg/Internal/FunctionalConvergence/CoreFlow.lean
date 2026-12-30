/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Feller.Core
public import Kallenberg.Feller.Generator
public import Kallenberg.Feller.Perturbation
public import Kallenberg.Feller.Yosida
public import Kallenberg.Internal.Feller.DynkinFormula
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Core approximation and uniform semigroup convergence

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.FunctionalConvergence.CoreFlow

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {D : Submodule ℝ C₀(S, ℝ)}

/-- The Yosida approximation at `λ > 0`, applied to `f`, has norm at most `2 * λ * ‖f‖`. -/
private lemma norm_yosidaApprox_apply_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) :
    ‖yosidaApprox T lam f‖ ≤ 2 * lam * ‖f‖ := by
  have h1 : ‖(lam • fellerResolvent T lam) f‖ ≤ 1 * ‖f‖ :=
    (lam • fellerResolvent T lam).le_of_opNorm_le ((smul_fellerResolvent_injective_contraction_tendsto hT).1 lam hlam).2.1 f
  have h2 : yosidaApprox T lam f = lam • ((lam • fellerResolvent T lam) f - f) := rfl
  rw [h2, norm_smul, Real.norm_of_nonneg hlam.le]
  have h3 := norm_sub_le ((lam • fellerResolvent T lam) f) f
  nlinarith

/-- A core of the generator of a Feller semigroup is dense. -/
private lemma dense_of_hasCore (hT : IsFellerSemigroup T) (hd : (semigroupGenerator T).HasCore D) :
    Dense (D : Set C₀(S, ℝ)) := by
  have hseq := ((hasCore_tfae (isClosed_semigroupGenerator hT) hd.le_domain).out 1 3 rfl rfl).1 hd
  have hsub : ((semigroupGenerator T).domain : Set C₀(S, ℝ)) ⊆ closure (D : Set C₀(S, ℝ)) := by
    intro f hf
    obtain ⟨v, hv, -⟩ := hseq ⟨f, hf⟩
    exact mem_closure_of_tendsto hv (Eventually.of_forall fun n ↦ (v n).2)
  exact dense_closure.1 ((Internal.Feller.dense_domain_semigroupGenerator hT).mono hsub)

/-- Strong convergence of the semigroups at positive times gives strong convergence of the
resolvents. -/
private lemma tendsto_resolvent (hT : IsFellerSemigroup T) (hn : ∀ n, IsFellerSemigroup (Tn n))
    (h : ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f))) (g : C₀(S, ℝ)) :
    Tendsto (fun n ↦ fellerResolvent (Tn n) 1 g) atTop (𝓝 (fellerResolvent T 1 g)) := by
  simp_rw [fun n ↦ (fellerResolvent_eq_integral (hn n) one_pos g).2, (fellerResolvent_eq_integral hT one_pos g).2]
  refine tendsto_integral_of_dominated_convergence (fun t : ℝ≥0 ↦ Real.exp (-1 * t) * ‖g‖)
    (fun n ↦ (fellerResolvent_eq_integral (hn n) one_pos g).1.aestronglyMeasurable)
    ((Internal.Feller.integrable_exp_weight one_pos).mul_const _) (fun n ↦ ae_of_all _ fun t ↦ ?_) (ae_of_all _ fun t ↦ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le (hn n) g t) (Real.exp_pos _).le
  · refine Tendsto.const_smul ?_ _
    rcases eq_or_ne t 0 with rfl | ht
    · simp_rw [fun n ↦ (hn n).zero, hT.zero]
      exact tendsto_const_nhds
    · exact h t (pos_iff_ne_zero.2 ht) g

/-- Strong convergence of the semigroups at positive times gives the approximation of the generator.
-/
private lemma approximatedOn_of_tendsto (hT : IsFellerSemigroup T) (hn : ∀ n, IsFellerSemigroup (Tn n))
    (h : ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f))) :
    LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D := by
  intro f _
  set g : C₀(S, ℝ) := (1 : ℝ) • (f : C₀(S, ℝ)) - semigroupGenerator T f with hg
  have hR : fellerResolvent T 1 g = f := (((existsUnique_operator_inverse_resolvent hT).2 1 one_pos).2 f g).2 rfl
  have hlim := tendsto_resolvent hT hn h g
  rw [hR] at hlim
  have hmem : ∀ n, fellerResolvent (Tn n) 1 g ∈ (semigroupGenerator (Tn n)).domain := fun n ↦ by
    have h1 := ((existsUnique_operator_inverse_resolvent (hn n)).2 1 one_pos).1
    rw [← SetLike.mem_coe, h1]
    exact ⟨g, rfl⟩
  have hval : ∀ n, semigroupGenerator (Tn n) ⟨_, hmem n⟩ = fellerResolvent (Tn n) 1 g - g := fun n ↦ by
    have h1 := (((existsUnique_operator_inverse_resolvent (hn n)).2 1 one_pos).2 ⟨_, hmem n⟩ g).1 rfl
    rw [one_smul] at h1
    exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 h1).symm
  refine ⟨fun n ↦ ⟨_, hmem n⟩, hlim, ?_⟩
  simp_rw [hval]
  have h2 : semigroupGenerator T f = (f : C₀(S, ℝ)) - g := by
    rw [hg, one_smul]
    abel
  rw [h2]
  exact hlim.sub_const g

/-- Comparison of two Yosida semigroups up to time `u`, by the integral of the difference of their
generators along an orbit. -/
private lemma norm_yosidaSemigroup_sub_le_integral {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hT' : IsFellerSemigroup T') {lam : ℝ} (hlam : 0 < lam) (f : C₀(S, ℝ)) {t a : ℝ≥0} (hta : t ≤ a) :
    ‖yosidaSemigroup T lam t f - yosidaSemigroup T' lam t f‖ ≤
      ∫ s in Set.Iic a, ‖yosidaApprox T lam (yosidaSemigroup T lam s f) - yosidaApprox T' lam (yosidaSemigroup T lam s f)‖
        ∂lebesgueNNReal := by
  obtain ⟨hY, hgen⟩ := isFellerSemigroup_yosidaSemigroup hT hlam
  obtain ⟨hY', hgen'⟩ := isFellerSemigroup_yosidaSemigroup hT' hlam
  have hf : f ∈ (semigroupGenerator (yosidaSemigroup T lam)).domain := by
    rw [hgen]
    exact Submodule.mem_top
  obtain ⟨hdom, -, hle⟩ := norm_sub_le_integral_norm_generator_sub hY hY' hgen' ⟨f, hf⟩
  have hval : ∀ s, semigroupGenerator (yosidaSemigroup T lam) ⟨yosidaSemigroup T lam s f, hdom s⟩ =
      yosidaApprox T lam (yosidaSemigroup T lam s f) := fun s ↦
    (LinearPMap.ext_iff.mp hgen).2 (hf := hdom s) (hg := hgen ▸ hdom s)
  have hle' := hle t
  simp only [hval] at hle'
  refine hle'.trans (setIntegral_mono_set ?_ (ae_of_all _ fun s ↦ norm_nonneg _) (Set.Iic_subset_Iic.2 hta).eventuallyLE)
  have hc : Continuous fun s ↦ yosidaSemigroup T lam s f := (continuous_and_sub_eq_integral hY).1 f
  refine Measure.integrableOn_of_bounded (M := 4 * lam * ‖f‖) (Internal.Feller.lebesgueNNReal_Iic_lt_top a).ne
    (by fun_prop) (ae_of_all _ fun s ↦ ?_)
  rw [norm_norm]
  have h1 := norm_yosidaApprox_apply_le hT hlam (yosidaSemigroup T lam s f)
  have h2 := norm_yosidaApprox_apply_le hT' hlam (yosidaSemigroup T lam s f)
  have h3 := mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le hY f s) (by positivity : 0 ≤ 2 * lam)
  linarith [norm_sub_le (yosidaApprox T lam (yosidaSemigroup T lam s f)) (yosidaApprox T' lam (yosidaSemigroup T lam s f))]

/-- The integral of the difference of the Yosida approximations along an orbit vanishes in the
limit. -/
private lemma tendsto_integral_yosidaApprox_sub (hT : IsFellerSemigroup T) (hn : ∀ n, IsFellerSemigroup (Tn n))
    (hd : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D) {lam : ℝ} (hlam : 0 < lam)
    (f : C₀(S, ℝ)) (a : ℝ≥0) :
    Tendsto (fun n ↦ ∫ s in Set.Iic a, ‖yosidaApprox T lam (yosidaSemigroup T lam s f) -
      yosidaApprox (Tn n) lam (yosidaSemigroup T lam s f)‖ ∂lebesgueNNReal) atTop (𝓝 0) := by
  have hY := (isFellerSemigroup_yosidaSemigroup hT hlam).1
  have hc : Continuous fun s ↦ yosidaSemigroup T lam s f := (continuous_and_sub_eq_integral hY).1 f
  have hzero : (0 : ℝ) = ∫ _ in Set.Iic a, (0 : ℝ) ∂lebesgueNNReal := by simp
  rw [hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * lam * ‖f‖) (fun n ↦ by fun_prop)
    (integrableOn_const (Internal.Feller.lebesgueNNReal_Iic_lt_top a).ne) (fun n ↦ ae_of_all _ fun s ↦ ?_) (ae_of_all _ fun s ↦ ?_)
  · rw [norm_norm]
    have h1 := norm_yosidaApprox_apply_le hT hlam (yosidaSemigroup T lam s f)
    have h2 := norm_yosidaApprox_apply_le (hn n) hlam (yosidaSemigroup T lam s f)
    have h3 := mul_le_mul_of_nonneg_left (Internal.Feller.norm_semigroup_le hY f s) (by positivity : 0 ≤ 2 * lam)
    linarith [norm_sub_le (yosidaApprox T lam (yosidaSemigroup T lam s f))
      (yosidaApprox (Tn n) lam (yosidaSemigroup T lam s f))]
  · have h1 := (tendsto_yosidaApprox_of_approximatedOn hT hn hd h hlam (yosidaSemigroup T lam s f)).const_sub
      (yosidaApprox T lam (yosidaSemigroup T lam s f))
    rw [sub_self] at h1
    simpa using h1.norm

/-- Uniform convergence on bounded time sets, for a vector in the core. -/
private lemma tendstoUniformlyOn_of_mem_core (hT : IsFellerSemigroup T) (hn : ∀ n, IsFellerSemigroup (Tn n))
    (hd : (semigroupGenerator T).HasCore D)
    (h : LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D)
    (f : (semigroupGenerator T).domain) (hf : (f : C₀(S, ℝ)) ∈ D) (a : ℝ≥0) :
    TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic a) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨v, hv, hAv⟩ := h f hf
  -- First choose the rate of the Yosida approximation.
  have hsmall : Tendsto (fun lam : ℝ ↦ 2 * ((a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖)) atTop (𝓝 0) := by
    have h1 := (tendsto_yosidaApprox hT f).sub_const (semigroupGenerator T f)
    rw [sub_self] at h1
    simpa using (h1.norm.const_mul (a : ℝ)).const_mul 2
  obtain ⟨lam, hlamε, hlam⟩ := ((hsmall.eventually_lt_const hε).and (eventually_gt_atTop (0 : ℝ))).exists
  -- The Yosida approximations at the moving vectors converge.
  have hmove : Tendsto (fun n ↦ yosidaApprox (Tn n) lam (v n)) atTop (𝓝 (yosidaApprox T lam f)) := by
    have h1 : Tendsto (fun n ↦ yosidaApprox (Tn n) lam ((v n : C₀(S, ℝ)) - f)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n ↦ 2 * lam * ‖(v n : C₀(S, ℝ)) - f‖) atTop (𝓝 0) := by
        have h3 := hv.sub_const (f : C₀(S, ℝ))
        rw [sub_self] at h3
        simpa using h3.norm.const_mul (2 * lam)
      exact squeeze_zero_norm (fun n ↦ norm_yosidaApprox_apply_le (hn n) hlam _) h2
    have h4 := h1.add (tendsto_yosidaApprox_of_approximatedOn hT hn hd h hlam (f : C₀(S, ℝ)))
    simpa only [map_sub, sub_add_cancel, zero_add] using h4
  let I : ℕ → ℝ := fun n ↦ ∫ s in Set.Iic a, ‖yosidaApprox T lam (yosidaSemigroup T lam s f) -
      yosidaApprox (Tn n) lam (yosidaSemigroup T lam s f)‖ ∂lebesgueNNReal
  let bd : ℕ → ℝ := fun n ↦ 2 * ‖(v n : C₀(S, ℝ)) - f‖ +
    (a : ℝ) * ‖yosidaApprox (Tn n) lam (v n) - semigroupGenerator (Tn n) (v n)‖ + I n +
      (a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖
  have hbd : Tendsto bd atTop (𝓝 (2 * ((a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖))) := by
    have h1 := (hv.sub_const (f : C₀(S, ℝ))).norm.const_mul 2
    have h2 := (hmove.sub hAv).norm.const_mul (a : ℝ)
    have h3 := ((h1.add h2).add (tendsto_integral_yosidaApprox_sub hT hn hd h hlam (f : C₀(S, ℝ)) a)).add_const
      ((a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖)
    convert h3 using 2
    rw [sub_self, norm_zero]
    ring
  filter_upwards [hbd.eventually_lt_const hlamε] with n hlt t ht
  refine lt_of_le_of_lt ?_ hlt
  have hta : (t : ℝ) ≤ a := NNReal.coe_le_coe.2 ht
  have hYn := (isFellerSemigroup_yosidaSemigroup (hn n) hlam).1
  have e1 : ‖Tn n t ((v n : C₀(S, ℝ)) - f)‖ ≤ ‖(v n : C₀(S, ℝ)) - f‖ := Internal.Feller.norm_semigroup_le (hn n) _ t
  have e2 : ‖yosidaSemigroup (Tn n) lam t (v n) - Tn n t (v n)‖ ≤
      (a : ℝ) * ‖yosidaApprox (Tn n) lam (v n) - semigroupGenerator (Tn n) (v n)‖ :=
    (norm_yosidaSemigroup_sub_le (hn n) hlam t (v n)).trans (mul_le_mul_of_nonneg_right hta (norm_nonneg _))
  have e3 : ‖yosidaSemigroup (Tn n) lam t ((v n : C₀(S, ℝ)) - f)‖ ≤ ‖(v n : C₀(S, ℝ)) - f‖ :=
    Internal.Feller.norm_semigroup_le hYn _ t
  have e4 : ‖yosidaSemigroup T lam t f - yosidaSemigroup (Tn n) lam t f‖ ≤ I n :=
    norm_yosidaSemigroup_sub_le_integral hT (hn n) hlam (f : C₀(S, ℝ)) ht
  have e5 : ‖yosidaSemigroup T lam t f - T t f‖ ≤ (a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖ :=
    (norm_yosidaSemigroup_sub_le hT hlam t f).trans (mul_le_mul_of_nonneg_right hta (norm_nonneg _))
  have hsplit : T t f - Tn n t f = Tn n t ((v n : C₀(S, ℝ)) - f) +
      (yosidaSemigroup (Tn n) lam t (v n) - Tn n t (v n)) - yosidaSemigroup (Tn n) lam t ((v n : C₀(S, ℝ)) - f) +
        (yosidaSemigroup T lam t f - yosidaSemigroup (Tn n) lam t f) - (yosidaSemigroup T lam t f - T t f) := by
    simp only [map_sub]
    abel
  rw [dist_eq_norm, hsplit]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
  change _ ≤ 2 * ‖(v n : C₀(S, ℝ)) - f‖ +
    (a : ℝ) * ‖yosidaApprox (Tn n) lam (v n) - semigroupGenerator (Tn n) (v n)‖ + I n +
      (a : ℝ) * ‖yosidaApprox T lam f - semigroupGenerator T f‖
  linarith

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Uniform convergence on bounded time sets extends from a dense set to all vectors, since the
semigroups are contractions. -/
private lemma tendstoUniformlyOn_of_dense (hT : IsFellerSemigroup T) (hn : ∀ n, IsFellerSemigroup (Tn n))
    (hD : Dense (D : Set C₀(S, ℝ))) (a : ℝ≥0)
    (h : ∀ f ∈ D, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic a)) (f : C₀(S, ℝ)) :
    TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic a) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨g, hgD, hfg⟩ := hD.exists_dist_lt f (show 0 < ε / 4 by positivity)
  rw [dist_eq_norm] at hfg
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h g hgD) (ε / 2) (by positivity)] with n hlt t ht
  have h1 := hlt t ht
  rw [dist_eq_norm] at h1 ⊢
  have h2 := Internal.Feller.norm_semigroup_le hT (f - g) t
  have h3 := Internal.Feller.norm_semigroup_le (hn n) (f - g) t
  have hsplit : T t f - Tn n t f = T t (f - g) + (T t g - Tn n t g) - Tn n t (f - g) := by
    simp only [map_sub]
    abel
  rw [hsplit]
  linarith [norm_sub_le (T t (f - g) + (T t g - Tn n t g)) (Tn n t (f - g)), norm_add_le (T t (f - g)) (T t g - Tn n t g)]

/-- [kallenberg2021], Theorem 17.25, equivalence of (i), (ii) and (iii): let `T` and `T_n` be Feller
semigroups with generators `A` and `A_n`, and let `D` be a core for `A`. Equivalent are: every
`f ∈ D` is a limit of `f_n` in the domains of `A_n` with `A_n f_n → A f`; for every `t > 0`,
`T_{n,t} → T_t` strongly; for every `f ∈ C₀(S)`, `T_{n,t} f → T_t f` in norm, uniformly for `t` in
bounded sets. -/
theorem tfae_approximatedOn {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T) {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hn : ∀ n, IsFellerSemigroup (Tn n)) {D : Submodule ℝ C₀(S, ℝ)} (hd : (semigroupGenerator T).HasCore D) :
    [LinearPMap.ApproximatedOn (fun n ↦ semigroupGenerator (Tn n)) (semigroupGenerator T) D,
      ∀ t, 0 < t → ∀ f, Tendsto (fun n ↦ Tn n t f) atTop (𝓝 (T t f)),
      ∀ f u, TendstoUniformlyOn (fun n t ↦ Tn n t f) (fun t ↦ T t f) atTop (Set.Iic u)].TFAE := by
  tfae_have 1 → 3 := fun h f a ↦ tendstoUniformlyOn_of_dense hT hn (dense_of_hasCore hT hd) a
    (fun g hg ↦ tendstoUniformlyOn_of_mem_core hT hn hd h ⟨g, hd.le_domain hg⟩ hg a) f
  tfae_have 3 → 2 := fun h t _ f ↦ (h f t).tendsto_at (Set.mem_Iic.2 le_rfl)
  tfae_have 2 → 1 := approximatedOn_of_tendsto hT hn
  tfae_finish

end Kallenberg.Internal.FunctionalConvergence.CoreFlow
