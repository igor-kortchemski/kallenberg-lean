/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.YosidaSemigroup
public import Kallenberg.Internal.Feller.SemigroupUniqueness
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations

/-! # Auxiliary results ([kallenberg2021], 17.7: convergence of the Yosida approximation)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Yosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- The generator of the Yosida semigroup on its whole domain is the Yosida approximation. -/
private lemma yosidaSemigroup_generator_apply (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (x : C₀(S, ℝ)) (hx : x ∈ (semigroupGenerator (yosidaSemigroup T lam)).domain) :
    semigroupGenerator (yosidaSemigroup T lam) ⟨x, hx⟩ = yosidaApprox T lam x := by
  have hgen := (isFellerSemigroup_yosidaSemigroup hT hlam).2
  refine ((LinearPMap.ext_iff.mp hgen).2 (hf := hx) (hg := hgen ▸ hx)).trans ?_
  exact LinearMap.toPMap_apply (yosidaApprox T lam : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)) ⊤ _

/-- The Yosida approximation commutes with every semigroup operator. -/
private lemma yosidaApprox_comp_semigroup (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    (s : ℝ≥0) (f : C₀(S, ℝ)) :
    yosidaApprox T lam (T s f) = T s (yosidaApprox T lam f) := by
  have hcomm : T s (fellerResolvent T lam f) = fellerResolvent T lam (T s f) := by
    have h := congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L f)
      (semigroup_comp_resolvent hT hlam s)
    simpa only [ContinuousLinearMap.comp_apply] using h
  simp only [yosidaApprox, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_smul, map_sub]
  rw [hcomm]

/-- [kallenberg2021], Lemma 17.7 (i): `‖T_t^λ f - T_t f‖ ≤ t ‖A^λ f - A f‖` for `f ∈ 𝒟` and `λ > 0`.
The book takes `t > 0`; for `t = 0` both sides are `0`. -/
theorem norm_yosidaSemigroup_sub_le (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) (t : ℝ≥0)
    (f : (semigroupGenerator T).domain) :
    ‖yosidaSemigroup T lam t f - T t f‖ ≤ t * ‖yosidaApprox T lam f - semigroupGenerator T f‖ := by
  let T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := yosidaSemigroup T lam
  have hT' : IsFellerSemigroup T' := (isFellerSemigroup_yosidaSemigroup hT hlam).1
  have hgen : semigroupGenerator T' =
      (yosidaApprox T lam : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ :=
    (isFellerSemigroup_yosidaSemigroup hT hlam).2
  have hf : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain := by
    intro s _
    rw [hgen]
    exact Submodule.mem_top
  have hC : ∀ s : ℝ≥0, ∀ hs : s ≤ t,
      ‖semigroupGenerator T ⟨T s f, (semigroupGenerator_comm hT s f).choose⟩ -
        semigroupGenerator T' ⟨T s f, hf s hs⟩‖ ≤
          ‖yosidaApprox T lam f - semigroupGenerator T f‖ := by
    intro s hs
    have h1 : semigroupGenerator T ⟨T s f, (semigroupGenerator_comm hT s f).choose⟩ =
        T s (semigroupGenerator T f) := (semigroupGenerator_comm hT s f).choose_spec
    have h2 : semigroupGenerator T' ⟨T s f, hf s hs⟩ = yosidaApprox T lam (T s f) :=
      yosidaSemigroup_generator_apply hT hlam (T s f) (hf s hs)
    rw [h1, h2, yosidaApprox_comp_semigroup hT hlam s f, ← map_sub]
    calc
      ‖T s (semigroupGenerator T f - yosidaApprox T lam f)‖ ≤
          ‖semigroupGenerator T f - yosidaApprox T lam f‖ := norm_semigroup_le hT _ s
      _ = ‖yosidaApprox T lam f - semigroupGenerator T f‖ := norm_sub_rev _ _
  have hbound := norm_apply_sub_apply_le_of_forall_le hT hT' f t hf
    ‖yosidaApprox T lam f - semigroupGenerator T f‖ hC
  calc
    ‖yosidaSemigroup T lam t f - T t f‖ = ‖T t f - T' t f‖ :=
      (norm_sub_rev (T t f) (T' t f)).symm
    _ ≤ ‖yosidaApprox T lam f - semigroupGenerator T f‖ * (t : ℝ) := hbound
    _ = t * ‖yosidaApprox T lam f - semigroupGenerator T f‖ := mul_comm _ _

/-- [kallenberg2021], Lemma 17.7 (ii): `A^λ f → A f` in norm as `λ → ∞`, for `f ∈ 𝒟`. -/
theorem tendsto_yosidaApprox (hT : IsFellerSemigroup T) (f : (semigroupGenerator T).domain) :
    Tendsto (fun lam ↦ yosidaApprox T lam f) atTop (𝓝 (semigroupGenerator T f)) := by
  have h := (smul_fellerResolvent_injective_contraction_tendsto hT).2 (semigroupGenerator T f)
  refine Tendsto.congr' ?_ h
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact ((yosidaApprox_eq_generator_resolvent hT hlam).2 f).symm

/-- Uniform convergence of the Yosida semigroups on bounded time sets, for a vector in the
generator domain. -/
private lemma tendstoUniformlyOn_yosidaSemigroup_domain (hT : IsFellerSemigroup T)
    (g : (semigroupGenerator T).domain) (a : ℝ≥0) :
    TendstoUniformlyOn (fun (lam : ℝ) t ↦ yosidaSemigroup T lam t g) (fun t ↦ T t g) atTop
      (Set.Iic a) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hdiff : Tendsto (fun lam : ℝ ↦ yosidaApprox T lam g - semigroupGenerator T g) atTop
      (𝓝 0) := by
    simpa using (tendsto_yosidaApprox hT g).sub_const (semigroupGenerator T g)
  have hsmall : ∀ᶠ lam in atTop,
      (a : ℝ) * ‖yosidaApprox T lam g - semigroupGenerator T g‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.1 hdiff (ε / ((a : ℝ) + 1)) (by positivity)] with lam hlam
    have hnorm_lt : ‖yosidaApprox T lam g - semigroupGenerator T g‖ < ε / ((a : ℝ) + 1) := by
      simpa [dist_eq_norm] using hlam
    calc
      (a : ℝ) * ‖yosidaApprox T lam g - semigroupGenerator T g‖ ≤
          (a : ℝ) * (ε / ((a : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hnorm_lt.le a.coe_nonneg
      _ < ((a : ℝ) + 1) * (ε / ((a : ℝ) + 1)) := by
        exact mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε := by field_simp
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℝ)] with lam hlam hlam_pos t ht
  have hdist : dist (T t g) (yosidaSemigroup T lam t g) =
      ‖yosidaSemigroup T lam t g - T t g‖ := by
    rw [dist_eq_norm, norm_sub_rev]
  rw [hdist]
  calc
    ‖yosidaSemigroup T lam t g - T t g‖ ≤
        (t : ℝ) * ‖yosidaApprox T lam g - semigroupGenerator T g‖ :=
      norm_yosidaSemigroup_sub_le hT hlam_pos t g
    _ ≤ (a : ℝ) * ‖yosidaApprox T lam g - semigroupGenerator T g‖ :=
      mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht) (norm_nonneg _)
    _ < ε := hlam

/-- [kallenberg2021], Lemma 17.7 (iii): `T_t^λ f → T_t f` in norm as `λ → ∞`, for every `f ∈ C₀(S)`,
uniformly on bounded sets of times `t ≥ 0`. -/
theorem tendstoUniformlyOn_yosidaSemigroup (hT : IsFellerSemigroup T) (f : C₀(S, ℝ)) (a : ℝ≥0) :
    TendstoUniformlyOn (fun (lam : ℝ) t ↦ yosidaSemigroup T lam t f) (fun t ↦ T t f) atTop (Set.Iic a) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨g, hgmem, hfg⟩ :=
    (dense_domain_semigroupGenerator hT).exists_dist_lt f (show 0 < ε / 4 by positivity)
  let gdom : (semigroupGenerator T).domain := ⟨g, hgmem⟩
  have hgd := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_yosidaSemigroup_domain hT gdom a) (ε / 2) (by positivity)
  filter_upwards [hgd, eventually_gt_atTop (0 : ℝ)] with lam hlam_g hlam_pos t ht
  have hT' : IsFellerSemigroup (yosidaSemigroup T lam) :=
    (isFellerSemigroup_yosidaSemigroup hT hlam_pos).1
  have hTdist : dist (T t f) (T t g) ≤ dist f g := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_semigroup_le hT (f - g) t
  have hYdist : dist (yosidaSemigroup T lam t g) (yosidaSemigroup T lam t f) ≤ dist g f := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_semigroup_le hT' (g - f) t
  have hfg' : dist g f < ε / 4 := by
    rw [dist_comm g f]
    exact hfg
  have h1 : dist (T t f) (T t g) < ε / 4 := lt_of_le_of_lt hTdist hfg
  have h2 : dist (yosidaSemigroup T lam t g) (yosidaSemigroup T lam t f) < ε / 4 :=
    lt_of_le_of_lt hYdist hfg'
  calc
    dist (T t f) (yosidaSemigroup T lam t f)
        ≤ dist (T t f) (T t g) +
            dist (T t g) (yosidaSemigroup T lam t f) := dist_triangle _ _ _
    _ ≤ dist (T t f) (T t g) +
          (dist (T t g) (yosidaSemigroup T lam t g) +
            dist (yosidaSemigroup T lam t g) (yosidaSemigroup T lam t f)) := by
      gcongr
      exact dist_triangle _ _ _
    _ < ε := by
      linarith [hlam_g t ht]

end Main

end Kallenberg.Internal.Feller
