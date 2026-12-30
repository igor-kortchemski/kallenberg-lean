/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.Contraction
public import Kallenberg.Internal.Feller.DissipativeInverse
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.SemigroupUniqueness
public import Kallenberg.Internal.Feller.YosidaSemigroup
public import Mathlib.Analysis.Normed.Operator.Extend

/-! # Feller processes: the semigroup built from the Yosida approximations

Second part of the proof of [kallenberg2021], Theorem 17.11. Let `A` be a closable operator on
`C₀(S)` with a dense domain and the positive-maximum principle, such that `A.closure` is dissipative
and `lam - A.closure` is onto for every `lam > 0`. The bounded operators `A_n = (n + 1) (J_n - 1)`,
where `J_n = (n + 1) (n + 1 - A.closure)⁻¹`, generate Feller semigroups, which converge strongly to
a Feller semigroup with generator `A.closure`. Only this last statement,
`exists_isFellerSemigroup_semigroupGenerator_eq_closure`, is public. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-- Convergence in `C₀(S)` implies pointwise convergence. -/
private lemma tendsto_eval_of_tendsto {S ι : Type*} [TopologicalSpace S] {l : Filter ι} {u : ι → C₀(S, ℝ)}
    {f : C₀(S, ℝ)} (h : Tendsto u l (𝓝 f)) (x : S) : Tendsto (fun i ↦ u i x) l (𝓝 (f x)) :=
  (continuous_eval_zeroAtInfty.tendsto (f, x)).comp (h.prodMk_nhds tendsto_const_nhds)

variable {S : Type*} [TopologicalSpace S] {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
  (hcl : A.IsClosable) (hPMP : A.PositiveMaximumPrinciple) (hdense : Dense (A.domain : Set C₀(S, ℝ)))
  (hGdiss : A.closure.IsDissipative)
  (hsurj : ∀ lam : ℝ, 0 < lam → ∀ g : C₀(S, ℝ), ∃ f : A.closure.domain,
    lam • (f : C₀(S, ℝ)) - A.closure f = g)

/-! ### The Yosida approximations -/

section Approximation

/-- The resolvent of `A.closure` at the integer rate `n + 1`. -/
private noncomputable def yosidaResolvent (n : ℕ) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  dissipativeInverse hGdiss (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (hsurj ((n : ℝ) + 1) (by positivity))

/-- The approximate identity `J_n = (n + 1) R_{n+1}`. -/
private noncomputable def yosidaJ (n : ℕ) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  ((n : ℝ) + 1) • yosidaResolvent hGdiss hsurj n

/-- The bounded Yosida approximation `A_n = (n + 1) (J_n - 1)`. -/
private noncomputable def yosidaB (n : ℕ) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  ((n : ℝ) + 1) • (yosidaJ hGdiss hsurj n - 1)

/-- The exponential semigroup of the Yosida approximation `A_n`. -/
private noncomputable def yosidaS (n : ℕ) (t : ℝ≥0) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  expSemigroup (yosidaB hGdiss hsurj n) t

private lemma yosidaJ_norm_le (n : ℕ) : ‖yosidaJ hGdiss hsurj n‖ ≤ 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp [yosidaJ]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  calc ((n : ℝ) + 1) * ‖yosidaResolvent hGdiss hsurj n‖
      ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left (norm_dissipativeInverse_le hGdiss hpos (hsurj _ hpos)) hpos.le
    _ = 1 := mul_inv_cancel₀ hpos.ne'

include hcl hPMP in
private lemma yosidaJ_nonneg (n : ℕ) (g : C₀(S, ℝ)) (hg : ∀ x, 0 ≤ g x) (x : S) :
    0 ≤ yosidaJ hGdiss hsurj n g x := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := dissipativeInverse_closure_nonneg hPMP hGdiss hpos (hsurj _ hpos)
    (dense_range_sub_of_sub_closure_surjective hcl (hsurj _ hpos)) g hg x
  dsimp [yosidaJ, yosidaResolvent]
  rw [smul_apply]
  simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hpos.le h

include hcl hPMP in
private lemma yosidaS_feller (n : ℕ) : IsFellerSemigroup (yosidaS hGdiss hsurj n) :=
  (isFellerSemigroup_expSemigroup_of_contraction (yosidaJ hGdiss hsurj n)
    (yosidaJ_nonneg hcl hPMP hGdiss hsurj n) (yosidaJ_norm_le hGdiss hsurj n) (by positivity)).1

include hcl hPMP in
private lemma yosidaS_gen (n : ℕ) :
    semigroupGenerator (yosidaS hGdiss hsurj n) =
      (yosidaB hGdiss hsurj n : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ :=
  (isFellerSemigroup_expSemigroup_of_contraction (yosidaJ hGdiss hsurj n)
    (yosidaJ_nonneg hcl hPMP hGdiss hsurj n) (yosidaJ_norm_le hGdiss hsurj n) (by positivity)).2

include hcl hPMP in
private lemma mem_domain_yosidaS_gen (n : ℕ) (f : C₀(S, ℝ)) :
    f ∈ (semigroupGenerator (yosidaS hGdiss hsurj n)).domain := by
  rw [yosidaS_gen hcl hPMP hGdiss hsurj n]
  exact Submodule.mem_top

include hcl hPMP in
private lemma yosidaS_generator_apply (n : ℕ)
    (u : (semigroupGenerator (yosidaS hGdiss hsurj n)).domain) :
    semigroupGenerator (yosidaS hGdiss hsurj n) u = yosidaB hGdiss hsurj n (u : C₀(S, ℝ)) :=
  (LinearPMap.ext_iff.mp (yosidaS_gen hcl hPMP hGdiss hsurj n)).2 (hf := u.2) (hg := Submodule.mem_top)

private lemma yosidaResolvent_apply_closure (n : ℕ) (f : A.closure.domain) :
    yosidaResolvent hGdiss hsurj n (A.closure f) =
      ((n : ℝ) + 1) • yosidaResolvent hGdiss hsurj n (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)) :=
  dissipativeInverse_apply_domain hGdiss _ _ f

private lemma yosidaB_apply_eq_J_closure (n : ℕ) (f : A.closure.domain) :
    yosidaB hGdiss hsurj n (f : C₀(S, ℝ)) = yosidaJ hGdiss hsurj n (A.closure f) := by
  change ((n : ℝ) + 1) •
      (((n : ℝ) + 1) • yosidaResolvent hGdiss hsurj n (f : C₀(S, ℝ)) - (f : C₀(S, ℝ))) =
    ((n : ℝ) + 1) • yosidaResolvent hGdiss hsurj n (A.closure f)
  rw [yosidaResolvent_apply_closure]

private lemma yosidaJ_sub_le (n : ℕ) (f : A.closure.domain) :
    ‖yosidaJ hGdiss hsurj n (f : C₀(S, ℝ)) - (f : C₀(S, ℝ))‖ ≤
      (((n : ℝ) + 1)⁻¹) * ‖A.closure f‖ := by
  have hdiff : yosidaJ hGdiss hsurj n (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)) =
      yosidaResolvent hGdiss hsurj n (A.closure f) :=
    (yosidaResolvent_apply_closure hGdiss hsurj n f).symm
  rw [hdiff]
  exact (yosidaResolvent hGdiss hsurj n).le_of_opNorm_le (norm_dissipativeInverse_le hGdiss _ _) _

private lemma yosidaJ_tendsto_on_domain (f : A.closure.domain) :
    Tendsto (fun n ↦ yosidaJ hGdiss hsurj n (f : C₀(S, ℝ))) atTop (𝓝 (f : C₀(S, ℝ))) := by
  have h0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ yosidaJ_sub_le hGdiss hsurj n f) ?_
  simpa using h0.mul_const ‖A.closure f‖

include hdense in
private lemma yosidaJ_tendsto (g : C₀(S, ℝ)) :
    Tendsto (fun n ↦ yosidaJ hGdiss hsurj n g) atTop (𝓝 g) :=
  tendsto_apply_of_dense_of_norm_le_one (M := ContinuousLinearMap.id ℝ C₀(S, ℝ)) (yosidaJ_norm_le hGdiss hsurj)
    ContinuousLinearMap.norm_id_le (dense_domain_closure hdense)
    (fun f hf ↦ yosidaJ_tendsto_on_domain hGdiss hsurj ⟨f, hf⟩) g

include hdense in
private lemma yosidaB_tendsto_on_domain (f : A.closure.domain) :
    Tendsto (fun n ↦ yosidaB hGdiss hsurj n (f : C₀(S, ℝ))) atTop (𝓝 (A.closure f)) :=
  (yosidaJ_tendsto hdense hGdiss hsurj (A.closure f)).congr fun n ↦
    (yosidaB_apply_eq_J_closure hGdiss hsurj n f).symm

private lemma yosidaB_commute (n m : ℕ) :
    Commute (yosidaB hGdiss hsurj n) (yosidaB hGdiss hsurj m) := by
  have hR : Commute (yosidaResolvent hGdiss hsurj n) (yosidaResolvent hGdiss hsurj m) :=
    dissipativeInverse_comp_comm hGdiss _ _ _ _
  have hJ : Commute (yosidaJ hGdiss hsurj n) (yosidaJ hGdiss hsurj m) :=
    (hR.smul_left ((n : ℝ) + 1)).smul_right ((m : ℝ) + 1)
  have hsub : Commute (yosidaJ hGdiss hsurj n - 1) (yosidaJ hGdiss hsurj m - 1) :=
    (hJ.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  exact (hsub.smul_left ((n : ℝ) + 1)).smul_right ((m : ℝ) + 1)

private lemma yosidaB_yosidaS_apply_comm (n m : ℕ) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    yosidaB hGdiss hsurj m (yosidaS hGdiss hsurj n t f) =
      yosidaS hGdiss hsurj n t (yosidaB hGdiss hsurj m f) := by
  have h1 : Commute (yosidaB hGdiss hsurj m) ((t : ℝ) • yosidaB hGdiss hsurj n) :=
    (yosidaB_commute hGdiss hsurj m n).smul_right (t : ℝ)
  have h2 : Commute (yosidaB hGdiss hsurj m) (yosidaS hGdiss hsurj n t) := by
    simpa [yosidaS, expSemigroup] using h1.exp_right
  exact congrArg (fun L : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) ↦ L f) h2.eq

end Approximation

/-! ### The limit semigroup -/

section Limit

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

include hcl hPMP in
private lemma yosidaS_bound_diff (f : C₀(S, ℝ)) (t : ℝ≥0) (n m : ℕ) :
    ‖yosidaS hGdiss hsurj n t f - yosidaS hGdiss hsurj m t f‖ ≤
      ‖yosidaB hGdiss hsurj n f - yosidaB hGdiss hsurj m f‖ * (t : ℝ) := by
  have hT := yosidaS_feller hcl hPMP hGdiss hsurj n
  refine norm_apply_sub_apply_le_of_forall_le hT (yosidaS_feller hcl hPMP hGdiss hsurj m)
    ⟨f, mem_domain_yosidaS_gen hcl hPMP hGdiss hsurj n f⟩ t
    (fun s _ ↦ mem_domain_yosidaS_gen hcl hPMP hGdiss hsurj m _) _ fun s _ ↦ ?_
  rw [yosidaS_generator_apply hcl hPMP hGdiss hsurj n, yosidaS_generator_apply hcl hPMP hGdiss hsurj m]
  dsimp only
  rw [yosidaB_yosidaS_apply_comm, yosidaB_yosidaS_apply_comm, ← map_sub]
  exact norm_apply_le_of_norm_le_one (hT.norm_le_one s) _

/-- The pointwise limit of the exponential semigroups of the Yosida approximations, on the domain of
`A.closure`. -/
private noncomputable def yosidaLimit (t : ℝ≥0) (f : A.closure.domain) : C₀(S, ℝ) :=
  have : Nonempty (C₀(S, ℝ)) := ⟨0⟩
  limUnder atTop (fun n ↦ yosidaS hGdiss hsurj n t (f : C₀(S, ℝ)))

include hcl hPMP hdense in
private lemma yosidaS_tendsto_on_domain (f : A.closure.domain) (t : ℝ≥0) :
    Tendsto (fun n ↦ yosidaS hGdiss hsurj n t (f : C₀(S, ℝ))) atTop
      (𝓝 (yosidaLimit hGdiss hsurj t f)) := by
  have hB_cauchy : CauchySeq (fun n ↦ yosidaB hGdiss hsurj n (f : C₀(S, ℝ))) :=
    (yosidaB_tendsto_on_domain hdense hGdiss hsurj f).cauchySeq
  have hc : CauchySeq (fun n ↦ yosidaS hGdiss hsurj n t (f : C₀(S, ℝ))) := by
    rw [Metric.cauchySeq_iff] at hB_cauchy ⊢
    intro eps heps
    obtain ⟨N, hN⟩ := hB_cauchy (eps / ((t : ℝ) + 1)) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hb := yosidaS_bound_diff hcl hPMP hGdiss hsurj (f : C₀(S, ℝ)) t m n
    have hB := hN m hm n hn
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hB
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (yosidaB hGdiss hsurj m (f : C₀(S, ℝ)) - yosidaB hGdiss hsurj n (f : C₀(S, ℝ)))]
  have : Nonempty (C₀(S, ℝ)) := ⟨0⟩
  exact hc.tendsto_limUnder

/-- The limit of the semigroups of the Yosida approximations, as a linear map on the domain of
`A.closure`. -/
private noncomputable def yosidaLimitLinearMap (t : ℝ≥0) : A.closure.domain →ₗ[ℝ] C₀(S, ℝ) where
  toFun f := yosidaLimit hGdiss hsurj t f
  map_add' f g := by
    refine tendsto_nhds_unique
      ((yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj (f + g) t).congr fun n ↦ ?_)
      ((yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj f t).add
        (yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj g t))
    rw [Submodule.coe_add, map_add]
  map_smul' r f := by
    refine tendsto_nhds_unique
      ((yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj (r • f) t).congr fun n ↦ ?_)
      ((yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj f t).const_smul r)
    rw [Submodule.coe_smul, map_smul]

/-- The limit of the semigroups of the Yosida approximations, extended to `C₀(S)` by continuity. -/
private noncomputable def yosidaLimitCLM (t : ℝ≥0) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  LinearMap.extendOfNorm (yosidaLimitLinearMap hcl hPMP hdense hGdiss hsurj t)
    (Submodule.subtype (A.closure.domain))

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
include hdense in
private lemma denseRange_closure_domain : DenseRange (Submodule.subtype (A.closure.domain)) := by
  change DenseRange (Subtype.val : A.closure.domain → C₀(S, ℝ))
  rw [denseRange_subtype_val]
  exact dense_domain_closure hdense

private lemma yosidaLimitLinearMap_norm_le (t : ℝ≥0) (f : A.closure.domain) :
    ‖yosidaLimitLinearMap hcl hPMP hdense hGdiss hsurj t f‖ ≤ 1 * ‖(f : C₀(S, ℝ))‖ :=
  le_of_tendsto (yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj f t).norm
    (Eventually.of_forall fun n ↦ (yosidaS hGdiss hsurj n t).le_of_opNorm_le
      ((yosidaS_feller hcl hPMP hGdiss hsurj n).norm_le_one t) (f : C₀(S, ℝ)))

private lemma yosidaLimitCLM_norm_le (t : ℝ≥0) :
    ‖yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t‖ ≤ 1 :=
  (yosidaLimitLinearMap hcl hPMP hdense hGdiss hsurj t).opNorm_extendOfNorm_le
    (denseRange_closure_domain hdense) zero_le_one
    (yosidaLimitLinearMap_norm_le hcl hPMP hdense hGdiss hsurj t)

private lemma yosidaLimitCLM_tendsto (t : ℝ≥0) (g : C₀(S, ℝ)) :
    Tendsto (fun n ↦ yosidaS hGdiss hsurj n t g) atTop
      (𝓝 (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t g)) := by
  refine tendsto_apply_of_dense_of_norm_le_one (fun n ↦ (yosidaS_feller hcl hPMP hGdiss hsurj n).norm_le_one t)
    (yosidaLimitCLM_norm_le hcl hPMP hdense hGdiss hsurj t) (dense_domain_closure hdense) (fun f hf ↦ ?_) g
  have h : yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t f = yosidaLimit hGdiss hsurj t ⟨f, hf⟩ :=
    LinearMap.extendOfNorm_eq (f := yosidaLimitLinearMap hcl hPMP hdense hGdiss hsurj t)
      (e := Submodule.subtype (A.closure.domain)) (denseRange_closure_domain hdense)
      ⟨1, yosidaLimitLinearMap_norm_le hcl hPMP hdense hGdiss hsurj t⟩ ⟨f, hf⟩
  rw [h]
  exact yosidaS_tendsto_on_domain hcl hPMP hdense hGdiss hsurj ⟨f, hf⟩ t

private lemma yosidaLimitCLM_zero :
    yosidaLimitCLM hcl hPMP hdense hGdiss hsurj 0 = ContinuousLinearMap.id ℝ C₀(S, ℝ) := by
  ext1 g
  refine tendsto_nhds_unique (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj 0 g) ?_
  simp only [(yosidaS_feller hcl hPMP hGdiss hsurj _).zero]
  exact tendsto_const_nhds

private lemma yosidaLimitCLM_add (s t : ℝ≥0) :
    yosidaLimitCLM hcl hPMP hdense hGdiss hsurj (s + t) =
      yosidaLimitCLM hcl hPMP hdense hGdiss hsurj s ∘L yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t := by
  ext1 g
  refine tendsto_nhds_unique (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj (s + t) g) ?_
  simp only [(yosidaS_feller hcl hPMP hGdiss hsurj _).add s t]
  exact tendsto_apply_of_tendsto_of_norm_le_one (L := fun n ↦ yosidaS hGdiss hsurj n s)
    (u := fun n ↦ yosidaS hGdiss hsurj n t g) (fun n ↦ (yosidaS_feller hcl hPMP hGdiss hsurj n).norm_le_one s)
    (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj s _)
    (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj t g)

private lemma yosidaLimitCLM_nonneg (t : ℝ≥0) (f : C₀(S, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t f x :=
  ge_of_tendsto (tendsto_eval_of_tendsto (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj t f) x)
    (Eventually.of_forall fun n ↦ (yosidaS_feller hcl hPMP hGdiss hsurj n).nonneg t f hf x)

private lemma yosidaLimitCLM_sub_yosidaS_le (f : A.closure.domain) (t : ℝ≥0) (n : ℕ) :
    ‖yosidaS hGdiss hsurj n t (f : C₀(S, ℝ)) -
        yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ))‖ ≤
      ‖yosidaB hGdiss hsurj n (f : C₀(S, ℝ)) - A.closure f‖ * (t : ℝ) :=
  le_of_tendsto_of_tendsto
    (tendsto_const_nhds.sub (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ)))).norm
    ((tendsto_const_nhds.sub (yosidaB_tendsto_on_domain hdense hGdiss hsurj f)).norm.mul_const (t : ℝ))
    (Eventually.of_forall fun m ↦ yosidaS_bound_diff hcl hPMP hGdiss hsurj (f : C₀(S, ℝ)) t n m)

private lemma yosidaLimitCLM_tendsto_zero_on_domain (f : A.closure.domain) :
    Tendsto (fun t : ℝ≥0 ↦ yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ)))
      (𝓝 0) (𝓝 (f : C₀(S, ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (yosidaB_tendsto_on_domain hdense hGdiss hsurj f) (eps / 3)
    (by positivity)).exists
  rw [dist_eq_norm] at hN
  have hS_tend : Tendsto (fun t : ℝ≥0 ↦ yosidaS hGdiss hsurj N t (f : C₀(S, ℝ))) (𝓝 0) (𝓝 (f : C₀(S, ℝ))) := by
    have h := ((continuous_and_sub_eq_integral (yosidaS_feller hcl hPMP hGdiss hsurj N)).1
      (f : C₀(S, ℝ))).tendsto 0
    rwa [(yosidaS_feller hcl hPMP hGdiss hsurj N).zero] at h
  filter_upwards [Metric.tendsto_nhds.mp hS_tend (eps / 3) (by positivity),
    Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0) < 1)] with t hSt ht
  rw [dist_eq_norm] at hSt ⊢
  have hbound := yosidaLimitCLM_sub_yosidaS_le hcl hPMP hdense hGdiss hsurj f t N
  have ht1 : (t : ℝ) ≤ 1 := by exact_mod_cast (Set.mem_Iio.mp ht).le
  have hBt := mul_le_mul_of_nonneg_left ht1 (norm_nonneg (yosidaB hGdiss hsurj N (f : C₀(S, ℝ)) - A.closure f))
  have htri := norm_sub_le_norm_sub_add_norm_sub (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ)))
    (yosidaS hGdiss hsurj N t (f : C₀(S, ℝ))) (f : C₀(S, ℝ))
  rw [norm_sub_rev (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ)))
    (yosidaS hGdiss hsurj N t (f : C₀(S, ℝ)))] at htri
  linarith

private lemma yosidaLimitCLM_feller : IsFellerSemigroup (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj) where
  zero := yosidaLimitCLM_zero hcl hPMP hdense hGdiss hsurj
  add := yosidaLimitCLM_add hcl hPMP hdense hGdiss hsurj
  nonneg := yosidaLimitCLM_nonneg hcl hPMP hdense hGdiss hsurj
  norm_le_one := yosidaLimitCLM_norm_le hcl hPMP hdense hGdiss hsurj
  tendsto_zero f x := tendsto_eval_of_tendsto (tendsto_apply_of_dense_of_norm_le_one (M := ContinuousLinearMap.id ℝ C₀(S, ℝ))
    (yosidaLimitCLM_norm_le hcl hPMP hdense hGdiss hsurj) ContinuousLinearMap.norm_id_le
    (dense_domain_closure hdense)
    (fun g hg ↦ yosidaLimitCLM_tendsto_zero_on_domain hcl hPMP hdense hGdiss hsurj ⟨g, hg⟩) f) x

end Limit

/-! ### The generator of the limit semigroup -/

section Generator

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

private local instance instIsFiniteMeasureOnCompactsLebesgueNNReal : IsFiniteMeasureOnCompacts lebesgueNNReal :=
  IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ici)

private lemma yosidaLimitCLM_integral_eq (f : A.closure.domain) (t : ℝ≥0) :
    yosidaLimitCLM hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)) =
      ∫ s in Set.Iic t, yosidaLimitCLM hcl hPMP hdense hGdiss hsurj s (A.closure f) ∂lebesgueNNReal := by
  have hBlim := yosidaB_tendsto_on_domain hdense hGdiss hsurj f
  obtain ⟨M, hM⟩ := hBlim.norm.bddAbove_range
  have hKcompact : IsCompact (Set.Iic t) := by
    rw [← Set.Icc_bot]
    exact isCompact_Icc
  have hint_lim := tendsto_integral_of_dominated_convergence (μ := lebesgueNNReal.restrict (Set.Iic t))
    (F := fun n s ↦ yosidaS hGdiss hsurj n s (yosidaB hGdiss hsurj n (f : C₀(S, ℝ))))
    (f := fun s ↦ yosidaLimitCLM hcl hPMP hdense hGdiss hsurj s (A.closure f)) (fun _ ↦ M)
    (fun n ↦ ((continuous_and_sub_eq_integral (yosidaS_feller hcl hPMP hGdiss hsurj n)).1 _).aestronglyMeasurable)
    (integrableOn_const hKcompact.measure_lt_top.ne)
    (fun n ↦ Eventually.of_forall fun s ↦ (norm_apply_le_of_norm_le_one
      ((yosidaS_feller hcl hPMP hGdiss hsurj n).norm_le_one s) _).trans (hM ⟨n, rfl⟩))
    (Eventually.of_forall fun s ↦ tendsto_apply_of_tendsto_of_norm_le_one
      (fun n ↦ (yosidaS_feller hcl hPMP hGdiss hsurj n).norm_le_one s)
      (yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj s (A.closure f)) hBlim)
  refine tendsto_nhds_unique
    ((yosidaLimitCLM_tendsto hcl hPMP hdense hGdiss hsurj t (f : C₀(S, ℝ))).sub_const (f : C₀(S, ℝ)))
    (hint_lim.congr fun n ↦ ?_)
  have hEq := (continuous_and_sub_eq_integral (yosidaS_feller hcl hPMP hGdiss hsurj n)).2
    ⟨f, mem_domain_yosidaS_gen hcl hPMP hGdiss hsurj n f⟩ t
  rw [yosidaS_generator_apply hcl hPMP hGdiss hsurj n] at hEq
  exact hEq.symm

private lemma yosidaLimit_slope_tendsto (f : A.closure.domain) :
    Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ •
        (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj h (f : C₀(S, ℝ)) - (f : C₀(S, ℝ))))
      (𝓝[>] 0) (𝓝 (A.closure f)) := by
  let T := yosidaLimitCLM hcl hPMP hdense hGdiss hsurj
  let Gf : C₀(S, ℝ) := A.closure f
  let Gfun : ℝ → C₀(S, ℝ) := fun u ↦ T u.toNNReal Gf
  have hGcont : Continuous Gfun :=
    ((continuous_and_sub_eq_integral (yosidaLimitCLM_feller hcl hPMP hdense hGdiss hsurj)).1
      Gf).comp continuous_real_toNNReal
  have hG0 : Gfun 0 = Gf := by
    dsimp only [Gfun, T]
    rw [Real.toNNReal_zero, yosidaLimitCLM_zero hcl hPMP hdense hGdiss hsurj]
    rfl
  have hF_deriv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, Gfun s) (Gfun 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hGcont.intervalIntegrable _ _)
      (hGcont.stronglyMeasurableAtFilter _ _) hGcont.continuousAt
  rw [hG0] at hF_deriv
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp
    (hF_deriv.hasDerivWithinAt (s := Set.Ioi 0))
  refine tendsto_nhdsGT_zero_iff_toNNReal.mpr (hslope.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxnn : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x (le_of_lt hx)
  have hF_eq : (∫ s in (0 : ℝ)..x, Gfun s) = T x.toNNReal (f : C₀(S, ℝ)) - (f : C₀(S, ℝ)) := by
    have hconvert : (∫ t : ℝ≥0, (Set.Iic x.toNNReal).indicator
        (fun s : ℝ≥0 ↦ T s Gf) t ∂lebesgueNNReal) = ∫ s in (0 : ℝ)..(x.toNNReal : ℝ), Gfun s := by
      simpa [Gfun, Gf, T, Real.toNNReal_coe] using
        integral_indicator_Iic_lebesgueNNReal (g := Gfun) x.toNNReal
    rw [hxnn, integral_indicator measurableSet_Iic] at hconvert
    exact hconvert.symm.trans (yosidaLimitCLM_integral_eq hcl hPMP hdense hGdiss hsurj f x.toNNReal).symm
  rw [slope_def_module]
  simp only [sub_zero, intervalIntegral.integral_same, hxnn]
  rw [hF_eq]

private lemma closure_le_yosidaLimit_generator :
    A.closure ≤ semigroupGenerator (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj) := by
  have hmem : ∀ f : A.closure.domain,
      (f : C₀(S, ℝ)) ∈ (semigroupGenerator (yosidaLimitCLM hcl hPMP hdense hGdiss hsurj)).domain :=
    fun f ↦ ⟨A.closure f, yosidaLimit_slope_tendsto hcl hPMP hdense hGdiss hsurj f⟩
  refine ⟨fun x hx ↦ hmem ⟨x, hx⟩, fun x y hxy ↦ ?_⟩
  obtain rfl : y = ⟨(x : C₀(S, ℝ)), hmem x⟩ := Subtype.ext hxy.symm
  exact tendsto_nhds_unique (yosidaLimit_slope_tendsto hcl hPMP hdense hGdiss hsurj x)
    (hmem x).choose_spec

include hcl hPMP hdense hGdiss hsurj in
/-- Step for [kallenberg2021], Theorem 17.11: let `A` be a closable operator on `C₀(S)` with a dense
domain and the positive-maximum principle, such that `A.closure` is dissipative and
`lam - A.closure` is onto for every `lam > 0`. Then `A.closure` is the generator of a Feller
semigroup. -/
theorem exists_isFellerSemigroup_semigroupGenerator_eq_closure :
    ∃ T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T ∧ semigroupGenerator T = A.closure := by
  let T := yosidaLimitCLM hcl hPMP hdense hGdiss hsurj
  have hle : A.closure ≤ semigroupGenerator T :=
    closure_le_yosidaLimit_generator hcl hPMP hdense hGdiss hsurj
  have hfeller : IsFellerSemigroup T := yosidaLimitCLM_feller hcl hPMP hdense hGdiss hsurj
  refine ⟨T, hfeller, (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun x hx ↦ ?_)).symm⟩
  let xT : (semigroupGenerator T).domain := ⟨x, hx⟩
  obtain ⟨h, hh⟩ := hsurj 1 zero_lt_one (x - semigroupGenerator T xT)
  let hT : (semigroupGenerator T).domain := ⟨(h : C₀(S, ℝ)), hle.1 h.2⟩
  have hTval : semigroupGenerator T hT = A.closure h := (hle.2 rfl).symm
  have hzero : (1 : ℝ) • ((hT - xT : (semigroupGenerator T).domain) : C₀(S, ℝ)) -
      semigroupGenerator T (hT - xT) = 0 := by
    have hcoe : ((hT - xT : (semigroupGenerator T).domain) : C₀(S, ℝ)) = (h : C₀(S, ℝ)) - x := rfl
    rw [one_smul] at hh ⊢
    rw [(semigroupGenerator T).map_sub, hTval, hcoe,
      show (h : C₀(S, ℝ)) - x - (A.closure h - semigroupGenerator T xT) =
        ((h : C₀(S, ℝ)) - A.closure h) - (x - semigroupGenerator T xT) by abel, hh, sub_self]
  have hdiss := norm_le_of_mem_domain hfeller zero_lt_one (hT - xT)
  rw [hzero, norm_zero, one_mul] at hdiss
  have hx_eq : (h : C₀(S, ℝ)) = x := sub_eq_zero.mp (norm_le_zero_iff.mp hdiss)
  rw [← hx_eq]
  exact h.2

end Generator

end Kallenberg.Internal.Feller
