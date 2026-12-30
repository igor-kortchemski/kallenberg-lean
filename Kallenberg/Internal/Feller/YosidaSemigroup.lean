/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ExpSemigroup
public import Kallenberg.Internal.Feller.SemigroupChecks
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.GeneratorResolvent

/-! # Auxiliary results: the Yosida approximation and its semigroup

Lemmas for the proofs of the statements of `Kallenberg.Feller.Yosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

/-! ### The resolvent, the generator and the Yosida approximation -/

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], formula (3) of Chapter 17: for `λ > 0`, `R_λ f ∈ 𝒟` for all `f ∈ C₀(S)`, and
`A^λ f = λ A R_λ f`. If `f ∈ 𝒟`, then also `A^λ f = λ R_λ A f`. -/
theorem yosidaApprox_eq_generator_resolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    (∀ f : C₀(S, ℝ), ∃ h : fellerResolvent T lam f ∈ (semigroupGenerator T).domain,
        yosidaApprox T lam f = lam • semigroupGenerator T ⟨fellerResolvent T lam f, h⟩) ∧
      ∀ f : (semigroupGenerator T).domain,
        yosidaApprox T lam f = lam • fellerResolvent T lam (semigroupGenerator T f) := by
  constructor
  · intro f
    obtain ⟨h, hA⟩ := fellerResolvent_mem_domain hT hlam f
    refine ⟨h, ?_⟩
    rw [hA]
    simp [yosidaApprox]
  · intro f
    let g : C₀(S, ℝ) := lam • (f : C₀(S, ℝ)) - semigroupGenerator T f
    have hR : fellerResolvent T lam g = (f : C₀(S, ℝ)) :=
      (fellerResolvent_eq_iff hT hlam f g).mpr rfl
    have hA : semigroupGenerator T f = lam • (f : C₀(S, ℝ)) - g := by
      dsimp only [g]; abel
    rw [hA, map_sub, map_smul, hR]
    simp [yosidaApprox]

end Main

/-! ### Exponential semigroups of positive contractions -/

/-- Evaluation at a point of a continuous function vanishing at infinity, as a continuous linear
map to `ℝ`. -/
private noncomputable def evalCLM {S : Type*} [TopologicalSpace S] (x : S) :
    C₀(S, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => f x
      map_add' := fun f g => by simp
      map_smul' := fun r f => by simp }
    1
    (fun f => by
      rw [one_mul, Real.norm_eq_abs]
      simpa using f.toBCF.norm_coe_le_norm x)

/-- A positive contraction `J` and a nonnegative rate `c` give the exponential semigroup of
`c (J - 1)` which preserves functions with values in `[0, 1]`. -/
private lemma expSemigroup_smul_sub_one_preserves_Icc {S : Type*} [TopologicalSpace S]
    (J : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hJpos : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ J f x)
    (hJnorm : ‖J‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c) (t : ℝ≥0) :
    ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∀ x, 0 ≤ (expSemigroup (c • (J - 1)) t f) x ∧ (expSemigroup (c • (J - 1)) t f) x ≤ 1 := by
  intro f hf x
  have hpow : ∀ n : ℕ, ∀ y : S, 0 ≤ ((J ^ n) f) y ∧ ((J ^ n) f) y ≤ 1 := by
    intro n
    induction n with
    | zero =>
        intro y
        simpa using hf y
    | succ n ih =>
        intro y
        have hstep : (J ^ (n + 1)) f = J ((J ^ n) f) := by
          rw [pow_succ']
          exact mul_apply_eq_comp J (J ^ n) f
        rw [hstep]
        constructor
        · exact hJpos ((J ^ n) f) (fun z => (ih z).1) y
        · have hbound : ‖(J ^ n) f‖ ≤ 1 := by
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            rw [BoundedContinuousFunction.norm_le zero_le_one]
            intro z
            change |((J ^ n) f) z| ≤ 1
            rw [abs_le]
            constructor <;> linarith [(ih z).1, (ih z).2]
          have hle_norm : J ((J ^ n) f) y ≤ ‖J ((J ^ n) f)‖ := by
            have h := (J ((J ^ n) f)).toBCF.norm_coe_le_norm y
            rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, Real.norm_eq_abs] at h
            exact (abs_le.mp h).2
          calc
            J ((J ^ n) f) y ≤ ‖J ((J ^ n) f)‖ := hle_norm
            _ ≤ ‖J‖ * ‖(J ^ n) f‖ := J.le_opNorm _
            _ ≤ 1 * 1 := by gcongr
            _ = 1 := one_mul 1
  have hsum := hasSum_expSemigroup_smul_sub_one (E := C₀(S, ℝ)) J c t f (evalCLM x)
  set d : ℝ := c * (t : ℝ) with hd
  have hd_nonneg : 0 ≤ d := mul_nonneg hc t.coe_nonneg
  let g : ℕ → ℝ := fun n => Real.exp (-d) * d ^ n / n.factorial
  let a : ℕ → ℝ := fun n => g n * ((J ^ n) f) x
  have hsum_a : HasSum a ((expSemigroup (c • (J - 1)) t f) x) := by
    simpa [a, g, d, evalCLM] using hsum
  have hg_nonneg : ∀ n, 0 ≤ g n := by
    intro n
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hd_nonneg n))
      (Nat.cast_nonneg _)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => mul_nonneg (hg_nonneg n) (hpow n x).1
  have hreal : HasSum (fun n => d ^ n / n.factorial) (Real.exp d) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) d
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hmul := hreal.mul_left (Real.exp (-d))
  have hexp_mul : Real.exp (-d) * Real.exp d = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hg_sum : HasSum g 1 := by
    rw [← hexp_mul]
    simpa [g, mul_div_assoc] using hmul
  constructor
  · exact HasSum.nonneg ha_nonneg hsum_a
  · exact hasSum_le (fun n => mul_le_of_le_one_right (hg_nonneg n) (hpow n x).2) hsum_a hg_sum

/-- The exponential semigroup `t ↦ e^{t B}` of a bounded operator is continuous. -/
private lemma continuous_expSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) :
    Continuous (fun t : ℝ≥0 => expSemigroup B t) := by
  let ratAlgebra : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  change Continuous fun t : ℝ≥0 => NormedSpace.exp ((t : ℝ) • B)
  exact NormedSpace.exp_continuous.comp (NNReal.continuous_coe.smul continuous_const)

/-- The exponential semigroup vanishes at `0`. -/
private lemma expSemigroup_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) :
    expSemigroup B 0 = ContinuousLinearMap.id ℝ E := by
  dsimp only [expSemigroup]
  rw [NNReal.coe_zero]
  have h : (0 : ℝ) • B = 0 := zero_smul ℝ B
  rw [h, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- The exponential semigroup is a multiplicative semigroup. -/
private lemma expSemigroup_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (s t : ℝ≥0) :
    expSemigroup B (s + t) = expSemigroup B s ∘L expSemigroup B t := by
  let ratAlgebra : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ (E →L[ℝ] E)
  dsimp only [expSemigroup]
  rw [NNReal.coe_add]
  have h : ((s : ℝ) + (t : ℝ)) • B = (s : ℝ) • B + (t : ℝ) • B := add_smul (s : ℝ) (t : ℝ) B
  rw [h]
  have hcomm : Commute ((s : ℝ) • B) ((t : ℝ) • B) :=
    ((Commute.refl B).smul_left (s : ℝ)).smul_right (t : ℝ)
  rw [NormedSpace.exp_add_of_commute hcomm, ContinuousLinearMap.mul_def]

/-- The generator of the exponential semigroup of a bounded operator is that operator on the
whole space. -/
private lemma semigroupGenerator_expSemigroup_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) :
    semigroupGenerator (fun t : ℝ≥0 => expSemigroup B t) = (B : E →ₗ[ℝ] E).toPMap ⊤ := by
  let U : ℝ≥0 → E →L[ℝ] E := fun t => expSemigroup B t
  have hgraph : ∀ f : E, (f, B f) ∈ (semigroupGenerator U).graph := by
    intro f
    rw [mem_graph_semigroupGenerator_iff]
    have hder : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • B)) B 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (NormedSpace.exp (t • B) - 1)) (𝓝[>] 0) (𝓝 B) := by
      simpa using hder.tendsto_slope_zero_right
    have hcoe : Tendsto (fun h : ℝ≥0 => (h : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact hx
    have hslope_nn : Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (NormedSpace.exp ((h : ℝ) • B) - 1))
        (𝓝[>] 0) (𝓝 B) := hslope.comp hcoe
    have hval : Tendsto (fun h : ℝ≥0 => ((h : ℝ)⁻¹ • (NormedSpace.exp ((h : ℝ) • B) - 1)) f)
        (𝓝[>] 0) (𝓝 (B f)) :=
      ((ContinuousLinearMap.apply ℝ E f).continuous.tendsto B).comp hslope_nn
    simpa [U, expSemigroup] using hval
  apply LinearPMap.ext
  · ext f
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _
      exact ⟨B f, (mem_graph_semigroupGenerator_iff U f (B f)).mp (hgraph f)⟩
  · intro x hx hg
    obtain ⟨y, hyval, hyval'⟩ := (LinearPMap.mem_graph_iff (semigroupGenerator U)).mp (hgraph x)
    have hy : y = ⟨x, hx⟩ := Subtype.ext hyval
    subst hy
    rw [hyval']
    rfl

/-- Step for `isFellerSemigroup_yosidaSemigroup`: if `J` is a positive contraction on `C₀(S, ℝ)` and
`c ≥ 0`, then `t ↦ expSemigroup (c • (J - 1)) t` is a Feller semigroup whose generator is
`c • (J - 1)` on the whole space. -/
theorem isFellerSemigroup_expSemigroup_of_contraction {S : Type*} [TopologicalSpace S]
    (J : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hJpos : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ J f x)
    (hJnorm : ‖J‖ ≤ 1) {c : ℝ} (hc : 0 ≤ c) :
    IsFellerSemigroup (fun t : ℝ≥0 => expSemigroup (c • (J - 1)) t) ∧
      semigroupGenerator (fun t : ℝ≥0 => expSemigroup (c • (J - 1)) t) =
        (c • (J - 1) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  let B : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := c • (J - 1)
  let U : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := fun t => expSemigroup B t
  have hpc : ∀ t : ℝ≥0, (∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U t f x) ∧ ‖U t‖ ≤ 1 :=
    fun t => (positive_contraction_iff (U t)).mpr
      (expSemigroup_smul_sub_one_preserves_Icc J hJpos hJnorm hc t)
  have hzero : U 0 = ContinuousLinearMap.id ℝ C₀(S, ℝ) := expSemigroup_zero B
  have hadd : ∀ s t : ℝ≥0, U (s + t) = U s ∘L U t := fun s t => expSemigroup_add B s t
  have htendsto : ∀ (f : C₀(S, ℝ)) (x : S), Tendsto (fun t => U t f x) (𝓝 0) (𝓝 (f x)) := by
    intro f x
    have hcont : Continuous U := continuous_expSemigroup B
    have h1 : Continuous fun t : ℝ≥0 => U t f x :=
      (evalCLM x).continuous.comp
        ((ContinuousLinearMap.apply ℝ (C₀(S, ℝ)) f).continuous.comp hcont)
    have h2 := h1.tendsto 0
    simpa [hzero] using h2
  have hFeller : IsFellerSemigroup U :=
    { zero := hzero
      add := hadd
      nonneg := fun t f hf => (hpc t).1 f hf
      norm_le_one := fun t => (hpc t).2
      tendsto_zero := htendsto }
  refine ⟨hFeller, ?_⟩
  exact semigroupGenerator_expSemigroup_eq B

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], before Lemma 17.7: for `λ > 0`, the operators `T_t^λ = e^{t A^λ}` form a
Feller semigroup, with generator `A^λ` on the whole space. -/
theorem isFellerSemigroup_yosidaSemigroup (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    IsFellerSemigroup (yosidaSemigroup T lam) ∧
      semigroupGenerator (yosidaSemigroup T lam) =
        (yosidaApprox T lam : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  have hJ := (smul_fellerResolvent_injective_contraction_tendsto hT).1 lam hlam
  have hres := isFellerSemigroup_expSemigroup_of_contraction
    (lam • fellerResolvent T lam) hJ.2.2 hJ.2.1 hlam.le
  have hfun : (fun t : ℝ≥0 => expSemigroup (lam • (lam • fellerResolvent T lam - 1)) t) =
      yosidaSemigroup T lam := by
    funext t
    simp [yosidaSemigroup, yosidaApprox, ContinuousLinearMap.one_def]
  refine ⟨?_, ?_⟩
  · rw [← hfun]
    exact hres.1
  · rw [hfun] at hres
    exact hres.2

end Main

end Kallenberg.Internal.Feller
