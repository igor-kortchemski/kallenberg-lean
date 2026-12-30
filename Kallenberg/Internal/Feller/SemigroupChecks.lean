/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Mathlib.Topology.UrysohnsLemma

/-! # Auxiliary results

Checks of positive contractions, generators, exponentials, maximum principle.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Operators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Membership in the domain of the semigroup generator, unfolded. -/
private lemma mem_domain_semigroupGenerator_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ≥0 → E →L[ℝ] E) (f : E) :
    f ∈ (semigroupGenerator U).domain ↔
      ∃ g : E, Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (U h f - f)) (𝓝[>] 0) (𝓝 g) :=
  Iff.rfl

/-- On nonnegative functions, an operator preserving `[0, 1]` is positive and does not increase the
norm. -/
private lemma nonneg_apply_and_apply_le_norm
    {U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (h : ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ U f x ∧ U f x ≤ 1)
    (f : C₀(S, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : S) :
    0 ≤ U f x ∧ U f x ≤ ‖f‖ := by
  by_cases hf0 : f = 0
  · subst f
    simp
  · have hnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let c : ℝ := ‖f‖⁻¹
    have hcpos : 0 < c := inv_pos.mpr hnorm_pos
    have hg : ∀ y, 0 ≤ (c • f) y ∧ (c • f) y ≤ 1 := by
      intro y
      have hfy_le : f y ≤ ‖f‖ := by simpa using f.toBCF.apply_le_norm y
      have hcy : (c • f) y = c * f y := by
        simp [c, smul_eq_mul]
      rw [hcy]
      refine ⟨mul_nonneg hcpos.le (hf y), ?_⟩
      calc
        c * f y ≤ c * ‖f‖ := mul_le_mul_of_nonneg_left hfy_le hcpos.le
        _ = 1 := inv_mul_cancel₀ hnorm_pos.ne'
    have hh := h (c • f) hg x
    have hsmul : U (c • f) x = c * U f x := by
      simp [smul_eq_mul]
    rw [hsmul] at hh
    constructor
    · exact (mul_nonneg_iff_of_pos_left hcpos).mp hh.1
    · calc
        U f x = ‖f‖ * (c * U f x) := by
          dsimp only [c]
          rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
        _ ≤ ‖f‖ := by
          simpa using mul_le_mul_of_nonneg_left hh.2 hnorm_pos.le

/-- Check of `IsFellerSemigroup`: for an operator on `C₀(S)`, to be positive and a contraction means
that `0 ≤ f ≤ 1` implies `0 ≤ U f ≤ 1`, which is the book's definition of a positive contraction. -/
theorem positive_contraction_iff (U : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) :
    ((∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ U f x) ∧ ‖U‖ ≤ 1) ↔
      ∀ f : C₀(S, ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x, 0 ≤ U f x ∧ U f x ≤ 1 := by
  constructor
  · rintro ⟨hpos, hnorm⟩ f hf x
    refine ⟨hpos f (fun y => (hf y).1) x, ?_⟩
    have hUf_le : U f x ≤ ‖U f‖ := by
      simpa using (U f).toBCF.apply_le_norm x
    have hfnorm : ‖f‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro y
      change ‖f y‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hf y).1, (hf y).2]
    calc
      U f x ≤ ‖U f‖ := hUf_le
      _ ≤ ‖U‖ * ‖f‖ := U.le_opNorm f
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  · intro h
    constructor
    · intro f hf x
      exact (nonneg_apply_and_apply_le_norm h f hf x).1
    · refine ContinuousLinearMap.opNorm_le_bound U zero_le_one fun f => ?_
      rw [one_mul]
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      rw [Real.norm_eq_abs]
      let fp := zeroAtInftyPosPart f
      let fm := zeroAtInftyPosPart (-f)
      have hfp := nonneg_apply_and_apply_le_norm h fp (zeroAtInftyPosPart_nonneg f) x
      have hfm := nonneg_apply_and_apply_le_norm h fm (zeroAtInftyPosPart_nonneg (-f)) x
      have hUeq : U f x = U fp x - U fm x := by
        have hdecomp : f = fp - fm := (zeroAtInftyPosPart_sub_zeroAtInftyPosPart_neg f).symm
        conv_lhs => rw [hdecomp]
        simp [map_sub]
      have hfp_norm : ‖fp‖ ≤ ‖f‖ := norm_zeroAtInftyPosPart_le f
      have hfm_norm : ‖fm‖ ≤ ‖f‖ := (norm_zeroAtInftyPosPart_le (-f)).trans (norm_neg f).le
      have hupper : U f x ≤ ‖f‖ := by
        rw [hUeq]
        linarith [hfp.2, hfp_norm, hfm.1]
      have hlower : -‖f‖ ≤ U f x := by
        rw [hUeq]
        linarith [hfp.1, hfm.2, hfm_norm]
      exact abs_le.mpr ⟨hlower, hupper⟩

/-- [kallenberg2021], before Lemma 17.3: if `S` is compact, a Feller semigroup is conservative iff
`T_t 1 = 1` for all `t`. -/
theorem isConservativeSemigroup_iff_map_one [CompactSpace S] (hT : IsFellerSemigroup T) :
    IsConservativeSemigroup T ↔ ∀ t (f : C₀(S, ℝ)), (∀ x, f x = 1) → ∀ x, T t f x = 1 := by
  let one : C₀(S, ℝ) :=
    ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (ContinuousMap.const S (1 : ℝ))
  have hone_apply : ∀ y, one y = 1 := by
    intro y
    simp [one]
  constructor
  · intro hcons t f hf x
    have hf_one : f = one := by
      ext y
      exact hf y
    rw [hf_one]
    have hle : T t one x ≤ 1 :=
      (hcons t x).1 ⟨one, fun y => le_of_eq (hone_apply y), rfl⟩
    have hupper : T t one x ∈
        upperBounds {r | ∃ f : C₀(S, ℝ), (∀ y, f y ≤ 1) ∧ T t f x = r} := by
      rintro r ⟨g, hg, rfl⟩
      have hnonneg : ∀ y, 0 ≤ (one - g) y := by
        intro y
        change 0 ≤ one y - g y
        rw [hone_apply y]
        have := hg y
        linarith
      have hpos := hT.nonneg t (one - g) hnonneg x
      have hsub : T t (one - g) x = T t one x - T t g x := by
        simp [map_sub]
      rw [hsub] at hpos
      linarith
    have hge : 1 ≤ T t one x := (hcons t x).2 hupper
    exact le_antisymm hle hge
  · intro h t x
    refine ⟨?_, ?_⟩
    · rintro r ⟨g, hg, rfl⟩
      have hnonneg : ∀ y, 0 ≤ (one - g) y := by
        intro y
        change 0 ≤ one y - g y
        rw [hone_apply y]
        have := hg y
        linarith
      have hpos := hT.nonneg t (one - g) hnonneg x
      have hsub : T t (one - g) x = T t one x - T t g x := by
        simp [map_sub]
      have hone := h t one hone_apply x
      rw [hsub, hone] at hpos
      linarith
    · intro b hb
      exact hb ⟨one, fun y => le_of_eq (hone_apply y), h t one hone_apply x⟩

/-- Check of `semigroupGenerator`: `f` is in the domain and `A f = g` iff `h⁻¹ (T_h f - f) → g` in
norm as `h ↓ 0`. -/
theorem mem_graph_semigroupGenerator_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : ℝ≥0 → E →L[ℝ] E) (f g : E) :
    (f, g) ∈ (semigroupGenerator U).graph ↔
      Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (U h f - f)) (𝓝[>] 0) (𝓝 g) := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, hyf, hyg⟩
    change (y : E) = f at hyf
    change (semigroupGenerator U) y = g at hyg
    have hy_mem : f ∈ (semigroupGenerator U).domain := by
      rw [← hyf]
      exact y.2
    have hy_val : y = ⟨f, hy_mem⟩ := Subtype.ext hyf
    have hval : (semigroupGenerator U) ⟨f, hy_mem⟩ = g := by
      rw [← hy_val, hyg]
    change hy_mem.choose = g at hval
    simpa [hval] using hy_mem.choose_spec
  · rintro h
    have hmem : f ∈ (semigroupGenerator U).domain := ⟨g, h⟩
    refine ⟨⟨f, hmem⟩, rfl, ?_⟩
    change hmem.choose = g
    exact tendsto_nhds_unique hmem.choose_spec h

/-- Check of `expSemigroup`: on a Banach space, `e^{t A} = ∑_n (t^n / n!) A^n`, with convergence in
the operator norm. -/
theorem hasSum_expSemigroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (t : ℝ≥0) :
    HasSum (fun n : ℕ ↦ ((t : ℝ) ^ n / n.factorial) • A ^ n) (expSemigroup A t) := by
  rw [expSemigroup]
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℝ) • A)
  refine HasSum.congr_fun h fun n => ?_
  rw [smul_pow (t : ℝ) A n, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

/-- Check: the identity semigroup has generator `0`, with the whole space as domain. -/
theorem semigroupGenerator_id :
    semigroupGenerator (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(S, ℝ)) = 0 := by
  apply LinearPMap.ext
  · apply eq_top_iff.mpr
    intro f _
    rw [mem_domain_semigroupGenerator_iff]
    refine ⟨0, ?_⟩
    simp
  · intro x hx hg
    have hgraph : (x, (0 : C₀(S, ℝ))) ∈
        (semigroupGenerator (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(S, ℝ))).graph := by
      rw [mem_graph_semigroupGenerator_iff]
      simp
    rw [LinearPMap.mem_graph_iff] at hgraph
    rcases hgraph with ⟨y, hyval, hyval0⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyval
    rw [← hy_eq, hyval0]
    simp

/-- Check of `PositiveMaximumPrinciple`: if `S` is not empty, a multiple `c I` of the identity
satisfies the positive-maximum principle iff `c ≤ 0`. -/
theorem positiveMaximumPrinciple_smul_id_iff [LocallyCompactSpace S] [T2Space S] [Nonempty S]
    (c : ℝ) :
    ((c • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤).PositiveMaximumPrinciple ↔ c ≤ 0 := by
  constructor
  · intro h
    obtain ⟨x0⟩ := ‹Nonempty S›
    rcases exists_continuous_one_zero_of_isCompact (s := {x0}) (t := ∅)
        isCompact_singleton isClosed_empty (Set.disjoint_empty _) with ⟨f, hf1, -, hfcomp, hfrange⟩
    let F : C₀(S, ℝ) :=
      { toFun := f
        continuous_toFun := f.continuous
        zero_at_infty' := hfcomp.is_zero_at_infty }
    have hF_x0 : F x0 = 1 := by
      simpa [F] using hf1 (Set.mem_singleton x0)
    have hF_le : ∀ y, F y ≤ 1 := fun y => (hfrange y).2
    have hF_nonneg_x0 : 0 ≤ F x0 := by rw [hF_x0]; norm_num
    have hF_max : ∀ y, F y ≤ F x0 := fun y => by rw [hF_x0]; exact hF_le y
    let A := (c • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤
    let Fd : A.domain := ⟨F, Submodule.mem_top⟩
    have hle : (A Fd) x0 ≤ 0 := h Fd x0 hF_nonneg_x0 hF_max
    have hcA : (A Fd) x0 = c := by
      simp [A, Fd, hF_x0]
    linarith
  · intro hc f x hfx _
    change c * (f : C₀(S, ℝ)) x ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg hc hfx

end Kallenberg.Internal.Feller
