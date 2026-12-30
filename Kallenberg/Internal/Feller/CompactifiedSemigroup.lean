/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks

/-! # Auxiliary results ([kallenberg2021], 17.13: the compactified semigroup)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Compactification`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section CompactifiedSemigroup

variable {S : Type*} [TopologicalSpace S] [R1Space S]

/-- The compactified semigroup fixes the value at infinity. -/
private lemma compactifiedSemigroup_apply_infty (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0)
    (f : C₀(OnePoint S, ℝ)) :
    compactifiedSemigroup T t f OnePoint.infty = f OnePoint.infty :=
  (compactifiedSemigroup_apply T t f).1

/-- At a point of `S`, the compactified semigroup is the value at infinity plus the original
operator applied to the canonical vanishing-at-infinity part. -/
private lemma compactifiedSemigroup_apply_coe (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0)
    (f : C₀(OnePoint S, ℝ)) (x : S) :
    compactifiedSemigroup T t f (x : OnePoint S) =
      f OnePoint.infty + T t (f.toContinuousMap.toZeroAtInfty) x := rfl

/-- The compactified semigroup fixes the constant function `1`. -/
private lemma compactifiedSemigroup_one (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0) :
    compactifiedSemigroup T t (compactifiedOne S) = compactifiedOne S := by
  have hzero : (compactifiedOne S).toContinuousMap.toZeroAtInfty = 0 := by
    ext y
    change compactifiedOne S y - compactifiedOne S OnePoint.infty = 0
    simp [compactifiedOne_apply]
  ext z
  induction z using OnePoint.rec with
  | infty => simpa using compactifiedSemigroup_apply_infty T t (compactifiedOne S)
  | coe x =>
      rw [compactifiedSemigroup_apply_coe, hzero, map_zero]
      change 1 + 0 = 1
      ring

/-- The vanishing-at-infinity part of the compactified semigroup is obtained by applying the
original operator to the vanishing-at-infinity part. -/
theorem toZeroAtInfty_compactifiedSemigroup (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (t : ℝ≥0)
    (f : C₀(OnePoint S, ℝ)) :
    (compactifiedSemigroup T t f).toContinuousMap.toZeroAtInfty =
      T t (f.toContinuousMap.toZeroAtInfty) := by
  ext x
  change compactifiedSemigroup T t f (x : OnePoint S) -
      compactifiedSemigroup T t f OnePoint.infty = T t (f.toContinuousMap.toZeroAtInfty) x
  rw [compactifiedSemigroup_apply_coe, compactifiedSemigroup_apply_infty]
  ring

/-- Positivity of the compactified semigroup. -/
private lemma compactifiedSemigroup_nonneg {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) (t : ℝ≥0) (f : C₀(OnePoint S, ℝ))
    (hf : ∀ z, 0 ≤ f z) (z : OnePoint S) :
    0 ≤ compactifiedSemigroup T t f z := by
  induction z using OnePoint.rec with
  | infty =>
      rw [compactifiedSemigroup_apply_infty]
      exact hf OnePoint.infty
  | coe x =>
      rw [compactifiedSemigroup_apply_coe]
      set c : ℝ := f OnePoint.infty with hc_def
      have hc : 0 ≤ c := hf OnePoint.infty
      set g : C₀(S, ℝ) := f.toContinuousMap.toZeroAtInfty with hg_def
      let q : C₀(S, ℝ) := zeroAtInftyPosPart (-g)
      have hq_nonneg : ∀ y, 0 ≤ q y := zeroAtInftyPosPart_nonneg (-g)
      have hq_ge_neg : ∀ y, -g y ≤ q y := le_zeroAtInftyPosPart (-g)
      have hq_le_c : ∀ y, q y ≤ c := by
        intro y
        have hgy : g y = f (y : OnePoint S) - c := rfl
        have hneg : -g y ≤ c := by
          rw [hgy]
          linarith [hf (y : OnePoint S)]
        exact max_le hneg hc
      have hq_norm_le : ‖q‖ ≤ c := by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine (BoundedContinuousFunction.norm_le hc).2 fun y => ?_
        change ‖q y‖ ≤ c
        rw [Real.norm_eq_abs, abs_of_nonneg (hq_nonneg y)]
        exact hq_le_c y
      have hh_nonneg : ∀ y, 0 ≤ (g + q) y := by
        intro y
        change 0 ≤ g y + q y
        linarith [hq_ge_neg y]
      have hTg : 0 ≤ T t (g + q) x := hT.nonneg t (g + q) hh_nonneg x
      have hTadd : T t (g + q) x = T t g x + T t q x := by
        rw [map_add]
        rfl
      have hTq_le_c : T t q x ≤ c := by
        have h1 : T t q x ≤ ‖T t q x‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        have h2 : ‖T t q x‖ ≤ ‖(T t q).toBCF‖ := by
          simpa using (T t q).toBCF.norm_coe_le_norm x
        have h3 : ‖(T t q).toBCF‖ = ‖T t q‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm
        have h4 : ‖T t q‖ ≤ ‖T t‖ * ‖q‖ := (T t).le_opNorm q
        have h5 : ‖T t‖ * ‖q‖ ≤ 1 * c := by
          exact mul_le_mul (hT.norm_le_one t) hq_norm_le (norm_nonneg _) zero_le_one
        linarith
      have hlow : -c ≤ T t g x := by
        linarith [hTg, hTadd, hTq_le_c]
      linarith

/-- The compactified semigroup sends functions bounded by `1` to functions bounded by `1`. -/
private lemma compactifiedSemigroup_le_one {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) (t : ℝ≥0) (f : C₀(OnePoint S, ℝ))
    (hf : ∀ z, f z ≤ 1) (x : OnePoint S) :
    compactifiedSemigroup T t f x ≤ 1 := by
  have hdiff : ∀ z, 0 ≤ (compactifiedOne S - f) z := by
    intro z
    change 0 ≤ compactifiedOne S z - f z
    rw [compactifiedOne_apply]
    linarith [hf z]
  have hpos := compactifiedSemigroup_nonneg hT t (compactifiedOne S - f) hdiff x
  have hval : compactifiedSemigroup T t (compactifiedOne S - f) x =
      1 - compactifiedSemigroup T t f x := by
    rw [map_sub, compactifiedSemigroup_one]
    change compactifiedOne S x - compactifiedSemigroup T t f x =
      1 - compactifiedSemigroup T t f x
    rw [compactifiedOne_apply]
  rw [hval] at hpos
  linarith

/-- The compactified semigroup is a contraction in the uniform norm. -/
private lemma compactifiedSemigroup_norm_le_one {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) (t : ℝ≥0) :
    ‖compactifiedSemigroup T t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  set c : ℝ := ‖f‖ with hc_def
  have hnorm_z (z : OnePoint S) : ‖f z‖ ≤ c := by
    simpa using f.toBCF.norm_coe_le_norm z
  have hlo_z (z : OnePoint S) : -c ≤ f z := by
    have h := hnorm_z z
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).1
  have hhi_z (z : OnePoint S) : f z ≤ c := by
    have h := hnorm_z z
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).2
  have hupper : ∀ z, 0 ≤ (f + c • compactifiedOne S) z := by
    intro z
    change 0 ≤ f z + c * compactifiedOne S z
    rw [compactifiedOne_apply, mul_one]
    linarith [hlo_z z]
  have hlower : ∀ z, 0 ≤ (c • compactifiedOne S - f) z := by
    intro z
    change 0 ≤ c * compactifiedOne S z - f z
    rw [compactifiedOne_apply, mul_one]
    linarith [hhi_z z]
  have hTu := compactifiedSemigroup_nonneg hT t (f + c • compactifiedOne S) hupper
  have hTl := compactifiedSemigroup_nonneg hT t (c • compactifiedOne S - f) hlower
  have hTu_val (z : OnePoint S) :
      compactifiedSemigroup T t (f + c • compactifiedOne S) z =
        compactifiedSemigroup T t f z + c := by
    rw [map_add, map_smul, compactifiedSemigroup_one]
    change compactifiedSemigroup T t f z + c * compactifiedOne S z = _
    rw [compactifiedOne_apply, mul_one]
  have hTl_val (z : OnePoint S) :
      compactifiedSemigroup T t (c • compactifiedOne S - f) z =
        c - compactifiedSemigroup T t f z := by
    rw [map_sub, map_smul, compactifiedSemigroup_one]
    change c * compactifiedOne S z - compactifiedSemigroup T t f z = _
    rw [compactifiedOne_apply, mul_one]
  have hbound (z : OnePoint S) : ‖compactifiedSemigroup T t f z‖ ≤ c := by
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := hTu z
      rw [hTu_val] at this
      linarith
    · have := hTl z
      rw [hTl_val] at this
      linarith
  have hnorm : ‖compactifiedSemigroup T t f‖ ≤ c := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 hbound
  simpa [c] using hnorm

/-- Strong continuity at zero of the compactified semigroup. -/
private lemma compactifiedSemigroup_tendsto_zero {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) (f : C₀(OnePoint S, ℝ)) (z : OnePoint S) :
    Tendsto (fun t : ℝ≥0 => compactifiedSemigroup T t f z) (𝓝 0) (𝓝 (f z)) := by
  induction z using OnePoint.rec with
  | infty =>
      have hconst : (fun t : ℝ≥0 => compactifiedSemigroup T t f OnePoint.infty) =
          fun _ => f OnePoint.infty := by
        funext t
        exact compactifiedSemigroup_apply_infty T t f
      rw [hconst]
      exact tendsto_const_nhds
  | coe x =>
      have hfun : (fun t : ℝ≥0 => compactifiedSemigroup T t f (x : OnePoint S)) =
          fun t => f OnePoint.infty +
            T t (f.toContinuousMap.toZeroAtInfty) x := by
        funext t
        exact compactifiedSemigroup_apply_coe T t f x
      have hlim := (hT.tendsto_zero (f.toContinuousMap.toZeroAtInfty) x).const_add (f OnePoint.infty)
      have hval : f OnePoint.infty +
          (f.toContinuousMap.toZeroAtInfty) x = f (x : OnePoint S) := by
        change f OnePoint.infty + (f (x : OnePoint S) - f OnePoint.infty) = f (x : OnePoint S)
        ring
      rw [hfun]
      simpa [hval] using hlim

/-- The compactified semigroup is conservative. -/
private lemma compactifiedSemigroup_isConservative {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT : IsFellerSemigroup T) :
    IsConservativeSemigroup (compactifiedSemigroup T) := by
  intro t x
  let s : Set ℝ := {r | ∃ f : C₀(OnePoint S, ℝ), (∀ y, f y ≤ 1) ∧
    compactifiedSemigroup T t f x = r}
  refine IsGreatest.isLUB ⟨?_, ?_⟩
  · refine ⟨compactifiedOne S, ?_, ?_⟩
    · intro y
      rw [compactifiedOne_apply]
    · rw [compactifiedSemigroup_one, compactifiedOne_apply]
  · rintro r ⟨f, hf, rfl⟩
    exact compactifiedSemigroup_le_one hT t f hf x

/-- The compactified semigroup extends the original semigroup. -/
private lemma compactifiedSemigroup_extends (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (t : ℝ≥0) (f : C₀(S, ℝ)) :
    compactifiedSemigroup T t
        (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint) =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint := by
  let F : C₀(OnePoint S, ℝ) :=
    ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint
  ext z
  induction z using OnePoint.rec with
  | infty =>
      change compactifiedSemigroup T t F OnePoint.infty =
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint OnePoint.infty
      rw [compactifiedSemigroup_apply_infty]
      change f.toOnePoint OnePoint.infty = (T t f).toOnePoint OnePoint.infty
      simp
  | coe x =>
      change compactifiedSemigroup T t F (x : OnePoint S) =
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint (x : OnePoint S)
      rw [compactifiedSemigroup_apply_coe]
      have hF : F.toContinuousMap.toZeroAtInfty = f := by
        ext y
        change f.toOnePoint (y : OnePoint S) - f.toOnePoint OnePoint.infty = f y
        simp
      have hFinfty : F OnePoint.infty = 0 := by
        change f.toOnePoint OnePoint.infty = 0
        simp
      rw [hF, hFinfty, zero_add]
      change T t f x = (T t f).toOnePoint (x : OnePoint S)
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe]

end CompactifiedSemigroup

section MainResults

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [T2Space S] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], Lemma 17.13: for a Feller semigroup `T` on `C₀(S)`, the operators
`T̂_t f = f(Δ) + T_t (f - f(Δ))` form a conservative Feller semigroup on the space of continuous
functions on `S ∪ {Δ}`, and it extends `T`. -/
theorem isFellerSemigroup_compactifiedSemigroup (hT : IsFellerSemigroup T) :
    IsFellerSemigroup (compactifiedSemigroup T) ∧ IsConservativeSemigroup (compactifiedSemigroup T) ∧
      ∀ t (f : C₀(S, ℝ)), compactifiedSemigroup T t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint) =
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint := by
  have _ : LocallyCompactSpace S := inferInstance
  have _ : SecondCountableTopology S := inferInstance
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, compactifiedSemigroup_isConservative hT, ?_⟩
  · ext f z
    induction z using OnePoint.rec with
    | infty =>
        rw [compactifiedSemigroup_apply_infty]
        rfl
    | coe x =>
        rw [compactifiedSemigroup_apply_coe]
        have hg : T 0 (f.toContinuousMap.toZeroAtInfty) x =
            f.toContinuousMap.toZeroAtInfty x := by
          rw [hT.zero]
          rfl
        rw [hg]
        change f OnePoint.infty + (f (x : OnePoint S) - f OnePoint.infty) = f (x : OnePoint S)
        ring
  · intro s t
    ext f z
    induction z using OnePoint.rec with
    | infty =>
        rw [ContinuousLinearMap.comp_apply, compactifiedSemigroup_apply_infty]
        change f OnePoint.infty = compactifiedSemigroup T s (compactifiedSemigroup T t f) OnePoint.infty
        rw [compactifiedSemigroup_apply_infty, compactifiedSemigroup_apply_infty]
    | coe x =>
        rw [ContinuousLinearMap.comp_apply, compactifiedSemigroup_apply_coe]
        have hinner : compactifiedSemigroup T s (compactifiedSemigroup T t f) (x : OnePoint S) =
            (compactifiedSemigroup T t f) OnePoint.infty +
              T s ((compactifiedSemigroup T t f).toContinuousMap.toZeroAtInfty) x :=
          compactifiedSemigroup_apply_coe T s (compactifiedSemigroup T t f) x
        rw [hinner, compactifiedSemigroup_apply_infty,
          toZeroAtInfty_compactifiedSemigroup]
        have hadd : T (s + t) (f.toContinuousMap.toZeroAtInfty) x =
            T s (T t (f.toContinuousMap.toZeroAtInfty)) x := by
          rw [hT.add s t]
          rfl
        rw [hadd]
  · intro t f hf
    exact compactifiedSemigroup_nonneg hT t f hf
  · intro t
    exact compactifiedSemigroup_norm_le_one hT t
  · intro f z
    exact compactifiedSemigroup_tendsto_zero hT f z
  · intro t f
    exact compactifiedSemigroup_extends T t f

/-- If `V` is a conservative Feller semigroup on `C₀(OnePoint S)` extending `T`, then `V` fixes
the constant function `1`. -/
private lemma conservative_fixes_one {V : ℝ≥0 → C₀(OnePoint S, ℝ) →L[ℝ] C₀(OnePoint S, ℝ)}
    (hV : IsFellerSemigroup V) (hV' : IsConservativeSemigroup V) (t : ℝ≥0) :
    V t (compactifiedOne S) = compactifiedOne S := by
  have _ : LocallyCompactSpace S := inferInstance
  have _ : SecondCountableTopology S := inferInstance
  have _ : T2Space S := inferInstance
  ext z
  let s : Set ℝ := {r | ∃ f : C₀(OnePoint S, ℝ), (∀ y, f y ≤ 1) ∧ V t f z = r}
  have hlub : IsLUB s 1 := hV' t z
  have hle : V t (compactifiedOne S) z ≤ 1 := by
    apply hlub.1
    exact ⟨compactifiedOne S, fun y => by rw [compactifiedOne_apply], rfl⟩
  have hge : 1 ≤ V t (compactifiedOne S) z := by
    apply hlub.2
    intro r hr
    rcases hr with ⟨f, hf, rfl⟩
    have hdiff : ∀ y, 0 ≤ (compactifiedOne S - f) y := by
      intro y
      change 0 ≤ compactifiedOne S y - f y
      rw [compactifiedOne_apply]
      linarith [hf y]
    have hpos := hV.nonneg t (compactifiedOne S - f) hdiff z
    have hsub : V t (compactifiedOne S - f) z = V t (compactifiedOne S) z - V t f z := by
      rw [map_sub]
      rfl
    rw [hsub] at hpos
    linarith
  rw [compactifiedOne_apply]
  exact le_antisymm hle hge

/-- A supplement to [kallenberg2021], Lemma 17.13: the semigroup `T̂` is the only conservative
Feller semigroup on the space of continuous functions on `S ∪ {Δ}` which extends `T`. -/
theorem eq_compactifiedSemigroup
    {V : ℝ≥0 → C₀(OnePoint S, ℝ) →L[ℝ] C₀(OnePoint S, ℝ)} (hV : IsFellerSemigroup V)
    (hV' : IsConservativeSemigroup V)
    (hext : ∀ t (f : C₀(S, ℝ)), V t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toOnePoint) =
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t f).toOnePoint) :
    V = compactifiedSemigroup T := by
  have hone : ∀ t, V t (compactifiedOne S) = compactifiedOne S := fun t =>
    conservative_fixes_one hV hV' t
  funext t
  apply ContinuousLinearMap.ext
  intro f
  let g : C₀(S, ℝ) := f.toContinuousMap.toZeroAtInfty
  have hdecomp : f = (f OnePoint.infty) • compactifiedOne S +
      ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toOnePoint := by
    ext z
    induction z using OnePoint.rec with
    | infty =>
        change f OnePoint.infty =
          f OnePoint.infty * compactifiedOne S OnePoint.infty +
            ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toOnePoint OnePoint.infty
        rw [compactifiedOne_apply]
        change f OnePoint.infty = f OnePoint.infty * 1 + g.toOnePoint OnePoint.infty
        rw [ZeroAtInftyContinuousMap.toOnePoint_infty]
        ring
    | coe x =>
        change f (x : OnePoint S) =
          f OnePoint.infty * compactifiedOne S (x : OnePoint S) +
            ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toOnePoint (x : OnePoint S)
        rw [compactifiedOne_apply]
        change f (x : OnePoint S) = f OnePoint.infty * 1 + g.toOnePoint (x : OnePoint S)
        rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
        change f (x : OnePoint S) = f OnePoint.infty * 1 + (f (x : OnePoint S) - f OnePoint.infty)
        ring
  calc
    V t f = V t ((f OnePoint.infty) • compactifiedOne S +
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toOnePoint) := by
          conv_lhs => rw [hdecomp]
    _ = (f OnePoint.infty) • V t (compactifiedOne S) +
        V t (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty g.toOnePoint) := by
          rw [map_add, map_smul]
    _ = (f OnePoint.infty) • compactifiedOne S +
        ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t g).toOnePoint := by
          rw [hone t, hext t g]
    _ = compactifiedSemigroup T t f := by
      ext z
      induction z using OnePoint.rec with
      | infty =>
          change f OnePoint.infty * compactifiedOne S OnePoint.infty +
              ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t g).toOnePoint OnePoint.infty =
            compactifiedSemigroup T t f OnePoint.infty
          rw [compactifiedOne_apply, compactifiedSemigroup_apply_infty]
          change f OnePoint.infty * 1 + (T t g).toOnePoint OnePoint.infty = f OnePoint.infty
          rw [ZeroAtInftyContinuousMap.toOnePoint_infty]
          ring
      | coe x =>
          change f OnePoint.infty * compactifiedOne S (x : OnePoint S) +
              ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (T t g).toOnePoint (x : OnePoint S) =
            compactifiedSemigroup T t f (x : OnePoint S)
          rw [compactifiedOne_apply, compactifiedSemigroup_apply_coe]
          change f OnePoint.infty * 1 + (T t g).toOnePoint (x : OnePoint S) =
            f OnePoint.infty + T t g x
          rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
          ring

end MainResults

end Kallenberg.Internal.Feller
