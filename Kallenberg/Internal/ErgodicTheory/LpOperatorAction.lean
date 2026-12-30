/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp
public import Kallenberg.Internal.ErgodicTheory.LpContractionBounds
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Auxiliary results: The action on L^p, p < ∞: existence and uniqueness

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.L1LinftyContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-- The submodule of `L^p` of the functions that are also in `L¹`. -/
private def memLpSubmodule (p : ℝ≥0∞) (μ : Measure S) : Submodule ℝ (Lp ℝ p μ) where
  carrier := {g : Lp ℝ p μ | MemLp (g : S → ℝ) 1 μ}
  zero_mem' := by
    exact (MemLp.zero (p := 1) (μ := μ)).ae_eq (Lp.coeFn_zero ℝ p μ).symm
  add_mem' := by
    intro g h hg hh
    have hgh : ((g + h : Lp ℝ p μ) : S → ℝ) =ᵐ[μ] (g : S → ℝ) + (h : S → ℝ) := Lp.coeFn_add g h
    exact (hg.add hh).ae_eq hgh.symm
  smul_mem' := by
    intro c g hg
    have hcg : ((c • g : Lp ℝ p μ) : S → ℝ) =ᵐ[μ] c • (g : S → ℝ) := Lp.coeFn_smul c g
    exact (hg.const_smul c).ae_eq hcg.symm

private lemma denseRange_memLpSubmodule_subtype {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    DenseRange (memLpSubmodule (S := S) (μ := μ) p).subtype := by
  rw [DenseRange]
  change Dense (Set.range (Subtype.val : (memLpSubmodule (S := S) (μ := μ) p : Set (Lp ℝ p μ)) → Lp ℝ p μ))
  rw [Subtype.range_val]
  refine (Lp.simpleFunc.dense (E := ℝ) (μ := μ) hp).mono ?_
  intro g hg
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have h_simple_memLp :
      MemLp (Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc ℝ p μ) : S → ℝ) p μ :=
    Lp.simpleFunc.memLp ⟨g, hg⟩
  have h_int : Integrable (Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc ℝ p μ) : S → ℝ) μ :=
    (SimpleFunc.memLp_iff_integrable hp0 hp).mp h_simple_memLp
  have h_1 : MemLp (Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc ℝ p μ) : S → ℝ) 1 μ :=
    memLp_one_iff_integrable.mpr h_int
  have h_eq :
      (Lp.simpleFunc.toSimpleFunc (⟨g, hg⟩ : Lp.simpleFunc ℝ p μ) : S → ℝ) =ᵐ[μ] (g : S → ℝ) :=
    Lp.simpleFunc.toSimpleFunc_eq_toFun ⟨g, hg⟩
  exact h_1.ae_eq h_eq

private lemma continuous_abs_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (abs : Lp ℝ p μ → Lp ℝ p μ) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact norm_abs_sub_abs x y

private lemma abs_mem_memLpSubmodule {p : ℝ≥0∞}
    (x : memLpSubmodule (S := S) (μ := μ) p) :
    MemLp ((|(x : Lp ℝ p μ)| : Lp ℝ p μ) : S → ℝ) 1 μ := by
  have hx : MemLp (x.1 : S → ℝ) 1 μ := x.2
  have habs : MemLp (fun s => |(x.1 : S → ℝ) s|) 1 μ := hx.abs
  have hcoe : ((|(x : Lp ℝ p μ)| : Lp ℝ p μ) : S → ℝ) =ᵐ[μ]
      fun s => |(x.1 : S → ℝ) s| := Lp.coeFn_abs x.1
  exact habs.ae_eq hcoe.symm

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

private noncomputable def tpImage (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p μ) (hg : MemLp (g : S → ℝ) 1 μ) : Lp ℝ p μ :=
  have hTg : MemLp (T (MemLp.toLp (g : S → ℝ) hg) : S → ℝ) p μ := by
    have hle := eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 hT (Fact.out : (1 : ℝ≥0∞) ≤ p)
      (MemLp.toLp (g : S → ℝ) hg)
    have hg1 : eLpNorm (MemLp.toLp (g : S → ℝ) hg : S → ℝ) p μ = eLpNorm (g : S → ℝ) p μ :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp hg)
    rw [hg1] at hle
    exact lt_of_le_of_lt hle (Lp.eLpNorm_lt_top g)
  MemLp.toLp (T (MemLp.toLp (g : S → ℝ) hg) : S → ℝ) hTg

private lemma tpImage_coeFn (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (g : Lp ℝ p μ) (hg : MemLp (g : S → ℝ) 1 μ) :
    (tpImage hT g hg : S → ℝ) =ᵐ[μ] (T (MemLp.toLp (g : S → ℝ) hg) : S → ℝ) := by
  unfold tpImage
  exact MemLp.coeFn_toLp _

private noncomputable def lpVersionLinearMap (hT : IsPositiveL1LinftyContractionOnL1 T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    memLpSubmodule (S := S) (μ := μ) p →ₗ[ℝ] Lp ℝ p μ where
  toFun x := tpImage hT x.1 x.2
  map_add' x y := by
    apply Lp.ext
    have hg1_add : MemLp.toLp ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (x + y).2 =
        MemLp.toLp (x.1 : S → ℝ) x.2 + MemLp.toLp (y.1 : S → ℝ) y.2 := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (x + y).2,
        Lp.coeFn_add (MemLp.toLp (x.1 : S → ℝ) x.2) (MemLp.toLp (y.1 : S → ℝ) y.2),
        MemLp.coeFn_toLp x.2, MemLp.coeFn_toLp y.2, Lp.coeFn_add x.1 y.1] with s hxy hadd hx hy hxyadd
      calc (MemLp.toLp ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (x + y).2 : Lp ℝ 1 μ) s
          = ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) s := hxy
        _ = (x.1 : S → ℝ) s + (y.1 : S → ℝ) s := hxyadd
        _ = (MemLp.toLp (x.1 : S → ℝ) x.2 : Lp ℝ 1 μ) s +
              (MemLp.toLp (y.1 : S → ℝ) y.2 : Lp ℝ 1 μ) s := by rw [hx, hy]
        _ = ((MemLp.toLp (x.1 : S → ℝ) x.2 : Lp ℝ 1 μ) +
              (MemLp.toLp (y.1 : S → ℝ) y.2 : Lp ℝ 1 μ)) s := hadd.symm
    filter_upwards [tpImage_coeFn hT (x + y).1 (x + y).2,
      Lp.coeFn_add (tpImage hT x.1 x.2) (tpImage hT y.1 y.2),
      tpImage_coeFn hT x.1 x.2,
      tpImage_coeFn hT y.1 y.2,
      Lp.coeFn_add (T (MemLp.toLp (x.1 : S → ℝ) x.2) : Lp ℝ 1 μ)
        (T (MemLp.toLp (y.1 : S → ℝ) y.2) : Lp ℝ 1 μ)] with s h1 h2 h3 h4 h5
    have hTadd : (T (MemLp.toLp ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (x + y).2) : S → ℝ) s =
        (T (MemLp.toLp (x.1 : S → ℝ) x.2) : Lp ℝ 1 μ) s +
        (T (MemLp.toLp (y.1 : S → ℝ) y.2) : Lp ℝ 1 μ) s := by
      have hTeq : T (MemLp.toLp ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (x + y).2) =
          T (MemLp.toLp (x.1 : S → ℝ) x.2) + T (MemLp.toLp (y.1 : S → ℝ) y.2) := by
        rw [hg1_add, map_add]
      rw [show (T (MemLp.toLp ((x + y : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (x + y).2) : S → ℝ) s =
          ((T (MemLp.toLp (x.1 : S → ℝ) x.2) + T (MemLp.toLp (y.1 : S → ℝ) y.2) : Lp ℝ 1 μ) : S → ℝ) s from
        congrArg (fun u : Lp ℝ 1 μ => (u : S → ℝ) s) hTeq]
      exact h5
    rw [h1, h2]
    simp only [Pi.add_apply]
    rw [h3, h4, hTadd]
  map_smul' c x := by
    apply Lp.ext
    have hg1_smul : MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2 =
        c • MemLp.toLp (x.1 : S → ℝ) x.2 := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (c • x).2, Lp.coeFn_smul c (MemLp.toLp (x.1 : S → ℝ) x.2),
        MemLp.coeFn_toLp x.2, Lp.coeFn_smul c x.1] with s hcx hsmul hx hxsmul
      calc (MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2 : Lp ℝ 1 μ) s
          = ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) s := hcx
        _ = c * (x.1 : S → ℝ) s := hxsmul
        _ = c * (MemLp.toLp (x.1 : S → ℝ) x.2 : Lp ℝ 1 μ) s := by rw [hx]
        _ = (c • MemLp.toLp (x.1 : S → ℝ) x.2 : Lp ℝ 1 μ) s := hsmul.symm
    filter_upwards [tpImage_coeFn hT (c • x).1 (c • x).2,
      Lp.coeFn_smul c (tpImage hT x.1 x.2),
      tpImage_coeFn hT x.1 x.2,
      Lp.coeFn_smul c (T (MemLp.toLp (x.1 : S → ℝ) x.2) : Lp ℝ 1 μ)] with s h1 h2 h3 h4
    have hTsmul : (T (MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2) : S → ℝ) s =
        c * (T (MemLp.toLp (x.1 : S → ℝ) x.2) : Lp ℝ 1 μ) s := by
      have hTeq : T (MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2) =
          c • T (MemLp.toLp (x.1 : S → ℝ) x.2) := by
        rw [hg1_smul, map_smul]
      rw [show (T (MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2) : S → ℝ) s =
          ((c • T (MemLp.toLp (x.1 : S → ℝ) x.2) : Lp ℝ 1 μ) : S → ℝ) s from
        congrArg (fun u : Lp ℝ 1 μ => (u : S → ℝ) s) hTeq]
      exact h4
    rw [h1]
    change (T (MemLp.toLp ((c • x : memLpSubmodule (S := S) (μ := μ) p).1 : S → ℝ) (c • x).2) : Lp ℝ 1 μ) s =
      ((c • tpImage hT x.1 x.2 : Lp ℝ p μ) : S → ℝ) s
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h3, hTsmul]

private lemma norm_lpVersionLinearMap_apply_le (hT : IsPositiveL1LinftyContractionOnL1 T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : memLpSubmodule (S := S) (μ := μ) p) :
    ‖lpVersionLinearMap hT p x‖ ≤ ‖(x : Lp ℝ p μ)‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mpr
  calc eLpNorm ((lpVersionLinearMap hT p x : Lp ℝ p μ) : S → ℝ) p μ
      = eLpNorm ((tpImage hT x.1 x.2 : Lp ℝ p μ) : S → ℝ) p μ := rfl
    _ = eLpNorm (T (MemLp.toLp (x.1 : S → ℝ) x.2) : S → ℝ) p μ :=
        eLpNorm_congr_ae (tpImage_coeFn hT x.1 x.2)
    _ ≤ eLpNorm (MemLp.toLp (x.1 : S → ℝ) x.2 : S → ℝ) p μ :=
        eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 hT
          (Fact.out : (1 : ℝ≥0∞) ≤ p) _
    _ = eLpNorm (x.1 : S → ℝ) p μ := eLpNorm_congr_ae (MemLp.coeFn_toLp x.2)

section Public

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}

/-- If `Tp` is an `L^p` version of `T`, then for `f` in `L¹` and `g` in `L^p` that are equal
almost everywhere, their iterates under `T` and `Tp` are equal almost everywhere. -/
theorem IsLpVersion.iterate_ae_eq (hTp : IsLpVersion T Tp) {f : Lp ℝ 1 μ} {g : Lp ℝ p μ}
    (hfg : f =ᵐ[μ] g) (n : ℕ) : (T^[n] f : Lp ℝ 1 μ) =ᵐ[μ] (Tp^[n] g : Lp ℝ p μ) := by
  induction n with
  | zero => simpa using hfg
  | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hTp _ _ ih

/-- If `Tp` is an `L^p` version of `T`, then for `f` in `L¹` and `g` in `L^p` that are equal
almost everywhere, their Birkhoff sums under `T` and `Tp` are equal almost everywhere. -/
theorem IsLpVersion.birkhoffSum_ae_eq (hTp : IsLpVersion T Tp) {f : Lp ℝ 1 μ} {g : Lp ℝ p μ}
    (hfg : f =ᵐ[μ] g) (n : ℕ) :
    (birkhoffSum T id n f : Lp ℝ 1 μ) =ᵐ[μ] (birkhoffSum Tp id n g : Lp ℝ p μ) := by
  filter_upwards [ae_birkhoffSum_eq_sum (T := T) f, ae_birkhoffSum_eq_sum (T := Tp) g,
    ae_all_iff.2 fun k => IsLpVersion.iterate_ae_eq hTp hfg k] with s hsT hsTp hiter
  rw [hsT n, hsTp n]
  exact Finset.sum_congr rfl fun k _ => hiter k

/-- If `Tp` is an `L^p` version of `T`, then for `f` in `L¹` and `g` in `L^p` that are equal
almost everywhere, their Birkhoff averages under `T` and `Tp` are equal almost everywhere. -/
theorem IsLpVersion.birkhoffAverage_ae_eq (hTp : IsLpVersion T Tp) {f : Lp ℝ 1 μ} {g : Lp ℝ p μ}
    (hfg : f =ᵐ[μ] g) (n : ℕ) :
    (birkhoffAverage ℝ T id n f : Lp ℝ 1 μ) =ᵐ[μ] (birkhoffAverage ℝ Tp id n g : Lp ℝ p μ) := by
  have hsum := IsLpVersion.birkhoffSum_ae_eq hTp hfg n
  change ((n : ℝ)⁻¹ • birkhoffSum T id n f : Lp ℝ 1 μ) =ᵐ[μ]
    ((n : ℝ)⁻¹ • birkhoffSum Tp id n g : Lp ℝ p μ)
  filter_upwards [hsum, Lp.coeFn_smul ((n : ℝ)⁻¹) (birkhoffSum T id n f),
    Lp.coeFn_smul ((n : ℝ)⁻¹) (birkhoffSum Tp id n g)] with s hs h1 h2
  rw [h1, h2]
  simp only [Pi.smul_apply, smul_eq_mul, hs]

private lemma nonneg_of_memLpSubmodule (hT : IsPositiveL1LinftyContractionOnL1 T)
    (hTp : IsLpVersion T Tp) {x : memLpSubmodule (S := S) (μ := μ) p}
    (hx : 0 ≤ (x : Lp ℝ p μ)) : 0 ≤ Tp (x : Lp ℝ p μ) := by
  let g : Lp ℝ p μ := x.1
  have hg : MemLp (g : S → ℝ) 1 μ := x.2
  have hT_eq : T (MemLp.toLp (g : S → ℝ) hg) =ᵐ[μ] Tp g :=
    hTp (MemLp.toLp (g : S → ℝ) hg) g (MemLp.coeFn_toLp hg)
  have hnonneg_toLp : 0 ≤ MemLp.toLp (g : S → ℝ) hg := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [MemLp.coeFn_toLp hg, (Lp.coeFn_nonneg g).mpr hx] with s h1 h2
    rw [h1]
    exact h2
  have hTnonneg : 0 ≤ T (MemLp.toLp (g : S → ℝ) hg) :=
    hT.toIsPositiveLpContraction.nonneg _ hnonneg_toLp
  rw [← Lp.coeFn_nonneg] at hTnonneg ⊢
  filter_upwards [hTnonneg, hT_eq] with s h1 h2
  rw [← h2]
  exact h1

private lemma norm_tp_apply_le_of_memLpSubmodule (hT : IsPositiveL1LinftyContractionOnL1 T)
    (hTp : IsLpVersion T Tp) (x : memLpSubmodule (S := S) (μ := μ) p) :
    ‖Tp (x : Lp ℝ p μ)‖ ≤ ‖(x : Lp ℝ p μ)‖ := by
  have hTeq : T (MemLp.toLp (x.1 : S → ℝ) x.2) =ᵐ[μ] Tp (x.1 : Lp ℝ p μ) :=
    hTp (MemLp.toLp (x.1 : S → ℝ) x.2) x.1 (MemLp.coeFn_toLp x.2)
  rw [Lp.norm_def, Lp.norm_def]
  apply (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mpr
  calc eLpNorm (Tp (x.1 : Lp ℝ p μ) : S → ℝ) p μ
      = eLpNorm (T (MemLp.toLp (x.1 : S → ℝ) x.2) : S → ℝ) p μ :=
        eLpNorm_congr_ae hTeq.symm
    _ ≤ eLpNorm (MemLp.toLp (x.1 : S → ℝ) x.2 : S → ℝ) p μ :=
        eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 hT
          (Fact.out : (1 : ℝ≥0∞) ≤ p) _
    _ = eLpNorm (x.1 : S → ℝ) p μ := eLpNorm_congr_ae (MemLp.coeFn_toLp x.2)

/-- Under the condition on `L¹` alone, if `p < ∞` and `Tp` is an `L^p` version of `T`, then `Tp`
is a positive contraction of `L^p`. -/
theorem IsLpVersion.isPositiveLpContraction (hTp : IsLpVersion T Tp)
    (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞) :
    IsPositiveLpContraction Tp := by
  let D := memLpSubmodule (S := S) (μ := μ) p
  let e := D.subtype
  have hdense : DenseRange e := denseRange_memLpSubmodule_subtype hp
  constructor
  · intro g hg
    obtain ⟨z, hz_mem, hz_tendsto⟩ := mem_closure_iff_seq_limit.mp (hdense g)
    choose x hx using hz_mem
    have hx_tendsto : Tendsto (fun n => ((x n : D) : Lp ℝ p μ)) atTop (𝓝 g) := by
      have hx' : (fun n => ((x n : D) : Lp ℝ p μ)) = z := funext fun n => hx n
      rw [hx']
      exact hz_tendsto
    let y : ℕ → D := fun n => ⟨|(x n : Lp ℝ p μ)|, abs_mem_memLpSubmodule (x n)⟩
    have hy_tendsto : Tendsto (fun n => ((y n : D) : Lp ℝ p μ)) atTop (𝓝 g) := by
      have habs := (continuous_abs_lp (p := p) (μ := μ)).tendsto g |>.comp hx_tendsto
      have hbase : (fun n => ((y n : D) : Lp ℝ p μ)) =
          fun n => |((x n : D) : Lp ℝ p μ)| := rfl
      rw [hbase]
      simpa [Function.comp_def, abs_of_nonneg hg] using habs
    have hTp_tendsto : Tendsto (fun n => Tp ((y n : D) : Lp ℝ p μ)) atTop (𝓝 (Tp g)) :=
      (Tp.continuous.tendsto g).comp hy_tendsto
    exact ge_of_tendsto' hTp_tendsto fun n =>
      nonneg_of_memLpSubmodule hT hTp (abs_nonneg (x n : Lp ℝ p μ))
  · intro g
    obtain ⟨z, hz_mem, hz_tendsto⟩ := mem_closure_iff_seq_limit.mp (hdense g)
    choose x hx using hz_mem
    have hx_tendsto : Tendsto (fun n => ((x n : D) : Lp ℝ p μ)) atTop (𝓝 g) := by
      have hx' : (fun n => ((x n : D) : Lp ℝ p μ)) = z := funext fun n => hx n
      rw [hx']
      exact hz_tendsto
    have hsn : Tendsto (fun n => ‖Tp ((x n : D) : Lp ℝ p μ)‖) atTop (𝓝 ‖Tp g‖) :=
      ((Tp.continuous.tendsto g).comp hx_tendsto).norm
    have hsn' : Tendsto (fun n => ‖((x n : D) : Lp ℝ p μ)‖) atTop (𝓝 ‖g‖) := hx_tendsto.norm
    exact le_of_tendsto_of_tendsto' hsn hsn' fun n =>
      norm_tp_apply_le_of_memLpSubmodule hT hTp (x n)

/-- Under the condition on `L¹` alone, if `p < ∞` and `Tp` is an `L^p` version of `T`, then
`Tp u ≤ c` almost everywhere whenever `c ≥ 0` and `u ≤ c` almost everywhere. -/
theorem IsLpVersion.ae_map_le_of_ae_le (hTp : IsLpVersion T Tp)
    (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞)
    {u : Lp ℝ p μ} {c : ℝ} (hc : 0 ≤ c) (hu : ∀ᵐ s ∂μ, u s ≤ c) :
    ∀ᵐ s ∂μ, Tp u s ≤ c := by
  have hTp_pos : IsPositiveLpContraction Tp := IsLpVersion.isPositiveLpContraction hTp hT hp
  have hmono : Monotone Tp := (monotone_iff_map_nonneg Tp).2 hTp_pos.nonneg
  let v : Lp ℝ p μ := Lp.posPart u
  have hv_coe : (v : S → ℝ) =ᵐ[μ] fun s => max (u s) 0 := Lp.coeFn_posPart u
  have huv : u ≤ v := by
    rw [← Lp.coeFn_le]
    filter_upwards [hv_coe] with s hs
    rw [hs]
    exact le_max_left _ _
  have hTv_le_c : ∀ᵐ s ∂μ, Tp v s ≤ c := by
    let hmeas := Lp.aestronglyMeasurable v
    let f : S → ℝ := hmeas.mk v
    have hfmeas : Measurable f := hmeas.measurable_mk
    have hfv : f =ᵐ[μ] v := (hmeas.ae_eq_mk).symm
    have hf_mem : MemLp f p μ := (Lp.memLp v).ae_eq hfv.symm
    have hf_mem_icc : ∀ᵐ s ∂μ, f s ∈ Set.Icc (0 : ℝ) c := by
      filter_upwards [hfv, hv_coe, hu] with s hfs hv_s hu_s
      rw [hfs, hv_s]
      exact ⟨le_max_right _ _, max_le hu_s hc⟩
    let u_n : ℕ → SimpleFunc S ℝ := fun n =>
      SimpleFunc.approxOn f hfmeas (Set.Icc (0 : ℝ) c) 0 (by simp [hc]) n
    have hu_n_mem : ∀ n, ∀ s, u_n n s ∈ Set.Icc (0 : ℝ) c := fun n s =>
      SimpleFunc.approxOn_mem hfmeas (by simp [hc]) n s
    have hu_n_memLp_p : ∀ n, MemLp (u_n n : S → ℝ) p μ := fun n =>
      SimpleFunc.memLp_approxOn hfmeas hf_mem (y₀ := 0) (by simp [hc]) (MemLp.zero) n
    have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
    have hu_n_memLp_1 : ∀ n, MemLp (u_n n : S → ℝ) 1 μ := fun n =>
      memLp_one_iff_integrable.mpr
        ((SimpleFunc.memLp_iff_integrable hp0 hp).mp (hu_n_memLp_p n))
    let un_p : ℕ → Lp ℝ p μ := fun n => MemLp.toLp (u_n n : S → ℝ) (hu_n_memLp_p n)
    let un_1 : ℕ → Lp ℝ 1 μ := fun n => MemLp.toLp (u_n n : S → ℝ) (hu_n_memLp_1 n)
    have hTpun_le : ∀ n, ∀ᵐ s ∂μ, Tp (un_p n) s ≤ c := by
      intro n
      have hTp_eq_T : T (un_1 n) =ᵐ[μ] Tp (un_p n) := by
        refine hTp (un_1 n) (un_p n) ?_
        filter_upwards [MemLp.coeFn_toLp (hu_n_memLp_1 n),
          MemLp.coeFn_toLp (hu_n_memLp_p n)] with s h1 h2
        rw [h1, h2]
      have hun_1_le : ∀ᵐ s ∂μ, un_1 n s ≤ c := by
        filter_upwards [MemLp.coeFn_toLp (hu_n_memLp_1 n)] with s h1
        rw [h1]
        exact (hu_n_mem n s).2
      have hT_le : ∀ᵐ s ∂μ, T (un_1 n) s ≤ c :=
        Kallenberg.Internal.ErgodicTheory.ae_map_le_of_ae_le hT (un_1 n) hc hun_1_le
      filter_upwards [hT_le, hTp_eq_T] with s h1 h2
      rwa [h2] at h1
    have hconv_eLp : Tendsto (fun n => eLpNorm ((u_n n : S → ℝ) - f) p μ) atTop (𝓝 0) := by
      refine SimpleFunc.tendsto_approxOn_Lp_eLpNorm hfmeas (y₀ := 0) (by simp [hc]) hp ?_ ?_
      · filter_upwards [hf_mem_icc] with s hs
        exact subset_closure hs
      · simpa using hf_mem.eLpNorm_lt_top
    have hconv_un : Tendsto un_p atTop (𝓝 v) := by
      have hconv_toLp : Tendsto (fun n => MemLp.toLp (u_n n : S → ℝ) (hu_n_memLp_p n)) atTop
          (𝓝 (MemLp.toLp f hf_mem)) :=
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => (u_n n : S → ℝ)) hu_n_memLp_p f hf_mem).mpr
          hconv_eLp
      have hf_toLp_eq_v : MemLp.toLp f hf_mem = v := by
        apply Lp.ext
        exact (MemLp.coeFn_toLp hf_mem).trans hfv
      rwa [hf_toLp_eq_v] at hconv_toLp
    have hconv_Tp : Tendsto (fun n => Tp (un_p n)) atTop (𝓝 (Tp v)) :=
      (Tp.continuous.tendsto v).comp hconv_un
    have hTim : TendstoInMeasure μ (fun n => (Tp (un_p n) : S → ℝ)) atTop (Tp v : S → ℝ) :=
      tendstoInMeasure_of_tendsto_Lp hconv_Tp
    obtain ⟨ns, _, hns_ae⟩ := hTim.exists_seq_tendsto_ae
    have hall_le : ∀ᵐ s ∂μ, ∀ n, (Tp (un_p n) : S → ℝ) s ≤ c :=
      ae_all_iff.mpr hTpun_le
    filter_upwards [hall_le, hns_ae] with s hs_le hs_lim
    exact le_of_tendsto' hs_lim fun i => hs_le (ns i)
  have hTuv : Tp u ≤ Tp v := hmono huv
  filter_upwards [hTv_le_c, (Lp.coeFn_le (Tp u) (Tp v)).mpr hTuv] with s h1 h2
  exact h2.trans h1

/-- Under the condition on `L¹` alone, if `p < ∞` and `Tp` is an `L^p` version of `T`, then
`Tp^[n] u ≤ c` almost everywhere whenever `c ≥ 0` and `u ≤ c` almost everywhere. -/
theorem IsLpVersion.ae_iterate_map_le_of_ae_le (hTp : IsLpVersion T Tp)
    (hT : IsPositiveL1LinftyContractionOnL1 T) (hp : p ≠ ∞)
    {u : Lp ℝ p μ} {c : ℝ} (hc : 0 ≤ c) (hu : ∀ᵐ s ∂μ, u s ≤ c) (n : ℕ) :
    ∀ᵐ s ∂μ, (Tp^[n] u : Lp ℝ p μ) s ≤ c := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact IsLpVersion.ae_map_le_of_ae_le hTp hT hp hc ih

end Public

/-- [kallenberg2021], before Lemma 26.1: under the condition on `L¹` alone, for `1 ≤ p < ∞`,
the operator acts on `L^p` in exactly one way, and it is a positive contraction there. -/
theorem existsUnique_isLpVersion (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) :
    ∃ Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ, IsLpVersion T Tp ∧ IsPositiveLpContraction Tp ∧
      ∀ U : Lp ℝ p μ →L[ℝ] Lp ℝ p μ, IsLpVersion T U → U = Tp := by
  let D := memLpSubmodule (S := S) (μ := μ) p
  let e := D.subtype
  have hdense : DenseRange e := denseRange_memLpSubmodule_subtype hp
  let f : D →ₗ[ℝ] Lp ℝ p μ := lpVersionLinearMap (S := S) (μ := μ) (T := T) hT p
  have hf_norm : ∀ x : D, ‖f x‖ ≤ 1 * ‖e x‖ := fun x => by
    rw [one_mul]
    exact norm_lpVersionLinearMap_apply_le hT p x
  have hnorm : ∃ C, ∀ x : D, ‖f x‖ ≤ C * ‖e x‖ := ⟨1, hf_norm⟩
  let Tp : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := f.extendOfNorm e
  have hTp_eq : ∀ x : D, Tp (e x) = f x := fun x => LinearMap.extendOfNorm_eq hdense hnorm x
  have hIsLp : IsLpVersion T Tp := by
    intro f1 g hfg
    have hg_mem : MemLp (g : S → ℝ) 1 μ := (Lp.memLp f1).ae_eq hfg
    let gD : D := ⟨g, hg_mem⟩
    have hTp_g : Tp g = f gD := by
      have h := hTp_eq gD
      simpa [e, gD] using h
    have h1_eq : MemLp.toLp (g : S → ℝ) hg_mem = f1 := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp hg_mem, hfg.symm] with s h1 h2
      rw [h1, h2]
    have hTeq : T (MemLp.toLp (g : S → ℝ) hg_mem) = T f1 := by rw [h1_eq]
    have htp : (tpImage hT g hg_mem : S → ℝ) =ᵐ[μ] (T f1 : S → ℝ) := by
      rw [← hTeq]
      exact tpImage_coeFn hT g hg_mem
    rw [hTp_g]
    change (T f1 : S → ℝ) =ᵐ[μ] (f gD : S → ℝ)
    simpa [f, lpVersionLinearMap, gD] using htp.symm
  refine ⟨Tp, hIsLp, IsLpVersion.isPositiveLpContraction hIsLp hT hp, ?_⟩
  intro U hU
  have hU_eq : ∀ x : D, U (e x) = f x := by
    intro x
    have h1 : U (e x) =ᵐ[μ] T (MemLp.toLp (x.1 : S → ℝ) x.2) :=
      (hU (MemLp.toLp (x.1 : S → ℝ) x.2) (e x) (MemLp.coeFn_toLp x.2)).symm
    have h2 : (f x : S → ℝ) =ᵐ[μ] (T (MemLp.toLp (x.1 : S → ℝ) x.2) : S → ℝ) := by
      simpa [f, lpVersionLinearMap] using tpImage_coeFn hT x.1 x.2
    exact Lp.ext (h1.trans h2.symm)
  have hcont : Continuous (⇑U : Lp ℝ p μ → Lp ℝ p μ) := U.continuous
  have hcont' : Continuous (⇑Tp : Lp ℝ p μ → Lp ℝ p μ) := Tp.continuous
  have hfun : (⇑U : Lp ℝ p μ → Lp ℝ p μ) = ⇑Tp :=
    Continuous.ext_on hdense hcont hcont' fun y hy => by
      obtain ⟨x, rfl⟩ := hy
      exact (hU_eq x).trans (hTp_eq x).symm
  exact ContinuousLinearMap.ext (congrFun hfun)

end Kallenberg.Internal.ErgodicTheory
