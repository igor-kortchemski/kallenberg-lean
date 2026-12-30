/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
import Kallenberg.Internal.Process.KolmogorovChentsov
import Kallenberg.Internal.Conditioning.ProjectiveLimits
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-! # Auxiliary results ([kallenberg2021], 14.5 and the text after it)

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `lintegral_enorm_rpow_gaussianReal`: absolute moments of a centered Gaussian law, by scaling.
* `exists_holder_version`: a pre-Brownian motion has versions with Hölder paths, by
  [kallenberg2021], Theorem 4.23.
* `ae_forall_holderOnWith`: almost every path of a Brownian motion is Hölder continuous of every
  order `p < 1/2` on every bounded set.
* `isBrownianReal_iff`, `exists_brownianMotion`: the real case.
* `isBrownianVec_iff`, `isBrownianVec_linearIsometryEquiv`: the case of `ℝᵈ`. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

/-! ### Moments of Gaussian laws -/

/-- The absolute moments of `N(0, v)` are those of `N(0, 1)` times `v ^ (a / 2)`. -/
theorem lintegral_enorm_rpow_gaussianReal (v : ℝ≥0) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, ‖x‖ₑ ^ a ∂(gaussianReal 0 v) =
      (v : ℝ≥0∞) ^ (a / 2) * ∫⁻ x, ‖x‖ₑ ^ a ∂(gaussianReal 0 1) := by
  have h : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  have hs : ‖√(v : ℝ)‖ₑ = (v : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg v.coe_nonneg (by norm_num), ENNReal.ofReal_coe_nnreal]
  rw [h, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ha]
  rw [lintegral_const_mul _ (by fun_prop), hs, ← ENNReal.rpow_mul]
  congr 2
  ring

/-- The absolute moments of the standard Gaussian law are finite. -/
theorem lintegral_enorm_rpow_gaussianReal_ne_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, ‖x‖ₑ ^ a ∂(gaussianReal 0 1) ≠ ∞ := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := ENNReal.ofReal a)
    (by simpa using ha) ENNReal.ofReal_ne_top
    (IsGaussian.memLp_id (gaussianReal 0 1) (ENNReal.ofReal a) ENNReal.ofReal_ne_top).eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal ha.le] at h
  exact h.ne

/-! ### Hölder paths -/

/-- A function on `ℝ≥0` that is Hölder continuous of a positive order on bounded sets is continuous.
-/
theorem continuous_of_forall_holderOnWith {E : Type*} [PseudoMetricSpace E] {f : ℝ≥0 → E} {p : ℝ≥0}
    (hp : 0 < p) (h : ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p f A) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  obtain ⟨K, hK⟩ := h (Metric.ball t 1) Metric.isBounded_ball
  exact (hK.continuousOn hp).continuousAt (Metric.ball_mem_nhds t one_pos)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The absolute moments of the increments of a pre-Brownian motion: for `a ≥ 0`,
`E |B s - B t| ^ a = |s - t| ^ (a / 2) E |ξ| ^ a`, where `ξ` has law `N(0, 1)`. -/
theorem lintegral_edist_rpow_of_isPreBrownianReal {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {a : ℝ} (ha : 0 ≤ a) (s t : ℝ≥0) :
    ∫⁻ ω, edist (B s ω) (B t ω) ^ a ∂P =
      edist s t ^ (a / 2) * ∫⁻ x, ‖x‖ₑ ^ a ∂(gaussianReal 0 1) := by
  have h := (hB.hasLaw_sub s t).lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ a) (by fun_prop)
  rw [lintegral_enorm_rpow_gaussianReal _ ha] at h
  simp_rw [edist_eq_enorm_sub]
  exact h

/-- A pre-Brownian motion has, for each `n`, a version whose paths are Hölder continuous of every
order `p < (n + 1) / (2 (n + 2))` on every bounded set, by [kallenberg2021], Theorem 4.23. -/
theorem exists_holder_version [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (n : ℕ) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] B t) ∧
      ∀ ω, ∀ p : ℝ≥0, 0 < p → (p : ℝ) < ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) →
        ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ Y t ω) A := by
  let X : (Fin 1 → ℝ) → Ω → ℝ := fun x ↦ (hB.aemeasurable (x 0).toNNReal).mk _
  have hX (x) : Measurable (X x) := (hB.aemeasurable _).measurable_mk
  have hXB (x) : X x =ᵐ[P] B (x 0).toNNReal := (hB.aemeasurable _).ae_eq_mk.symm
  have ha : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
  have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmom : ∀ s t, ∫⁻ ω, edist (X s ω) (X t ω) ^ (2 * ((n : ℝ) + 2)) ∂P ≤
      (∫⁻ x, ‖x‖ₑ ^ (2 * ((n : ℝ) + 2)) ∂(gaussianReal 0 1)).toNNReal *
        edist s t ^ (((1 : ℕ) : ℝ) + ((n : ℝ) + 1)) := by
    intro s t
    have h1 : ∫⁻ ω, edist (X s ω) (X t ω) ^ (2 * ((n : ℝ) + 2)) ∂P =
        ∫⁻ ω, edist (B (s 0).toNNReal ω) (B (t 0).toNNReal ω) ^ (2 * ((n : ℝ) + 2)) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXB s, hXB t] with ω hs ht
      rw [hs, ht]
    have h2 : edist (s 0).toNNReal (t 0).toNNReal ≤ edist s t := by
      refine le_trans ?_ (edist_le_pi_edist s t 0)
      simpa using Real.lipschitzWith_toNNReal (s 0) (t 0)
    rw [h1, lintegral_edist_rpow_of_isPreBrownianReal hB ha.le,
      ENNReal.coe_toNNReal (lintegral_enorm_rpow_gaussianReal_ne_top ha), mul_comm]
    have e : 2 * ((n : ℝ) + 2) / 2 = ((1 : ℕ) : ℝ) + ((n : ℝ) + 1) := by push_cast; ring
    rw [e]
    gcongr
  obtain ⟨Y, hYm, hYX, hY⟩ :=
    Kallenberg.Internal.Process.exists_version_locally_holder_of_moment hX
      (fun s t ↦ (hX s).dist (hX t)) ha hb _ hmom
  let i : ℝ≥0 → Fin 1 → ℝ := fun t _ ↦ (t : ℝ)
  have hi : Isometry i := fun s t ↦ by
    simp only [i, edist_pi_const]
    rfl
  refine ⟨fun t ↦ Y (i t), fun t ↦ hYm _, fun t ↦ ?_, fun ω p hp hpn A hA ↦ ?_⟩
  · filter_upwards [hYX (i t), hXB (i t)] with ω h1 h2
    rw [h1, h2]
    simp [i]
  · obtain ⟨K, hK⟩ := hY ω p hp hpn (i '' A) (hi.lipschitzWith.isBounded_image hA)
    refine ⟨K, fun s hs t ht ↦ ?_⟩
    have := hK (i s) (Set.mem_image_of_mem i hs) (i t) (Set.mem_image_of_mem i ht)
    rwa [hi.edist_eq] at this

/-- [kallenberg2021], Theorem 14.5 (iii), for a given Brownian motion: almost every path is Hölder
continuous of every order `p < 1/2` on every bounded set, with one null set for all orders and all
bounded sets. -/
theorem ae_forall_holderOnWith [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ p : ℝ≥0, 0 < p → p < 1 / 2 →
      ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ B t ω) A := by
  choose Y _ hYB hY using fun n ↦ exists_holder_version hB.toIsPreBrownianReal n
  have hae : ∀ᵐ ω ∂P, ∀ n k : ℕ, Y n (TopologicalSpace.denseSeq ℝ≥0 k) ω =
      B (TopologicalSpace.denseSeq ℝ≥0 k) ω :=
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hYB n _
  filter_upwards [hae, hB.cont] with ω h1 h2 p hp hp2 A hA
  have heq (n : ℕ) : (fun t ↦ Y n t ω) = fun t ↦ B t ω := by
    have hc : Continuous fun t ↦ Y n t ω := by
      refine continuous_of_forall_holderOnWith (p := 1 / 8) (by positivity)
        (hY n ω (1 / 8) (by positivity) ?_)
      rw [lt_div_iff₀ (by positivity)]
      push_cast
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    exact Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hc h2
      (Set.forall_mem_range.2 fun k ↦ h1 n k)
  have hp2' : (p : ℝ) < 1 / 2 := by exact_mod_cast hp2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hp2')
  have hpn : (p : ℝ) < ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) := by
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have e : ((n : ℝ) + 1) / (2 * ((n : ℝ) + 2)) = 1 / 2 - 1 / (2 * ((n : ℝ) + 2)) := by
      field_simp
      ring
    have : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [e]
    linarith
  rw [← heq n]
  exact hY n ω p hp hpn A hA

/-! ### Real Brownian motion -/

/-- A pre-Brownian motion has stationary increments. -/
theorem hasStationaryIncrements_of_isPreBrownianReal {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) : HasStationaryIncrements B P := by
  intro s t h
  have e (r : ℝ≥0) : nndist (r + h).1 r.1 = h := by
    refine NNReal.eq ?_
    rw [coe_nndist, Real.dist_eq]
    change |((r + h : ℝ≥0) : ℝ) - r| = h
    rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]
  have h1 := hB.hasLaw_sub (s + h) s
  have h2 := hB.hasLaw_sub (t + h) t
  rw [e] at h1 h2
  exact h1.identDistrib h2

/-- [kallenberg2021], after Theorem 14.5: Mathlib's `IsBrownianReal` is the book's notion of
Brownian motion, a process with the properties of Theorem 14.5. The value at `0` is `0` almost
surely, and one null set serves all the orders `p < 1/2`. -/
theorem isBrownianReal_iff [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} :
    IsBrownianReal B P ↔
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧ HasStationaryIncrements B P ∧ HasIndepIncrements B P ∧
        (∀ t, HasLaw (B t) (gaussianReal 0 t) P) ∧
        ∀ᵐ ω ∂P, ∀ p : ℝ≥0, 0 < p → p < 1 / 2 →
          ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ B t ω) A := by
  refine ⟨fun hB ↦ ⟨hB.eval_zero_ae_eq_zero, hasStationaryIncrements_of_isPreBrownianReal
    hB.toIsPreBrownianReal, hB.hasIndepIncrements, hB.hasLaw_eval, ae_forall_holderOnWith hB⟩, ?_⟩
  rintro ⟨-, -, hindep, hlaw, hh⟩
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw hlaw hindep, ?_⟩
  filter_upwards [hh] with ω hω
  have h4 : (1 / 4 : ℝ≥0) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    norm_num
  exact continuous_of_forall_holderOnWith (p := 1 / 4) (by positivity) (hω _ (by positivity) h4)

/-- [kallenberg2021], Theorem 14.5 (Thiele, Bachelier, Wiener): there is a process `B` on `ℝ≥0` with
`B 0 = 0` that has stationary independent increments (i), such that `B t` has law `N(0, t)` for
every `t` (ii), and that is almost surely Hölder continuous of every order `p ∈ (0, 1/2)` on every
bounded set (iii). One null set serves all orders. -/
theorem exists_brownianMotion :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧
        HasStationaryIncrements B P ∧ HasIndepIncrements B P ∧
        (∀ t, HasLaw (B t) (gaussianReal 0 t) P) ∧
        ∀ᵐ ω ∂P, ∀ p : ℝ≥0, 0 < p → p < 1 / 2 →
          ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ B t ω) A := by
  obtain ⟨ρ, hρ, hlim⟩ := Kallenberg.Internal.Conditioning.exists_isProjectiveLimit
    (X := fun _ : ℝ≥0 ↦ ℝ) BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  have hX : IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) ρ :=
    ⟨fun I ↦ ⟨(Finset.measurable_restrict I).aemeasurable, hlim I⟩⟩
  obtain ⟨Y, hYm, hYX, hY⟩ := exists_holder_version hX 0
  have hYpre : IsPreBrownianReal Y ρ := hX.congr fun t ↦ (hYX t).symm
  have hB : IsBrownianReal (fun t ω ↦ Y t ω - Y 0 ω) ρ := by
    refine ⟨hYpre.congr fun t ↦ ?_, ae_of_all _ fun ω ↦ ?_⟩
    · filter_upwards [hYpre.eval_zero_ae_eq_zero] with ω hω
      rw [hω, sub_zero]
    · have : Continuous fun t ↦ Y t ω := by
        refine continuous_of_forall_holderOnWith (p := 1 / 8) (by positivity)
          (hY ω (1 / 8) (by positivity) ?_)
        push_cast
        norm_num
      exact this.sub continuous_const
  obtain ⟨-, h1, h2, h3, h4⟩ := isBrownianReal_iff.1 hB
  exact ⟨ℝ≥0 → ℝ, inferInstance, ρ, fun t ω ↦ Y t ω - Y 0 ω, hρ, fun t ↦ (hYm t).sub (hYm 0),
    fun ω ↦ sub_self _, h1, h2, h3, h4⟩

/-! ### Brownian motion in `ℝᵈ` -/

section Vec

variable {d : ℕ}

/-- The matrix `t I` is positive semidefinite for `t ≥ 0`. -/
theorem posSemidef_smul_one (t : ℝ≥0) :
    ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul t.2

/-- The characteristic function of `N(0, t I)`. -/
theorem charFun_multivariateGaussian_smul_one (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    charFun (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) x =
      Complex.exp (-(((t : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) / 2) := by
  rw [charFun_multivariateGaussian (posSemidef_smul_one t)]
  have : x.ofLp ⬝ᵥ ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x.ofLp = (t : ℝ) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    simp [dotProduct, sq]
  rw [this]
  simp [neg_div]

/-- The law `N(0, t I)` is the product of the laws `N(0, t)`. -/
theorem hasLaw_toLp_pi_gaussianReal (t : ℝ≥0) :
    HasLaw (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (Measure.pi fun _ ↦ gaussianReal 0 t) where
  map_eq := by
    apply Measure.ext_of_charFun
    ext x
    rw [charFun_pi, charFun_multivariateGaussian_smul_one, EuclideanSpace.real_norm_sq_eq]
    simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The law `N(0, t I)` is invariant under linear isometries. -/
theorem hasLaw_linearIsometryEquiv (t : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasLaw f (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) where
  aemeasurable := f.continuous.measurable.aemeasurable
  map_eq := by
    have hf : Measurable f := f.continuous.measurable
    apply Measure.ext_of_charFun
    ext x
    have h (y) : inner ℝ (f y) x = inner ℝ y (f.symm x) := by
      rw [← f.inner_map_map y (f.symm x), f.apply_symm_apply]
    rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
    simp_rw [h]
    rw [← charFun_apply, charFun_multivariateGaussian_smul_one, charFun_multivariateGaussian_smul_one,
      f.symm.norm_map]

/-- The coordinates of a Brownian motion in `ℝᵈ` form one real Gaussian process. -/
theorem isGaussianProcess_coord_of_isBrownianVec [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsGaussianProcess (fun (p : (_ : Fin d) × ℝ≥0) ω ↦ B p.2 ω p.1) P where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I.image Sigma.snd
    have h1 : HasGaussianLaw (fun ω (i : Fin d) ↦ J.restrict (fun t ↦ B t ω i)) P := by
      refine iIndepFun.hasGaussianLaw
        (fun i ↦ (hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw J) ?_
      exact hB.iIndepFun.comp (fun _ ↦ J.restrict) fun _ ↦ Finset.measurable_restrict J
    let L : (Fin d → J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x p := x p.1.1 ⟨p.1.2, Finset.mem_image_of_mem _ p.2⟩
        map_add' x y := by ext; simp
        map_smul' c x := by ext; simp }
    exact h1.map L

/-- A Brownian motion in `ℝᵈ` has independent increments. -/
theorem hasIndepIncrements_of_isBrownianVec [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    HasIndepIncrements B P := by
  classical
  intro n t ht
  have hG := isGaussianProcess_coord_of_isBrownianVec hB
  have hm (i : Fin d) (s : ℝ≥0) : AEMeasurable (fun ω ↦ B s ω i) P :=
    (hB.isBrownianReal i).aemeasurable s
  have h : iIndepFun (fun (k : Fin n) ω (i : Fin d) ↦
      B (t k.succ) ω i - B (t k.castSucc) ω i) P := by
    refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (k : Fin n) (i : Fin d) ω ↦ B (t k.succ) ω i - B (t k.castSucc) ω i) ?_
      (fun k i ↦ (hm i _).sub (hm i _)) fun k l hkl i j ↦ ?_
    · refine hG.of_isGaussianProcess fun p ↦ ⟨{⟨p.2, t p.1.succ⟩, ⟨p.2, t p.1.castSucc⟩},
        { toFun x := x ⟨⟨p.2, t p.1.succ⟩, by simp⟩ - x ⟨⟨p.2, t p.1.castSucc⟩, by simp⟩
          map_add' x y := by simp; ring
          map_smul' c x := by simp; ring }, fun ω ↦ by simp⟩
    · have hL (i : Fin d) (k : Fin n) :
          MemLp (fun ω ↦ B (t k.succ) ω i - B (t k.castSucc) ω i) 2 P :=
        ((hB.isBrownianReal i).isGaussianProcess.hasGaussianLaw_fun_sub).memLp_two
      refine IndepFun.covariance_eq_zero ?_ (hL i k) (hL j l)
      rcases eq_or_ne i j with rfl | hij
      · exact ((hB.isBrownianReal i).hasIndepIncrements n t ht).indepFun hkl
      · exact (hB.iIndepFun.indepFun hij).comp
          (φ := fun f : ℝ≥0 → ℝ ↦ f (t k.succ) - f (t k.castSucc))
          (ψ := fun f : ℝ≥0 → ℝ ↦ f (t l.succ) - f (t l.castSucc)) (by fun_prop) (by fun_prop)
  exact h.comp (fun _ ↦ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)))
    fun _ ↦ by fun_prop

/-- The value at time `t` of a Brownian motion in `ℝᵈ` has law `N(0, t I)`. -/
theorem hasLaw_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (t : ℝ≥0) :
    HasLaw (B t) (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have h : HasLaw (fun ω i ↦ B t ω i) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 t) P :=
    iIndepFun.hasLaw_pi (fun i ↦ (hB.isBrownianReal i).hasLaw_eval t)
      (hB.iIndepFun.comp (fun _ f ↦ f t) fun _ ↦ measurable_pi_apply t)
  exact (hasLaw_toLp_pi_gaussianReal t).comp h

/-- Check of `IsBrownianVec`: a process in `ℝᵈ` is a Brownian motion iff it has independent
increments, `B t` has law `N(0, t I)` for every `t`, and almost every path is continuous. -/
theorem isBrownianVec_iff [IsProbabilityMeasure P] {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsBrownianVec B P ↔
      HasIndepIncrements B P ∧
        (∀ t : ℝ≥0, HasLaw (B t)
          (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω := by
  refine ⟨fun hB ↦ ⟨hasIndepIncrements_of_isBrownianVec hB, hasLaw_of_isBrownianVec hB, ?_⟩, ?_⟩
  · filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).cont] with ω hω
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)
  rintro ⟨hindep, hlaw, hcont⟩
  have h0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    refine HasLaw.ae_eq_of_dirac ?_
    have := hlaw 0
    simpa [multivariateGaussian] using this
  have hG : IsGaussianProcess B P :=
    hindep.isGaussianProcess (fun t ↦ (hlaw t).hasGaussianLaw) h0
  have hGc : IsGaussianProcess (fun (p : (_ : Fin d) × ℝ≥0) ω ↦ B p.2 ω p.1) P :=
    hG.of_isGaussianProcess fun p ↦ ⟨{p.2},
      (EuclideanSpace.proj p.1).comp (ContinuousLinearMap.proj ⟨p.2, by simp⟩), fun ω ↦ by simp⟩
  have hL (i : Fin d) (t : ℝ≥0) : MemLp (fun ω ↦ B t ω i) 2 P :=
    (hGc.hasGaussianLaw_eval ⟨i, t⟩).memLp_two
  have hcov (i j : Fin d) (hij : i ≠ j) (s t : ℝ≥0) (hst : s ≤ t) :
      cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = 0 := by
    have h1 : cov[fun ω ↦ B s ω i, fun ω ↦ B s ω j; P] = 0 := by
      rw [(hlaw s).covariance_fun_comp (f := fun x ↦ x i) (g := fun x ↦ x j)
        (Measurable.aemeasurable (by fun_prop)) (Measurable.aemeasurable (by fun_prop)),
        covariance_eval_multivariateGaussian (posSemidef_smul_one s)]
      simp [hij]
    have h2 : cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j - B s ω j; P] = 0 := by
      refine IndepFun.covariance_eq_zero ?_ (hL i s) ((hL j t).sub (hL j s))
      exact (hindep.indepFun_eval_sub zero_le hst h0).comp
        (φ := fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
        (ψ := fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (by fun_prop) (by fun_prop)
    rw [covariance_fun_sub_right (hL i s) (hL j t) (hL j s), h1, sub_zero] at h2
    exact h2
  refine ⟨fun i ↦ ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) ?_, ?_⟩, ?_⟩
  · have := (measurePreserving_eval_multivariateGaussian (μ := 0) (posSemidef_smul_one t)
      (i := i)).fun_comp_hasLaw (hlaw t)
    simpa using this
  · exact hindep.map (EuclideanSpace.proj (𝕜 := ℝ) i)
  · filter_upwards [hcont] with ω hω
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω
  · refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero
      (X := fun (i : Fin d) (t : ℝ≥0) ω ↦ B t ω i) hGc (fun i t ↦ (hL i t).aemeasurable)
      fun i j hij s t ↦ ?_
    rcases le_total s t with hst | hst
    · exact hcov i j hij s t hst
    · rw [covariance_comm]
      exact hcov j i hij.symm t s hst

/-- [kallenberg2021], after Theorem 14.5: a Brownian motion in `ℝᵈ` is transformed into a Brownian
motion by every linear isometry. -/
theorem isBrownianVec_linearIsometryEquiv [IsProbabilityMeasure P] {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsBrownianVec (fun t ω ↦ f (B t ω)) P := by
  obtain ⟨h1, h2, h3⟩ := isBrownianVec_iff.1 hB
  refine isBrownianVec_iff.2 ⟨h1.map' (f := f) f.continuous.measurable,
    fun t ↦ (hasLaw_linearIsometryEquiv t f).fun_comp (h2 t), ?_⟩
  filter_upwards [h3] with ω hω
  exact f.continuous.comp hω

end Vec

end Kallenberg.Internal.Brownian
