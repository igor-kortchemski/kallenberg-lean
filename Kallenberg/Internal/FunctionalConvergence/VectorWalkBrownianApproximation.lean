/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.InterpolatedWalkConvergence
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.LimitTheorems.Convergence
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.LimitTheorems.NullArrays
public import Kallenberg.InfinitelyDivisible.Basic
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum

/-! # Auxiliary results: approximation of random walks in ℝ^d by Brownian motions on one extension

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.VectorWalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Gaussian laws -/

section Gaussian

variable {d : ℕ}

/-- The one-dimensional projections of the law `N(0, S)`. -/
private lemma hasLaw_inner_multivariateGaussian {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun x ↦ inner ℝ x u) (gaussianReal 0 (u.ofLp ⬝ᵥ S.mulVec u.ofLp).toNNReal) (multivariateGaussian 0 S) where
  aemeasurable := by fun_prop
  map_eq := by
    refine Measure.ext_of_charFun (funext fun r ↦ ?_)
    have h1 : charFun ((multivariateGaussian 0 S).map fun x ↦ inner ℝ x u) r = charFun (multivariateGaussian 0 S) (r • u) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      simp only [real_inner_smul_right, Complex.ofReal_mul]
    rw [h1, charFun_multivariateGaussian hS, charFun_gaussianReal]
    simp only [inner_zero_right, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      Real.coe_toNNReal _ (show 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp by simpa using hS.dotProduct_mulVec_nonneg u.ofLp)]
    push_cast
    ring_nf

/-- The image of `N(0, t I)` by a matrix `σ` is `N(0, t σ σᵀ)`. -/
private lemma hasLaw_toEuclideanLin_multivariateGaussian (σ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) :
    HasLaw (Matrix.toEuclideanLin σ) (multivariateGaussian 0 ((t : ℝ) • (σ * σ.transpose)))
      (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hc : Continuous (Matrix.toEuclideanLin σ) := LinearMap.continuous_of_finiteDimensional _
  refine ⟨hc.measurable.aemeasurable, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  have hS : (σ * σ.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose σ
  have hin (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (Matrix.toEuclideanLin σ x) u = inner ℝ x (WithLp.toLp 2 (σ.transpose.mulVec u.ofLp)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h1 : charFun ((multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))).map (Matrix.toEuclideanLin σ)) u =
      charFun (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) (WithLp.toLp 2 (σ.transpose.mulVec u.ofLp)) := by
    rw [charFun_apply, integral_map hc.measurable.aemeasurable (by fun_prop), charFun_apply]
    simp only [hin]
  rw [h1, charFun_multivariateGaussian (Matrix.PosSemidef.one.smul t.coe_nonneg),
    charFun_multivariateGaussian (hS.smul t.coe_nonneg)]
  congr 3
  · simp
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u.ofLp σ, Matrix.mulVec_transpose]

end Gaussian

/-! ### Blocks of arrays with i.i.d. rows -/

section Blocks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}

private lemma tendsto_natCast_mul_of_div {k : ℕ → ℕ} (hm : Tendsto m atTop atTop) {t : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 t)) {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto (fun n ↦ (m n : ℝ) * a n) atTop (𝓝 b)) :
    Tendsto (fun n ↦ (k n : ℝ) * a n) atTop (𝓝 (t * b)) := by
  refine (hk.mul ha).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with n hn
  have : (m n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private lemma tendsto_natCast_mul_zero_of_div {k : ℕ → ℕ} (hm : Tendsto m atTop atTop) {t : ℝ}
    (hk : Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 t)) {a : ℕ → ℝ≥0∞} (ha : Tendsto (fun n ↦ (m n : ℝ≥0∞) * a n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (k n : ℝ≥0∞) * a n) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := exists_nat_gt t
  have h1 : Tendsto (fun n ↦ (T : ℝ≥0∞) * ((m n : ℝ≥0∞) * a n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ha (Or.inr (ENNReal.natCast_ne_top T))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hm.eventually_gt_atTop 0, hk.eventually_lt_const hT] with n hn hn'
  have hn0 : (0 : ℝ) < m n := by exact_mod_cast hn
  have h2 : k n ≤ T * m n := by
    have := (div_lt_iff₀ hn0).1 hn'
    exact_mod_cast this.le
  rw [← mul_assoc]
  gcongr
  exact_mod_cast h2

/-- In an array of real variables with i.i.d. rows, if the sums over `m n` terms converge to
`N(0, c)` and `k n / m n → t`, then the sums over `k n` terms converge to `N(0, t c)`. -/
private lemma tendstoInDistribution_sum_range_gaussianReal {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {η : ℕ → ℕ → Ω → ℝ}
    (hη : ∀ n j, Measurable (η n j)) (hindep : ∀ n, iIndepFun (η n) P) (hident : ∀ n j, IdentDistrib (η n j) (η n 0) P P)
    (hnull : Tendsto (fun n ↦ ∫⁻ ω, min ‖η n 0 ω‖ₑ 1 ∂P) atTop (𝓝 0)) (hm : Tendsto m atTop atTop) {c c' t : ℝ≥0}
    {Z₁ : Ω₁ → ℝ} (hZ₁ : Measurable Z₁) (hl₁ : HasLaw Z₁ (gaussianReal 0 c) P₁)
    {Z₂ : Ω₂ → ℝ} (hZ₂ : Measurable Z₂) (hl₂ : HasLaw Z₂ (gaussianReal 0 c') P₂) (hc : c' = t * c)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (m n), η n j ω) atTop Z₁ (fun _ ↦ P) P₁)
    {k : ℕ → ℕ} (hk : Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ))) :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), η n j ω) atTop Z₂ (fun _ ↦ P) P₂ := by
  have harr (l : ℕ → ℕ) : IsNullArray (fun n (j : Fin (l n)) ↦ η n j) P := by
    refine ⟨fun n j ↦ hη n j, fun n ↦ (hindep n).precomp Fin.val_injective, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnull (fun _ ↦ zero_le) fun n ↦ iSup_le fun j ↦ ?_
    exact ((hident n j).comp (u := fun x : ℝ ↦ min ‖x‖ₑ 1) (by fun_prop)).lintegral_eq.le
  have htr (n j : ℕ) : IdentDistrib ({ω | |η n j ω| ≤ 1}.indicator (η n j)) ({ω | |η n 0 ω| ≤ 1}.indicator (η n 0)) P P :=
    (hident n j).comp (u := {x : ℝ | |x| ≤ 1}.indicator id)
      (measurable_id.indicator (measurableSet_le (by fun_prop) measurable_const))
  have h1 (l : ℕ → ℕ) (ε : ℝ) (n : ℕ) : ∑ j : Fin (l n), P {ω | ε < |η n j ω|} = l n * P {ω | ε < |η n 0 ω|} := by
    refine (Finset.sum_congr rfl (g := fun _ ↦ P {ω | ε < |η n 0 ω|}) fun (j : Fin (l n)) _ ↦
      (hident n j).measure_mem_eq (s := {x | ε < |x|}) (measurableSet_lt measurable_const (by fun_prop))).trans ?_
    simp
  have h2 (l : ℕ → ℕ) (n : ℕ) : ∑ j : Fin (l n), ∫ ω, {ω | |η n j ω| ≤ 1}.indicator (η n j) ω ∂P =
      l n * ∫ ω, {ω | |η n 0 ω| ≤ 1}.indicator (η n 0) ω ∂P := by
    refine (Finset.sum_congr rfl fun (j : Fin (l n)) _ ↦ (htr n j).integral_eq).trans ?_
    simp
  have h3 (l : ℕ → ℕ) (n : ℕ) : ∑ j : Fin (l n), Var[{ω | |η n j ω| ≤ 1}.indicator (η n j); P] =
      l n * Var[{ω | |η n 0 ω| ≤ 1}.indicator (η n 0); P] := by
    refine (Finset.sum_congr rfl fun (j : Fin (l n)) _ ↦ (htr n j).variance_eq).trans ?_
    simp
  simp only [Finset.sum_range] at h ⊢
  obtain ⟨ha, hb, hv⟩ := (Kallenberg.tendstoInDistribution_gaussian_iff (harr m) hZ₁ hl₁).1 h
  refine (Kallenberg.tendstoInDistribution_gaussian_iff (harr k) hZ₂ hl₂).2 ⟨fun ε hε ↦ ?_, ?_, ?_⟩
  · have := ha ε hε
    simp only [h1] at this ⊢
    exact tendsto_natCast_mul_zero_of_div hm hk this
  · simp only [h2] at hb ⊢
    simpa using tendsto_natCast_mul_of_div hm hk hb
  · simp only [h3] at hv ⊢
    simpa [hc] using tendsto_natCast_mul_of_div hm hk hv

/-- In an array of random vectors in `ℝ^d` with i.i.d. rows, if the sums over `m n` terms converge
in distribution to `N(0, S)`, where `m n → ∞`, and if `k n / m n → t`, then the sums over `k n`
terms converge in distribution to `N(0, t S)`. No moments are assumed. This is the hypothesis of
`tendstoInDistribution_interpolation_of_rowwise_iid`. -/
theorem tendstoInDistribution_sum_range_of_rowwise_iid {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    {ζ : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hindep : ∀ n, iIndepFun (ζ n) P)
    (hident : ∀ n j, IdentDistrib (ζ n j) (ζ n 0) P P) (hm : Tendsto m atTop atTop)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (m n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P)
      (multivariateGaussian 0 S)) (k : ℕ → ℕ) (t : ℝ≥0) (hk : Tendsto (fun n ↦ (k n : ℝ) / m n) atTop (𝓝 (t : ℝ))) :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) atTop (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P)
      (multivariateGaussian 0 ((t : ℝ) • S)) := by
  have hζ (n j : ℕ) : AEMeasurable (ζ n j) P := (hident n j).aemeasurable_fst
  -- measurable versions
  let ξ (n j : ℕ) : Ω → EuclideanSpace ℝ (Fin d) := (hζ n j).mk (ζ n j)
  have hξ (n j : ℕ) : Measurable (ξ n j) := (hζ n j).measurable_mk
  have hζξ (n j : ℕ) : ζ n j =ᵐ[P] ξ n j := (hζ n j).ae_eq_mk
  have hξi (n : ℕ) : iIndepFun (ξ n) P := (hindep n).congr (hζξ n)
  have hξd (n j : ℕ) : IdentDistrib (ξ n j) (ξ n 0) P P :=
    ((IdentDistrib.of_ae_eq (hζ n j) (hζξ n j)).symm.trans (hident n j)).trans (IdentDistrib.of_ae_eq (hζ n 0) (hζξ n 0))
  have hsum (l : ℕ → ℕ) (n : ℕ) : (fun ω ↦ ∑ j ∈ Finset.range (l n), ζ n j ω) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.range (l n), ξ n j ω := by
    filter_upwards [ae_all_iff.2 (hζξ n)] with ω hω
    exact Finset.sum_congr rfl fun j _ ↦ hω j
  have h' := h.congr (hsum m) .rfl
  refine TendstoInDistribution.congr (fun n ↦ (hsum k n).symm) .rfl ?_
  -- the array is null
  have hnull : Tendsto (fun n ↦ ∫⁻ ω, min ‖ξ n 0 ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
    have htight := isTightMeasureSet_range_map_of_tendstoInDistribution h'
    simp only [Finset.sum_range] at htight
    have harr : IsIIDArray (fun n (j : Fin (m n)) ↦ ξ n j) P :=
      ⟨fun n j ↦ hξ n j, fun n ↦ (hξi n).precomp Fin.val_injective, fun n i j ↦ (hξd n i).trans (hξd n j).symm, hm⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (harr.isNullArray_of_isTightMeasureSet htight).tendsto_iSup_lintegral (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    exact le_iSup (fun j : Fin (m n) ↦ ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) ⟨0, hn⟩
  have hSt : ((t : ℝ) • S).PosSemidef := hS.smul t.coe_nonneg
  refine (Kallenberg.cramer_wold_projections (fun n ↦ Finset.measurable_fun_sum _ fun j _ ↦ hξ n j) measurable_id).2 fun u ↦ ?_
  have hproj := h'.continuous_comp (g := fun x ↦ inner ℝ x u) (by fun_prop)
  simp only [Function.comp_def, sum_inner, id_eq] at hproj ⊢
  refine tendstoInDistribution_sum_range_gaussianReal (η := fun n j ω ↦ inner ℝ (ξ n j ω) u) (fun n j ↦ by fun_prop)
    (fun n ↦ (hξi n).comp (fun _ x ↦ inner ℝ x u) fun _ ↦ by fun_prop)
    (fun n j ↦ (hξd n j).comp (u := fun x ↦ inner ℝ x u) (by fun_prop)) ?_ hm (by fun_prop) (hasLaw_inner_multivariateGaussian hS u)
    (by fun_prop) (hasLaw_inner_multivariateGaussian hSt u) ?_ hproj hk
  · have h1 : Tendsto (fun n ↦ (‖u‖ₑ + 1) * ∫⁻ ω, min ‖ξ n 0 ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hnull (Or.inr (by finiteness : ‖u‖ₑ + 1 ≠ ∞))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun ω ↦ ?_
    have h2 : ‖(inner ℝ (ξ n 0 ω) u : ℝ)‖ₑ ≤ ‖ξ n 0 ω‖ₑ * ‖u‖ₑ := by
      simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    rcases le_total ‖ξ n 0 ω‖ₑ 1 with h3 | h3
    · rw [min_eq_left h3]
      refine (min_le_left _ _).trans (h2.trans ?_)
      rw [mul_comm]
      gcongr
      exact le_self_add
    · rw [min_eq_right h3, mul_one]
      exact (min_le_right _ _).trans le_add_self
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Real.toNNReal_mul t.coe_nonneg, Real.toNNReal_coe]

end Blocks

/-! ### The interpolated path of a sequence -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear interpolation of the sequence `x`, with steps of length `1 / n`, translated to start
at `0`. -/
private noncomputable def interpolatedPath (n : ℕ) (x : ℕ → E) : C(ℝ≥0, E) :=
  ⟨_, continuous_interpolation_mul (fun k ↦ x (k + 1) - x k) n⟩

private lemma interpolatedPath_apply (n : ℕ) (x : ℕ → E) (t : ℝ≥0) : interpolatedPath n x t =
    ∑ k ∈ Finset.range ⌊n * t⌋₊, (x (k + 1) - x k) + ((n * t : ℝ) - ⌊n * t⌋₊) • (x (⌊n * t⌋₊ + 1) - x ⌊n * t⌋₊) := rfl

/-- The interpolated path takes the values of the sequence at the multiples of `1 / n`. -/
private lemma interpolatedPath_natCast_div {n : ℕ} (hn : 0 < n) {x : ℕ → E} (hx : x 0 = 0) (k : ℕ) :
    interpolatedPath n x (k / n : ℝ≥0) = x k := by
  have h : (n : ℝ≥0) * (k / n) = k := mul_div_cancel₀ _ (by exact_mod_cast hn.ne')
  have h' : (n : ℝ) * ((k / n : ℝ≥0) : ℝ) = k := by exact_mod_cast h
  rw [interpolatedPath_apply, h, h', Nat.floor_natCast, sub_self, zero_smul, add_zero, Finset.sum_range_sub, hx, sub_zero]

private lemma measurable_interpolatedPath [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n : ℕ) :
    Measurable (interpolatedPath (E := E) n) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  simp only [interpolatedPath_apply]
  fun_prop

/-- If the interpolated paths converge locally uniformly, then so do the step paths. -/
private lemma tendsto_runningSup_sub_of_tendsto_interpolatedPath {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {x : ℕ → ℕ → E}
    (hx : ∀ n, x n 0 = 0) {g : C(ℝ≥0, E)} (h : Tendsto (fun n ↦ interpolatedPath (m n) (x n)) atTop (𝓝 g)) (t : ℝ≥0) :
    Tendsto (fun n ↦ ⨆ s ≤ t, ‖x n ⌊m n * s⌋₊ - g s‖ₑ) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have he : 0 < (e : ℝ) := by exact_mod_cast he
  have h1 := Metric.tendstoUniformlyOn_iff.1
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 h (Set.Icc 0 t) isCompact_Icc) (e / 2) (half_pos he)
  obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 t) g.continuous.continuousOn) (e / 2) (half_pos he)
  have h2 : Tendsto (fun n ↦ (1 : ℝ) / m n) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hm).const_div_atTop 1
  filter_upwards [h1, h2.eventually_lt_const hδ, hm.eventually_gt_atTop 0] with n hn1 hn2 hn0
  refine (iSup₂_le fun s hs ↦ ?_).trans heε.le
  have hn0' : (0 : ℝ) < m n := by exact_mod_cast hn0
  have h3 : ((⌊m n * s⌋₊ : ℕ) : ℝ) ≤ m n * s := by exact_mod_cast Nat.floor_le (zero_le (a := m n * s))
  have h4 : (m n * s : ℝ) < (⌊m n * s⌋₊ : ℕ) + 1 := by exact_mod_cast Nat.lt_floor_add_one (m n * s)
  let r : ℝ≥0 := (⌊m n * s⌋₊ : ℕ) / m n
  have hr : (r : ℝ) = (⌊m n * s⌋₊ : ℕ) / (m n : ℝ) := by simp [r]
  have h5 : (r : ℝ) ≤ s := by
    rw [hr, div_le_iff₀ hn0']
    linarith
  have h6 : (s : ℝ) - r < δ := by
    refine lt_of_le_of_lt ?_ hn2
    rw [hr, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0']
    linarith
  have hrt : r ∈ Set.Icc 0 t := ⟨zero_le, (show r ≤ s by exact_mod_cast h5).trans hs⟩
  have h7 := hn1 r hrt
  have h8 := hg r hrt s ⟨zero_le, hs⟩ (by rwa [dist_comm, NNReal.dist_eq, abs_of_nonneg (by linarith)])
  rw [interpolatedPath_natCast_div hn0 (hx n), dist_comm] at h7
  have h9 : ‖x n ⌊m n * s⌋₊ - g s‖ ≤ e := by
    rw [← dist_eq_norm]
    linarith [dist_triangle (x n ⌊m n * s⌋₊) (g r) (g s)]
  rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal h9

omit [NormedSpace ℝ E] in
private lemma isRightContinuous_natFloor_mul (n : ℕ) (x : ℕ → E) : IsRightContinuous fun s : ℝ≥0 ↦ x ⌊n * s⌋₊ := by
  intro s
  have h1 : (n * s : ℝ≥0) < ⌊n * s⌋₊ + 1 := Nat.lt_floor_add_one _
  have h2 : ∀ᶠ r in 𝓝 s, (n * r : ℝ≥0) < ⌊n * s⌋₊ + 1 :=
    (continuous_const_mul (n : ℝ≥0)).continuousAt.eventually_lt continuousAt_const h1
  refine (continuousWithinAt_const (b := x ⌊n * s⌋₊)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with r hr hsr
  have h3 : ⌊n * r⌋₊ = ⌊n * s⌋₊ := by
    refine le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt zero_le).2 (by exact_mod_cast hr))) (Nat.floor_mono ?_)
    exact mul_le_mul_right (Set.mem_Ioi.1 hsr).le _
  rw [h3]

omit [NormedSpace ℝ E] in
/-- The uniform distance on `[0, t]` between a step path and the image of a continuous path is a
measurable function of the pair. -/
private lemma measurable_iSup_enorm_sub [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (n : ℕ) {L : E → E}
    (hL : Continuous L) (t : ℝ≥0) :
    Measurable fun p : (ℕ → E) × C(ℝ≥0, E) ↦ ⨆ s ≤ t, ‖p.1 ⌊n * s⌋₊ - L (p.2 s)‖ₑ := by
  let M (s : ℝ≥0) (p : (ℕ → E) × C(ℝ≥0, E)) : ℝ := ‖p.1 ⌊n * s⌋₊ - L (p.2 s)‖
  have hM (s : ℝ≥0) : Measurable (M s) :=
    (((measurable_pi_apply _).comp measurable_fst).sub
      (hL.measurable.comp ((ContinuousMap.measurable_eval s).comp measurable_snd))).norm
  have h1 (p : (ℕ → E) × C(ℝ≥0, E)) : IsRightContinuous fun s ↦ M s p := fun s ↦
    ((isRightContinuous_natFloor_mul n p.1 s).sub (hL.comp p.2.continuous).continuousWithinAt).norm
  have h2 (p : (ℕ → E) × C(ℝ≥0, E)) : ⨆ s ≤ t, ‖p.1 ⌊n * s⌋₊ - L (p.2 s)‖ₑ =
      max ‖M t p‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖M (q : ℝ≥0) p‖ₑ) := by
    rw [← Kallenberg.Internal.StochasticCalculus.runningSup_eq_iSup_rat M p (h1 p) t]
    simp only [runningSup, M, enorm_norm]
  simp only [h2]
  exact (hM t).enorm.max (.iSup fun q ↦ .iSup fun _ ↦ (hM q).enorm)

end Path

/-! ### The approximation -/

/-- A random continuous path with the law of a Brownian path is a Brownian motion. -/
private lemma isBrownianVec_of_identDistrib {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {d : ℕ} {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    {W' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (h : IdentDistrib W W' P P') (hW' : IsBrownianVec (fun t ω ↦ W' ω t) P') :
    IsBrownianVec (fun t ω ↦ W ω t) P := by
  obtain ⟨h1, h2, -⟩ := Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hW'
  refine Kallenberg.Internal.Brownian.isBrownianVec_iff.2 ⟨fun n t ht ↦ ?_, fun t ↦ ?_, ae_of_all _ fun ω ↦ (W ω).continuous⟩
  · refine Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib (IdentDistrib.symm ?_) (h1 n t ht)
    exact h.comp (u := fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin n) ↦ w (t i.succ) - w (t i.castSucc))
      (measurable_pi_iff.2 fun i ↦ (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
  · have h3 := h.comp (ContinuousMap.measurable_eval t)
    exact ⟨h3.aemeasurable_fst, h3.map_eq.trans (h2 t).map_eq⟩

/-- The interpolated walks converge in distribution in `C(ℝ≥0, ℝ^d)` to the image by `σ` of a
Brownian motion. -/
private lemma tendstoInDistribution_interpolatedPath {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {m₀ : MeasurableSpace Ω₀} {P : Measure Ω}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P] [IsProbabilityMeasure P₀] {d : ℕ} {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ n, IsRandomWalk (X n) P) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (σ : Matrix (Fin d) (Fin d) ℝ)
    (hlim : TendstoInDistribution (fun n ↦ X n (m n)) atTop (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P)
      (multivariateGaussian 0 (σ * σ.transpose)))
    {W : Ω₀ → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P₀) (hW0 : ∀ ω, W ω 0 = 0)
    {L : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))} (hL : ∀ x, L x = Matrix.toEuclideanLin σ x) :
    TendstoInDistribution (fun n ω ↦ interpolatedPath (m n) fun k ↦ X n k ω) atTop (fun ω ↦ L.comp (W ω)) (fun _ ↦ P) P₀ := by
  have hS : (σ * σ.transpose).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose σ
  have hsum : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (m n), (X n (j + 1) ω - X n j ω)) atTop
      (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P) (multivariateGaussian 0 (σ * σ.transpose)) := by
    refine hlim.congr (fun n ↦ ?_) .rfl
    filter_upwards [(hX n).zero_ae] with ω hω
    rw [Finset.sum_range_sub fun j ↦ X n j ω, hω, sub_zero]
  have hσ : Measurable (Matrix.toEuclideanLin σ) := (LinearMap.continuous_of_finiteDimensional _).measurable
  refine tendstoInDistribution_interpolation_of_rowwise_iid hS (ζ := fun n j ω ↦ X n (j + 1) ω - X n j ω)
    (fun n ↦ (hX n).iIndepFun_step) (fun n ↦ (hX n).identDistrib_step) hm
    (tendstoInDistribution_sum_range_of_rowwise_iid hS (fun n ↦ (hX n).iIndepFun_step) (fun n ↦ (hX n).identDistrib_step) hm hsum)
    (fun n ↦ ae_of_all _ fun ω t ↦ interpolatedPath_apply _ _ t) (ae_of_all _ fun ω ↦ ?_) ?_ fun s t hst ↦ ?_
  · simp only [ContinuousMap.comp_apply, hW0, hL, map_zero]
  · simp only [ContinuousMap.comp_apply, hL]
    exact (Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hW).map' hσ
  · simp only [ContinuousMap.comp_apply, hL, ← map_sub]
    exact (hasLaw_toEuclideanLin_multivariateGaussian σ (t - s)).comp (Kallenberg.Internal.Brownian.hasLaw_sub_of_isBrownianVec hW hst)

/-- [kallenberg2021], Theorem 22.20, for walks that start at `0`: let `X 0, X 1, …` be random walks
in `ℝ^d` started at `0`, and `m n → ∞` integers such that `X n (m n)` converges in distribution to
`N(0, σ σᵀ)`, for a `d × d` matrix `σ`, which may be singular. On one extension of the probability
space there are Brownian motions `B n` in `ℝ^d` such that `sup_{s ≤ t} |X n [m_n s] - σ B^n_s| → 0`
in probability, for every `t`. -/
theorem exists_isBrownianVec_tendstoInMeasure_runningSup_of_isRandomWalk {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, IsRandomWalk (X n) P) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (σ : Matrix (Fin d) (Fin d) ℝ)
    (hlim : TendstoInDistribution (fun n ↦ X n (m n)) atTop (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P)
      (multivariateGaussian 0 (σ * σ.transpose))) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, IsBrownianVec (B n) P') ∧
        ∀ t, TendstoInMeasure P' (fun n ω ↦
          runningSup (fun s ω ↦ X n ⌊m n * s⌋₊ (π ω) - Matrix.toEuclideanLin σ (B n s ω)) t ω) atTop fun _ ↦ 0 := by
  have : PolishSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := polishSpace_continuousMap
  have : StandardBorelSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := standardBorelSpace_continuousMap
  let L : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨Matrix.toEuclideanLin σ, LinearMap.continuous_of_finiteDimensional _⟩
  -- measurable versions of the walks
  have hXm (n k : ℕ) : AEMeasurable (X n k) P := by
    obtain ⟨ξ, -, hξ, hsum⟩ := Kallenberg.Internal.RandomWalk.isRandomWalk_iff_exists_iid_sum.1 (hX n)
    refine (Finset.aemeasurable_fun_sum (Finset.range k) fun j _ ↦ (hξ j).aemeasurable_fst).congr ?_
    filter_upwards [hsum] with ω hω
    exact (hω k).symm
  let Y (n : ℕ) (ω : Ω) (k : ℕ) : EuclideanSpace ℝ (Fin d) := (hXm n k).mk (X n k) ω
  have hY (n : ℕ) : Measurable (Y n) := measurable_pi_iff.2 fun k ↦ (hXm n k).measurable_mk
  have hXY (n : ℕ) : ∀ᵐ ω ∂P, ∀ k, X n k ω = Y n ω k := ae_all_iff.2 fun k ↦ (hXm n k).ae_eq_mk
  have hY0 (n : ℕ) : ∀ᵐ ω ∂P, Y n ω 0 = 0 := by
    filter_upwards [hXY n, (hX n).zero_ae] with ω h1 h2
    rw [← h1, h2]
  -- a Brownian motion on a side space, and the coupling
  obtain ⟨Ω₀, m₀, P₀, B₀, hP₀, hB₀m, hB₀0, hB₀c, hB₀⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let W₀ (ω : Ω₀) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := ⟨fun t ↦ B₀ t ω, hB₀c ω⟩
  have hW₀ : Measurable W₀ := ContinuousMap.measurable_iff_eval.2 hB₀m
  have hconv : TendstoInDistribution (fun n ω ↦ interpolatedPath (m n) (Y n ω)) atTop (fun ω ↦ L.comp (W₀ ω)) (fun _ ↦ P) P₀ := by
    refine (tendstoInDistribution_interpolatedPath hX hm σ hlim (W := W₀) hB₀ hB₀0 (L := L) fun _ ↦ rfl).congr (fun n ↦ ?_) .rfl
    filter_upwards [hXY n] with ω hω
    simp only [hω]
  obtain ⟨Ω₁, m₁, P₁, ξ', ξ₀', hP₁, hξ', hξ₀', hid₀, hid, hae⟩ := Kallenberg.exists_coupling_comp_tendsto
    (S := (ℕ → EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (T := C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    (P := fun _ : ℕ ↦ P) (P₀ := P₀) (ξ := fun n ω ↦ (Y n ω, 0)) (ξ₀ := fun ω ↦ (0, W₀ ω))
    (f := fun n p ↦ interpolatedPath (m n) p.1) (f₀ := fun p ↦ L.comp p.2)
    (fun n ↦ (hY n).prodMk measurable_const) (measurable_const.prodMk hW₀)
    (fun n ↦ (measurable_interpolatedPath (m n)).comp measurable_fst)
    ((ContinuousMap.continuous_postcomp L).measurable.comp measurable_snd) hconv
  have hid' (n : ℕ) : IdentDistrib (Y n) (fun ω ↦ (ξ' n ω).1) P P₁ := ((hid n).comp measurable_fst).symm
  have hW : IdentDistrib (fun ω ↦ (ξ₀' ω).2) W₀ P₁ P₀ := hid₀.comp measurable_snd
  -- the transfer to one extension
  obtain ⟨Ω', m', P', π, η, hP', hπ, hπs, hη, hpair⟩ := exists_extension_transfer_seq (T := fun _ ↦ C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
    hY (ξ₀ := fun n ω ↦ (ξ' n ω).1) (fun n ↦ measurable_fst.comp (hξ' n)) (η₀ := fun _ ω ↦ (ξ₀' ω).2)
    (fun _ ↦ measurable_snd.comp hξ₀') hid'
  refine ⟨Ω', m', P', π, fun n t ω ↦ η n ω t, hP', hπ, hπs, fun n ↦ ?_, fun t ↦ ?_⟩
  · exact isBrownianVec_of_identDistrib (((hpair n).comp measurable_snd).trans hW) hB₀
  · let F (n : ℕ) (p : (ℕ → EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
      ⨆ s ≤ t, ‖p.1 ⌊m n * s⌋₊ - L (p.2 s)‖ₑ
    have hF (n : ℕ) : Measurable (F n) := measurable_iSup_enorm_sub (m n) L.continuous t
    -- convergence on the side space
    have h1 : TendstoInMeasure P₁ (fun n ω ↦ F n ((ξ' n ω).1, (ξ₀' ω).2)) atTop fun _ ↦ 0 := by
      refine Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_ae
        (fun n ↦ ((hF n).comp ((measurable_fst.comp (hξ' n)).prodMk (measurable_snd.comp hξ₀'))).aemeasurable) ?_
      have h2 (n : ℕ) : ∀ᵐ ω ∂P₁, (ξ' n ω).1 0 = 0 :=
        (hid' n).ae_snd (p := fun x ↦ x 0 = 0) (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const) (hY0 n)
      filter_upwards [hae, ae_all_iff.2 h2] with ω hω hω0
      exact tendsto_runningSup_sub_of_tendsto_interpolatedPath hm hω0 hω t
    rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr fun n ↦ ?_
    refine (((hpair n).comp (hF n)).measure_mem_eq (measurableSet_Ici (a := ε))).symm.trans (measure_congr ?_)
    filter_upwards [hπ.quasiMeasurePreserving.ae (hXY n)] with ω hω
    refine propext ?_
    change ε ≤ F n (Y n (π ω), η n ω) ↔ ε ≤ runningSup _ t ω
    simp only [F, runningSup, hω]
    rfl

end Kallenberg.Internal.FunctionalConvergence
