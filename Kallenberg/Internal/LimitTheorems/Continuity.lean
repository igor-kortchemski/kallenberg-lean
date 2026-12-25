/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # Auxiliary results ([kallenberg2021], 6.3, 6.4, 6.23)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.CharacteristicFunctions`. -/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kallenberg.Internal.LimitTheorems

/-- On a bounded subset of a closed set, pointwise convergence of an equicontinuous family is
uniform, provided it holds throughout the closed set. -/
theorem tendstoUniformlyOn_of_equicontinuousOn_of_isBounded
    {ι X α : Type*} [PseudoMetricSpace X] [UniformSpace α] [ProperSpace X]
    {F : ι → X → α} {f : X → α} {l : Filter ι} [l.NeBot] {s t : Set X}
    (hs : Bornology.IsBounded s) (ht : IsClosed t) (hst : s ⊆ t)
    (hF : EquicontinuousOn F t) (h : ∀ x ∈ t, Tendsto (F · x) l (𝓝 (f x))) :
    TendstoUniformlyOn F f l s := by
  have hct : closure s ⊆ t := closure_minimal hst ht
  have hf : ContinuousOn f t :=
    Filter.Tendsto.continuousOn_of_equicontinuousOn h hF
  have hclose : ∀ x ∈ closure s, Tendsto (F · x) l (𝓝 (f x)) := by
    intro x hx
    let x' : t := ⟨x, hct hx⟩
    let s' : Set t := ((↑) : t → X) ⁻¹' s
    have hx' : x' ∈ closure s' := by
      rw [closure_subtype]
      have himg : ((↑) : t → X) '' s' = s := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · intro hy
          exact ⟨⟨y, hst hy⟩, hy, rfl⟩
      rwa [himg]
    have hc : IsClosed {y : t | Tendsto (F · (y : X)) l (𝓝 (f y))} :=
      ((equicontinuous_restrict_iff F).2 hF).isClosed_setOfPred_tendsto hf.domRestrict
    have hs' : s' ⊆ {y : t | Tendsto (F · (y : X)) l (𝓝 (f y))} := by
      intro y hy
      exact h y (hst hy)
    exact closure_minimal hs' hc hx'
  have huni : TendstoUniformlyOn F f l (closure s) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    apply UniformFun.tendsto_iff_tendstoUniformly.mp
    let _ : CompactSpace (closure s) := isCompact_iff_compactSpace.mp hs.isCompact_closure
    apply (((equicontinuous_restrict_iff F).2 (hF.mono hct)).tendsto_uniformFun_iff_pi l _).2
    rw [tendsto_pi_nhds]
    intro x
    exact hclose x x.property
  exact huni.mono subset_closure

/-- The normalized Haar measure as the volume on the unit additive circle (local to this file). -/
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Multivariate Fourier monomials are orthonormal under the normalized torus integral. -/
theorem UnitAddTorus_mFourierCoeff_mFourier {ι : Type*} [Fintype ι] (k n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier n) k = if k = n then 1 else 0 := by
  unfold UnitAddTorus.mFourierCoeff
  simpa only [ContinuousMap.inner_toLp, ← UnitAddTorus.mFourier_neg, smul_eq_mul,
    mul_comm] using (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) k n

/-- A multivariate Fourier coefficient is bounded by the supremum norm of the function. -/
theorem norm_UnitAddTorus_mFourierCoeff_le {ι : Type*} [Fintype ι]
    (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤ ‖f‖ := by
  calc
    ‖UnitAddTorus.mFourierCoeff f n‖ ≤
        ∫ t, ‖UnitAddTorus.mFourier (-n) t • f t‖ := norm_integral_le_integral_norm _
    _ = ∫ t, ‖f t‖ := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp [UnitAddTorus.mFourier, norm_prod]
    _ ≤ ∫ _, ‖f‖ := by
      exact integral_mono ((f.continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _) f.norm_coe_le_norm
    _ = ‖f‖ := by simp

/-- Fourier coefficients are additive for continuous functions on the torus. -/
theorem UnitAddTorus_mFourierCoeff_add {ι : Type*} [Fintype ι]
    (f g : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff ((f : UnitAddTorus ι → ℂ) + (g : UnitAddTorus ι → ℂ)) n =
      UnitAddTorus.mFourierCoeff f n + UnitAddTorus.mFourierCoeff g n := by
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [Pi.add_apply, smul_add]
  rw [integral_add]
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Fourier coefficients are additive on bundled continuous maps. -/
theorem UnitAddTorus_mFourierCoeff_add_continuousMap {ι : Type*} [Fintype ι]
    (f g : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (f + g) n =
      UnitAddTorus.mFourierCoeff f n + UnitAddTorus.mFourierCoeff g n := by
  have h : ((f + g : C(UnitAddTorus ι, ℂ)) : UnitAddTorus ι → ℂ) =
      (f : UnitAddTorus ι → ℂ) + (g : UnitAddTorus ι → ℂ) := by
    ext x
    simp
  rw [h]
  exact UnitAddTorus_mFourierCoeff_add f g n

/-- Fourier coefficients are subtractive for continuous functions on the torus. -/
theorem UnitAddTorus_mFourierCoeff_sub {ι : Type*} [Fintype ι]
    (f g : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff ((f : UnitAddTorus ι → ℂ) - (g : UnitAddTorus ι → ℂ)) n =
      UnitAddTorus.mFourierCoeff f n - UnitAddTorus.mFourierCoeff g n := by
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [Pi.sub_apply, smul_sub]
  rw [integral_sub]
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((UnitAddTorus.mFourier (-n)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Fourier coefficients are subtractive on bundled continuous maps. -/
theorem UnitAddTorus_mFourierCoeff_sub_continuousMap {ι : Type*} [Fintype ι]
    (f g : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (f - g) n =
      UnitAddTorus.mFourierCoeff f n - UnitAddTorus.mFourierCoeff g n := by
  have h : ((f - g : C(UnitAddTorus ι, ℂ)) : UnitAddTorus ι → ℂ) =
      (f : UnitAddTorus ι → ℂ) - (g : UnitAddTorus ι → ℂ) := by
    ext x
    simp
  rw [h]
  exact UnitAddTorus_mFourierCoeff_sub f g n

/-- Fourier coefficients commute with complex scalar multiplication. -/
theorem UnitAddTorus_mFourierCoeff_smul {ι : Type*} [Fintype ι]
    (c : ℂ) (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (c • f) n = c • UnitAddTorus.mFourierCoeff f n := by
  unfold UnitAddTorus.mFourierCoeff
  simp_rw [ContinuousMap.smul_apply, smul_comm (UnitAddTorus.mFourier (-n) _)]
  exact integral_smul _ _

/-- Fourier coefficients commute with real scalar multiplication. -/
theorem UnitAddTorus_mFourierCoeff_real_smul {ι : Type*} [Fintype ι]
    (c : ℝ) (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (c • f) n = c • UnitAddTorus.mFourierCoeff f n := by
  exact UnitAddTorus_mFourierCoeff_smul (c : ℂ) f n

/-- Fourier coefficients commute with finite sums of continuous functions. -/
theorem UnitAddTorus_mFourierCoeff_sum {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (f : κ → C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ k ∈ s, (f k : UnitAddTorus ι → ℂ)) n =
      ∑ k ∈ s, UnitAddTorus.mFourierCoeff (f k) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UnitAddTorus.mFourierCoeff]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have hs : (∑ x ∈ s, (f x : UnitAddTorus ι → ℂ)) =
        ((∑ x ∈ s, f x : C(UnitAddTorus ι, ℂ)) : UnitAddTorus ι → ℂ) := by
      ext x
      simp
    rw [hs, UnitAddTorus_mFourierCoeff_add, ← hs, ih, Finset.sum_insert hk]

/-- Fourier coefficients commute with finite sums of bundled continuous maps. -/
theorem UnitAddTorus_mFourierCoeff_sum_continuousMap {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (f : κ → C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff
      (((∑ k ∈ s, f k) : C(UnitAddTorus ι, ℂ)) : UnitAddTorus ι → ℂ) n =
      ∑ k ∈ s, UnitAddTorus.mFourierCoeff (f k) n := by
  have h : ((∑ k ∈ s, f k : C(UnitAddTorus ι, ℂ)) : UnitAddTorus ι → ℂ) =
      ∑ k ∈ s, (f k : UnitAddTorus ι → ℂ) := by
    ext x
    simp
  rw [h]
  exact UnitAddTorus_mFourierCoeff_sum s f n

/-- Coordinatewise `2π`-periodicity allows simultaneous integer-period shifts in all coordinates. -/
theorem apply_add_sum_single_int_mul_two_pi {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hper : ∀ x i, f (x + EuclideanSpace.single i (2 * Real.pi)) = f x)
    (x : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    f (x + ∑ i, EuclideanSpace.single i ((n i : ℝ) * (2 * Real.pi))) = f x := by
  classical
  have hcoord (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) (m : ℤ) :
      f (z + EuclideanSpace.single i ((m : ℝ) * (2 * Real.pi))) = f z := by
    let g : ℝ → ℝ := fun t ↦ f (z + EuclideanSpace.single i t)
    have hg : Function.Periodic g (2 * Real.pi) := by
      intro t
      change f (z + EuclideanSpace.single i (t + 2 * Real.pi)) = f (z + EuclideanSpace.single i t)
      rw [show z + EuclideanSpace.single i (t + 2 * Real.pi) =
        (z + EuclideanSpace.single i t) + EuclideanSpace.single i (2 * Real.pi) by
          ext j
          by_cases hji : j = i <;> simp [EuclideanSpace.single, hji, add_assoc]]
      exact hper _ i
    have h := hg.int_mul m 0
    simp only [g, zero_add] at h
    change f (z + EuclideanSpace.single i ((m : ℝ) * (2 * Real.pi))) =
      f (z + EuclideanSpace.single i 0) at h
    rwa [show EuclideanSpace.single i (0 : ℝ) = 0 by
      ext j
      simp [EuclideanSpace.single, PiLp.single], add_zero] at h
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc, ih]
    exact hcoord x i (n i)

/-- A bounded continuous extension of the positive exponential which is the identity on `(0, 1]`. -/
noncomputable def boundedExp (x : ℝ) : ℝ :=
  let z := Real.exp x
  if z ≤ 1 then z else 2 - z⁻¹

/-- The bounded exponential is continuous. -/
theorem continuous_boundedExp : Continuous boundedExp := by
  unfold boundedExp
  apply continuous_if _ Real.continuous_exp.continuousOn
    (continuous_const.sub (Real.continuous_exp.inv₀ fun x ↦ Real.exp_ne_zero x)).continuousOn
  intro x hx
  have he : Real.exp x = 1 := by
    have hx' : x = 0 := by
      have hs : {x : ℝ | Real.exp x ≤ 1} = Set.Iic 0 := by
        ext y
        simp [Real.exp_le_one_iff]
      rwa [hs, frontier_Iic] at hx
    simp [hx']
  norm_num [he]

/-- The bounded exponential is positive. -/
theorem boundedExp_pos (x : ℝ) : 0 < boundedExp x := by
  unfold boundedExp
  dsimp only
  split_ifs with h
  · exact Real.exp_pos x
  · have h' : 1 < Real.exp x := lt_of_not_ge h
    have hi : (Real.exp x)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr h'
    linarith

/-- The bounded exponential is bounded by two. -/
theorem boundedExp_le_two (x : ℝ) : boundedExp x ≤ 2 := by
  unfold boundedExp
  dsimp only
  split_ifs with h
  · linarith
  · exact sub_le_self _ (by positivity)

/-- The bounded exponential agrees with the exponential for nonpositive arguments. -/
theorem boundedExp_of_nonpos {x : ℝ} (hx : x ≤ 0) : boundedExp x = Real.exp x := by
  simp [boundedExp, Real.exp_le_one_iff.mpr hx]

/-- The bounded exponential is injective on the whole real line. -/
theorem boundedExp_injective : Function.Injective boundedExp := by
  intro x y hxy
  let zx := Real.exp x
  let zy := Real.exp y
  have hzx : 0 < zx := Real.exp_pos x
  have hzy : 0 < zy := Real.exp_pos y
  have hzx1 : 0 < zx⁻¹ := inv_pos.mpr hzx
  have hzy1 : 0 < zy⁻¹ := inv_pos.mpr hzy
  by_cases hx : zx ≤ 1 <;> by_cases hy : zy ≤ 1
  · have he : zx = zy := by simpa [boundedExp, hx, hy, zx, zy] using hxy
    exact Real.exp_injective he
  · have hy' : 1 < zy := lt_of_not_ge hy
    have hi : zy⁻¹ < 1 := (inv_lt_one₀ hzy).mpr hy'
    have he : zx = 2 - zy⁻¹ := by simpa [boundedExp, hx, hy, zx, zy] using hxy
    linarith
  · have hx' : 1 < zx := lt_of_not_ge hx
    have hi : zx⁻¹ < 1 := (inv_lt_one₀ hzx).mpr hx'
    have he : 2 - zx⁻¹ = zy := by simpa [boundedExp, hx, hy, zx, zy] using hxy
    linarith
  · have he : zx⁻¹ = zy⁻¹ := by simpa [boundedExp, hx, hy, zx, zy] using hxy
    have he' : zx = zy := inv_injective he
    exact Real.exp_injective he'

/-- Any two values of the bounded exponential are at distance at most two. -/
theorem dist_boundedExp_le_two (x y : ℝ) : dist (boundedExp x) (boundedExp y) ≤ 2 := by
  rw [Real.dist_eq]
  have hxl := (boundedExp_pos x).le
  have hxu := boundedExp_le_two x
  have hyl := (boundedExp_pos y).le
  have hyu := boundedExp_le_two y
  apply (abs_le).mpr
  constructor <;> linarith

/-- The extension of `x ↦ exp (-x)` to the extended nonnegative real line. -/
noncomputable def extendedExpNeg (x : ℝ≥0∞) : ℝ := if x = ∞ then 0 else Real.exp (-x.toReal)

/-- The extended negative exponential is continuous, including at infinity. -/
theorem continuous_extendedExpNeg : Continuous extendedExpNeg := by
  have hto : Tendsto ENNReal.toReal (𝓝[≠] ∞) atTop := by
    rw [atTop_basis.tendsto_right_iff]
    intro b _
    have hnhds : Set.Ioi (ENNReal.ofReal (max b 0)) ∈ 𝓝 (∞ : ℝ≥0∞) :=
      ENNReal.nhds_top_basis.mem_iff.2
        ⟨ENNReal.ofReal (max b 0), ENNReal.ofReal_lt_top, Subset.rfl⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with x hx hxne
    exact (le_max_left b 0).trans ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_right b 0) hxne).mp hx).le
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ∞
  · subst x
    rw [continuousAt_iff_punctured_nhds]
    change Tendsto extendedExpNeg (𝓝[≠] ∞) (𝓝 0)
    apply Real.tendsto_exp_neg_atTop_nhds_zero.comp hto |>.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    change y ≠ ∞ at hy
    simp [extendedExpNeg, hy]
  · have hc : ContinuousAt (fun y : ℝ≥0∞ ↦ Real.exp (-y.toReal)) x :=
      (ENNReal.continuousAt_toReal hx).neg.rexp
    apply hc.congr_of_eventuallyEq
    filter_upwards [ENNReal.isOpen_ne_top.mem_nhds_iff.mpr hx] with y hy
    simp [extendedExpNeg, hy]

/-- The extended negative exponential separates every two points of the extended half-line. -/
theorem extendedExpNeg_injective : Function.Injective extendedExpNeg := by
  intro x y hxy
  by_cases hx : x = ∞
  · subst x
    by_cases hy : y = ∞
    · exact hy.symm
    · simp [extendedExpNeg, hy] at hxy
      exact (Real.exp_ne_zero _ hxy.symm).elim
  by_cases hy : y = ∞
  · subst y
    simp [extendedExpNeg, hx] at hxy
  apply (ENNReal.toReal_eq_toReal_iff' hx hy).mp
  have he : Real.exp (-x.toReal) = Real.exp (-y.toReal) := by
    simpa [extendedExpNeg, hx, hy] using hxy
  exact neg_injective (Real.exp_injective he)

/-- A dense linear span of continuous maps supplies uniform approximations with finitely many
explicit coefficients. -/
theorem exists_finset_sum_dist_lt_of_span_dense
    {𝕜 X ι : Type*} [RCLike 𝕜] [TopologicalSpace X] [CompactSpace X]
    (v : ι → C(X, 𝕜)) (hv : (Submodule.span 𝕜 (Set.range v)).topologicalClosure = ⊤)
    (g : C(X, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ι) (a : ι → 𝕜), ∀ x, dist (g x) (∑ k ∈ s, a k * v k x) < ε := by
  have hg : g ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
    rw [hv]
    exact Submodule.mem_top
  obtain ⟨p, hp, hgp⟩ := Metric.mem_closure_iff.mp hg ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨c.support, c, fun x ↦ ?_⟩
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using (ContinuousMap.dist_lt_iff hε).mp hgp x

end Kallenberg.Internal.LimitTheorems

namespace MeasureTheory

/-- For a sequence of finite measures on a finite-dimensional real inner product space, it suffices
for tightness that, along each vector of an orthonormal basis, the `limsup` of the tails of the
projections tends to zero. -/
theorem isTightMeasureSet_range_of_forall_basis_tendsto_limsup
    {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)] (b : OrthonormalBasis ι ℝ E)
    (h : ∀ i, Tendsto (fun r : ℝ ↦ limsup (fun n ↦ μ n {x | r < ‖inner ℝ (b i) x‖}) atTop)
      atTop (𝓝 0)) :
    IsTightMeasureSet (Set.range μ) := by
  refine isTightMeasureSet_of_forall_basis_tendsto b fun i ↦ ?_
  simp_rw [iSup_range]
  refine Nat.tendsto_iSup_of_tendsto_limsup (fun n ↦ ?_) (h i) (fun n u v huv ↦ by gcongr)
  have h_tight : IsTightMeasureSet {(μ n).map (fun x ↦ inner ℝ (b i) x)} :=
    isTightMeasureSet_singleton
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt] at h_tight
  have h_map (r : ℝ) : (μ n).map (fun x ↦ inner ℝ (b i) x) {x | r < ‖x‖} =
      μ n {x | r < ‖inner ℝ (b i) x‖} := by
    rw [Measure.map_apply (by fun_prop)]
    · simp
    · exact MeasurableSet.preimage measurableSet_Ioi (by fun_prop)
  simp only [iSup_singleton, h_map] at h_tight
  exact h_tight

/-- A weak limit of probability measures concentrated on a closed set is concentrated on it. -/
theorem ProbabilityMeasure.ae_mem_of_tendsto_of_isClosed {Ω ι : Type*} {L : Filter ι} [L.NeBot]
    [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]
    {μs : ι → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω} (hlim : Tendsto μs L (𝓝 μ))
    {F : Set Ω} (hF : IsClosed F) (hμs : ∀ i, ∀ᵐ x ∂(μs i : Measure Ω), x ∈ F) :
    ∀ᵐ x ∂(μ : Measure Ω), x ∈ F := by
  have h1 (i : ι) : (μs i : Measure Ω) F = 1 := by
    have h := hμs i
    rw [Filter.Eventually, mem_ae_iff, Set.ofPred_mem_eq,
      prob_compl_eq_zero_iff hF.measurableSet] at h
    exact h
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim hF
  simp only [h1, limsup_const] at hle
  rw [Filter.Eventually, mem_ae_iff, Set.ofPred_mem_eq, prob_compl_eq_zero_iff hF.measurableSet]
  exact le_antisymm prob_le_one hle

end MeasureTheory

namespace Kallenberg.Internal.LimitTheorems

/-- The inner product of two vectors of the closed nonnegative orthant is nonnegative. -/
theorem inner_nonneg_of_nonneg {d : ℕ} {u x : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, 0 ≤ u i) (hx : ∀ i, 0 ≤ x i) : 0 ≤ inner ℝ u x := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (hu i)

/-- The closed nonnegative orthant of a Euclidean space is closed. -/
theorem isClosed_nonneg_orthant {d : ℕ} :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 ≤ x i} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i : Fin d ↦ isClosed_le continuous_const (by fun_prop)

/-- A Laplace tail bound for one coordinate of a probability law concentrated on the nonnegative
orthant, in the form used for tightness criteria. -/
theorem measure_coord_gt_le_laplaceIntegral {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    μ {x | r < ‖inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) x‖} ≤
      ENNReal.ofReal (2 * (1 - ∫ x, Real.exp
        (-inner ℝ (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) x) ∂μ)) := by
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) x = r⁻¹ * x i := by
    rw [real_inner_smul_left, EuclideanSpace.basisFun_inner]
  simp only [hinner, EuclideanSpace.basisFun_inner]
  have hb : ∀ᵐ x ∂μ, Real.exp (-(r⁻¹ * x i)) ≤ 1 := by
    filter_upwards [hμ] with x hx
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hr.le) (hx i)))
  have hi : Integrable (fun x ↦ Real.exp (-(r⁻¹ * x i))) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop)
      (hb.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  have hn : 0 ≤ᵐ[μ] fun x ↦ 2 * (1 - Real.exp (-(r⁻¹ * x i))) :=
    hb.mono fun x hx ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr hx)
  have ht : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | r < x i},
      1 ≤ 2 * (1 - Real.exp (-(r⁻¹ * x i))) := by
    intro x hx
    have hx' : 1 ≤ r⁻¹ * x i := (one_le_inv_mul₀ hr).mpr (le_of_lt hx)
    have h2 := Real.add_one_le_exp (r⁻¹ * x i)
    have hmul : Real.exp (-(r⁻¹ * x i)) * Real.exp (r⁻¹ * x i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-(r⁻¹ * x i))
    have hle := mul_le_mul_of_nonneg_left
      (show (2 : ℝ) ≤ Real.exp (r⁻¹ * x i) by linarith) hpos.le
    linarith
  have hm := (((integrable_const (1 : ℝ)).sub hi).const_mul 2).measure_le_integral hn ht
  calc μ {x | r < ‖x i‖} ≤ μ {x | r < x i} := by
        apply measure_mono_ae
        filter_upwards [hμ] with x hx
        change r < ‖x i‖ → r < x i
        rw [Real.norm_of_nonneg (hx i)]
        exact id
    _ ≤ _ := hm
    _ = _ := by
      congr 1
      simp only [Pi.sub_apply]
      rw [integral_const_mul, integral_sub (integrable_const _) hi]
      simp

/-- The Laplace integral of a finite measure concentrated on the nonnegative orthant is continuous
relative to the orthant. -/
theorem continuousWithinAt_laplaceIntegral {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i) {u : EuclideanSpace ℝ (Fin d)} :
    ContinuousWithinAt (fun v ↦ ∫ x, Real.exp (-inner ℝ v x) ∂μ) {v | ∀ i, 0 ≤ v i} u := by
  refine continuousWithinAt_of_dominated (bound := fun _ ↦ 1) ?_ ?_ (integrable_const 1) ?_
  · exact Eventually.of_forall fun v ↦
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-inner ℝ v x)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with v hv
    filter_upwards [hμ] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inner_nonneg_of_nonneg hv hx))
  · exact ae_of_all _ fun x ↦
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-inner ℝ v x)).continuousWithinAt

/-- Weak convergence of probability laws concentrated on the nonnegative orthant implies
convergence of their Laplace integrals at every point of the orthant. -/
theorem tendsto_laplaceIntegral_of_tendsto {d : ℕ} {ι : Type*} {L : Filter ι}
    (μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (hν : ∀ᵐ x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    (hlim : Tendsto μ L (𝓝 ν)) {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, 0 ≤ u i) :
    Tendsto (fun n ↦ ∫ x, Real.exp (-inner ℝ u x) ∂(μ n : Measure (EuclideanSpace ℝ (Fin d)))) L
      (𝓝 (∫ x, Real.exp (-inner ℝ u x) ∂(ν : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.exp (-max (inner ℝ u x) 0))
      (by fun_prop) 1 (fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  have hg (ρ : Measure (EuclideanSpace ℝ (Fin d))) (hρ : ∀ᵐ x ∂ρ, ∀ i, 0 ≤ x i) :
      ∫ x, g x ∂ρ = ∫ x, Real.exp (-inner ℝ u x) ∂ρ := by
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    change Real.exp (-max (inner ℝ u x) 0) = Real.exp (-inner ℝ u x)
    rw [max_eq_left (inner_nonneg_of_nonneg hu hx)]
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim g
  simpa only [hg _ (hμ _), hg _ hν] using h

/-- Pointwise convergence of the Laplace integrals of orthant-supported probability laws on the
orthant, to a limit continuous at zero relative to the orthant, implies tightness. -/
theorem isTightMeasureSet_of_tendsto_laplaceIntegral {d : ℕ}
    (μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hμ : ∀ n, ∀ᵐ x ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))), ∀ i, 0 ≤ x i)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousWithinAt f {u | ∀ i, 0 ≤ u i} 0)
    (h : ∀ u : EuclideanSpace ℝ (Fin d), (∀ i, 0 ≤ u i) →
      Tendsto (fun n ↦ ∫ x, Real.exp (-inner ℝ u x) ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 (f u))) :
    IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
  apply isTightMeasureSet_range_of_forall_basis_tendsto_limsup (EuclideanSpace.basisFun (Fin d) ℝ)
  intro i
  have hnonneg (r : ℝ) (hr : 0 < r) (j : Fin d) :
      0 ≤ (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) j := by
    simp only [EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> positivity
  have hf0 : f 0 = 1 := by
    have h0 := h 0 (fun j ↦ by simp)
    simp only [inner_zero_left, neg_zero, Real.exp_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hpath : Tendsto (fun r : ℝ ↦ r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) atTop
      (𝓝[{u | ∀ j, 0 ≤ u j}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0)).smul_const
        (EuclideanSpace.basisFun (Fin d) ℝ i)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact hnonneg r hr
  have hupper : Tendsto (fun r : ℝ ↦ ENNReal.ofReal
      (2 * (1 - f (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i)))) atTop (𝓝 0) := by
    have h1 := hf.tendsto.comp hpath
    rw [hf0] at h1
    have h2 : Tendsto (fun r : ℝ ↦ 2 * (1 - f (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i)))
        atTop (𝓝 0) := by
      simpa using (h1.const_sub 1).const_mul 2
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  calc limsup (fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))
        {x | r < ‖inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) x‖}) atTop
      ≤ limsup (fun n ↦ ENNReal.ofReal (2 * (1 - ∫ x, Real.exp
          (-inner ℝ (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i) x)
          ∂(μ n : Measure (EuclideanSpace ℝ (Fin d)))))) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦
          measure_coord_gt_le_laplaceIntegral _ (hμ n) i hr)
    _ = ENNReal.ofReal (2 * (1 - f (r⁻¹ • EuclideanSpace.basisFun (Fin d) ℝ i))) :=
        (ENNReal.tendsto_ofReal (((h _ (hnonneg r hr)).const_sub 1).const_mul 2)).limsup_eq

end Kallenberg.Internal.LimitTheorems
