/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
public import Kallenberg.Internal.BrownianCalculus.LogarithmBrownianRate
public import Kallenberg.Internal.BrownianCalculus.PlanarCoordinates
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.Completion

/-! # Auxiliary results: the skew-product representation of planar Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### The radius as a measurable function of the time-changed path -/

section PathFunctional

/-- A jointly measurable version of `(x, r) ↦ exp (x r)`, exact on continuous paths. -/
private noncomputable def pathExp (x : ℝ≥0 → ℝ) (r : ℝ≥0) : ℝ≥0∞ :=
  liminf (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (x ((⌊(r : ℝ) * n⌋₊ : ℝ≥0) / n)))) atTop

private lemma measurable_pathExp : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ pathExp p.1 p.2 := by
  refine Measurable.liminf fun n ↦ ?_
  have h1 : Measurable fun q : (ℝ≥0 → ℝ) × ℕ ↦ q.1 ((q.2 : ℝ≥0) / n) :=
    measurable_from_prod_countable_left fun k ↦
      (measurable_pi_apply ((k : ℝ≥0) / n) : Measurable fun x : ℝ≥0 → ℝ ↦ x ((k : ℝ≥0) / n))
  have h2 : Measurable fun p : (ℝ≥0 → ℝ) × ℝ≥0 ↦ (p.1, ⌊(p.2 : ℝ) * n⌋₊) :=
    measurable_fst.prodMk ((measurable_snd.coe_nnreal_real.mul_const _).nat_floor)
  exact (Real.measurable_exp.comp (h1.comp h2)).ennreal_ofReal

private lemma pathExp_eq {x : ℝ≥0 → ℝ} (hx : Continuous x) (r : ℝ≥0) :
    pathExp x r = ENNReal.ofReal (Real.exp (x r)) := by
  have h : Tendsto (fun n : ℕ ↦ ((⌊(r : ℝ) * n⌋₊ : ℝ≥0) / n : ℝ≥0)) atTop (𝓝 r) := by
    rw [← NNReal.tendsto_coe]
    simpa [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop r.coe_nonneg).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc : Continuous fun s ↦ ENNReal.ofReal (Real.exp (x s)) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hx)
  exact ((hc.tendsto r).comp h).liminf_eq

/-- The inverse clock `s ↦ ∫_0^s exp (2 x_r) dr` of a path. -/
private noncomputable def pathClock (x : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioc (0 : ℝ) s, pathExp x r.toNNReal ^ 2

private lemma measurable_pathClock (s : ℝ≥0) : Measurable fun x ↦ pathClock x s :=
  Measurable.lintegral_prod_right' (f := fun p : (ℝ≥0 → ℝ) × ℝ ↦ pathExp p.1 p.2.toNNReal ^ 2)
    ((measurable_pathExp.comp (measurable_fst.prodMk measurable_snd.real_toNNReal)).pow_const 2)

/-- The clock, recovered from its inverse: the infimum of the levels `s`, in a countable dense set,
with `pathClock x s > t`. -/
private noncomputable def pathInv (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  open scoped Classical in
  ⨅ n : ℕ, if (t : ℝ≥0∞) < pathClock x (TopologicalSpace.denseSeq ℝ≥0 n) then
    (TopologicalSpace.denseSeq ℝ≥0 n : ℝ≥0∞) else ⊤

private lemma measurable_pathInv (t : ℝ≥0) : Measurable fun x ↦ pathInv x t := by
  classical
  refine Measurable.iInf fun n ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pathClock _)) measurable_const measurable_const

/-- The radius at the time `t`, as a function of the time-changed path of its logarithm. -/
private noncomputable def pathRadius (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (pathExp x (pathInv x t).toNNReal).toReal

private lemma measurable_pathRadius : Measurable pathRadius := by
  refine Measurable.of_eval fun t ↦ ?_
  exact (measurable_pathExp.comp (measurable_id.prodMk (measurable_pathInv t).ennreal_toNNReal)).ennreal_toReal

/-- The square of the exponential of a continuous path, as a function on `ℝ`. -/
private lemma continuous_expSq {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    Continuous fun r : ℝ ↦ Real.exp (x r.toNNReal) ^ 2 :=
  (Real.continuous_exp.comp (hx.comp continuous_real_toNNReal)).pow 2

private lemma pathClock_eq {x : ℝ≥0 → ℝ} (hx : Continuous x) (s : ℝ≥0) :
    pathClock x s = ENNReal.ofReal (∫ r in (0 : ℝ)..s, Real.exp (x r.toNNReal) ^ 2) := by
  rw [intervalIntegral.integral_of_le s.coe_nonneg, ofReal_integral_eq_lintegral_ofReal
    ((continuous_expSq hx).integrableOn_Ioc) (ae_of_all _ fun r ↦ sq_nonneg _)]
  refine lintegral_congr fun r ↦ ?_
  rw [pathExp_eq hx, ENNReal.ofReal_pow (Real.exp_pos _).le]

private lemma strictMono_integral_expSq {x : ℝ≥0 → ℝ} (hx : Continuous x) :
    StrictMono fun s : ℝ≥0 ↦ ∫ r in (0 : ℝ)..s, Real.exp (x r.toNNReal) ^ 2 := by
  intro a b hab
  have hi : ∀ u v : ℝ, IntervalIntegrable (fun r : ℝ ↦ Real.exp (x r.toNNReal) ^ 2) volume u v :=
    fun u v ↦ (continuous_expSq hx).intervalIntegrable u v
  have hpos : 0 < ∫ r in (a : ℝ)..b, Real.exp (x r.toNNReal) ^ 2 :=
    intervalIntegral.intervalIntegral_pos_of_pos (hi _ _) (fun r ↦ by positivity) (NNReal.coe_lt_coe.2 hab)
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)
  change (∫ r in (0 : ℝ)..a, Real.exp (x r.toNNReal) ^ 2) < ∫ r in (0 : ℝ)..b, Real.exp (x r.toNNReal) ^ 2
  linarith

private lemma pathInv_eq {x : ℝ≥0 → ℝ} (hx : Continuous x) {c t : ℝ≥0}
    (h : ∫ r in (0 : ℝ)..c, Real.exp (x r.toNNReal) ^ 2 = t) : pathInv x t = c := by
  classical
  have hiff : ∀ q : ℝ≥0, (t : ℝ≥0∞) < pathClock x q ↔ c < q := by
    intro q
    rw [pathClock_eq hx, ← ENNReal.ofReal_coe_nnreal, ← h,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by rw [h]; exact t.coe_nonneg)]
    exact (strictMono_integral_expSq hx).lt_iff_lt
  unfold pathInv
  refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_) (le_iInf fun n ↦ ?_)
  · obtain ⟨d, hcd, hdb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
    obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between (ENNReal.coe_lt_coe.1 hcd)
    refine iInf_lt_iff.2 ⟨n, ?_⟩
    rw [ite_eq_left ((hiff _).2 h1)]
    exact (ENNReal.coe_lt_coe.2 h2).trans hdb
  · split_ifs with hn
    · exact ENNReal.coe_le_coe.2 ((hiff _).1 hn).le
    · exact le_top

/-- If `z = exp (x ∘ c)` for the clock `c_t = ∫_0^t z_s⁻² ds`, then `s ↦ ∫_0^s exp (2 x_r) dr` is
the inverse of `c`. -/
private lemma integral_expSq_clock {x z : ℝ≥0 → ℝ} (hx : Continuous x) (hz : Continuous z)
    (h : ∀ t, z t = Real.exp (x (∫ s in Set.Ioc 0 t, (z s ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal)) (t : ℝ≥0) :
    ∫ r in (0 : ℝ)..(∫ s in Set.Ioc 0 t, (z s ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal, Real.exp (x r.toNNReal) ^ 2 = t := by
  have hzpos : ∀ s, 0 < z s := fun s ↦ by rw [h s]; exact Real.exp_pos _
  let g : ℝ → ℝ := fun r ↦ (z r.toNNReal ^ 2)⁻¹
  have hg : Continuous g :=
    ((hz.comp continuous_real_toNNReal).pow 2).inv₀ fun r ↦ (pow_pos (hzpos _) 2).ne'
  let f : ℝ → ℝ := fun u ↦ ∫ r in (0 : ℝ)..u, g r
  have hf : ∀ u, HasDerivAt f (g u) u := fun u ↦ (hg.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hfc : ∀ s : ℝ≥0, ∫ r in Set.Ioc 0 s, (z r ^ 2)⁻¹ ∂lebesgueNNReal = f s := fun s ↦
    integral_Ioc_lebesgueNNReal (fun r ↦ (z r ^ 2)⁻¹) s
  have hfnn : 0 ≤ f t := intervalIntegral.integral_nonneg t.coe_nonneg fun r _ ↦ by positivity
  have hcv := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := (t : ℝ)) (f := f) (f' := g)
    (fun u _ ↦ hf u) hg.continuousOn (continuous_expSq hx)
  have hone : ∫ u in (0 : ℝ)..t, ((fun r : ℝ ↦ Real.exp (x r.toNNReal) ^ 2) ∘ f) u * g u =
      ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    have hu' : f u = ∫ r in Set.Ioc 0 u.toNNReal, (z r ^ 2)⁻¹ ∂lebesgueNNReal := by
      rw [hfc, Real.coe_toNNReal u hu.1]
    change Real.exp (x (f u).toNNReal) ^ 2 * (z u.toNNReal ^ 2)⁻¹ = 1
    rw [hu', ← h u.toNNReal]
    exact mul_inv_cancel₀ (pow_pos (hzpos _) 2).ne'
  have hf0 : f 0 = 0 := intervalIntegral.integral_same
  rw [hone, hf0] at hcv
  rw [hfc, Real.coe_toNNReal _ hfnn, ← hcv]
  simp

/-- The radius is recovered from the time-changed path of its logarithm. -/
private lemma pathRadius_eq {x z : ℝ≥0 → ℝ} (hx : Continuous x) (hz : Continuous z)
    (h : ∀ t, z t = Real.exp (x (∫ s in Set.Ioc 0 t, (z s ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal)) :
    pathRadius x = z := by
  funext t
  rw [pathRadius, pathInv_eq hx (integral_expSq_clock hx hz h t), ENNReal.toNNReal_coe, pathExp_eq hx,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← h t]

end PathFunctional

/-! ### Uniqueness of a continuous argument -/

/-- Two continuous real paths with the same value at time `0` and the same exponentials `exp (i ·)`
are equal. -/
private lemma eq_of_exp_mul_I_eq {v w : ℝ≥0 → ℝ} (hv : Continuous v) (hw : Continuous w) (h0 : v 0 = w 0)
    (h : ∀ t, Complex.exp (v t * Complex.I) = Complex.exp (w t * Complex.I)) : v = w := by
  have hex : ∀ t, ∃ n : ℤ, v t = w t + n * (2 * Real.pi) := by
    intro t
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h t)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simpa using this
  choose n hn using hex
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hnc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have heq : ((↑) : ℤ → ℝ) ∘ n = fun t ↦ (v t - w t) / (2 * Real.pi) := by
      funext t
      rw [Function.comp_apply, hn t]
      field_simp
      ring
    rw [heq]
    exact (hv.sub hw).div_const _
  have hn0 : n 0 = 0 := by
    have h1 := hn 0
    rw [h0] at h1
    have h2 : (n 0 : ℝ) * (2 * Real.pi) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h2).resolve_right hpi
  funext t
  have hnt : n t = 0 := (PreconnectedSpace.constant inferInstance hnc).trans hn0
  rw [hn t, hnt]
  simp

/-! ### From the completed measure to the measure -/

section Completion

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω}

end Completion

/-! ### The logarithm of planar Brownian motion, read along its rate -/

/-- [kallenberg2021], proof of Corollary 19.7: for a complex Brownian motion `Z` started at `1`,
there are a continuous logarithm `L` of `Z` with `L 0 = 0` and a planar Brownian motion `W` on the
same space, such that almost surely `L_t = W (∫_0^t |Z_s|⁻² ds)` at all times. -/
theorem exists_log_eq_brownian_timeChange {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) {Z : ℝ≥0 → Ω → ℂ}
    (hZ : ∀ t ω, Z t ω = 1 + planeToComplex (B t ω)) :
    ∃ (L : ℝ≥0 → Ω → ℂ) (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)), IsBrownianVec W P ∧
      ∀ᵐ ω ∂P, (Continuous fun t ↦ L t ω) ∧ L 0 ω = 0 ∧ (∀ t, Complex.exp (L t ω) = Z t ω) ∧
        ∀ t, L t ω = planeToComplex (W (∫ s in Set.Ioc 0 t, (‖Z s ω‖ ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal ω) := by
  obtain rfl : Z = fun t ω ↦ 1 + planeToComplex (B t ω) := funext fun t ↦ funext fun ω ↦ hZ t ω
  clear hZ
  let Z : ℝ≥0 → Ω → ℂ := fun t ω ↦ 1 + planeToComplex (B t ω)
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    refine PiLp.ext fun i => ?_
    simpa using hω i
  have hrate := strictMono_and_tendsto_integral_inv_sq_norm_brownian hB (z := 1) one_ne_zero
  obtain ⟨𝓖, -, h𝓖complete, h𝓖rc, h𝓖Brownian⟩ := exists_completeInduced_of_isBrownianVec (P := P) (B := B) hB
  let nodeSkewCompletionProbabilityMeasure : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  let nodeSkewRightContinuous : 𝓖.IsRightContinuous := h𝓖rc
  have hiso := isIsotropicWithRate_brownian (P := P.completion) (𝓕 := 𝓖) h𝓖complete
  have hB0c : ∀ᵐ ω ∂P.completion, B 0 ω = 0 := hB0
  have hne : complexToPlane (-1) ≠ 0 := by
    intro h
    have h1 := congrArg planeToComplex h
    rw [planeToComplex_complexToPlane, planeToComplex_zero] at h1
    simp at h1
  have hZ0 : ∀ᵐ ω ∂P.completion, ∀ t, Z t ω ≠ 0 := by
    filter_upwards [ae_forall_ne_of_isIsotropicWithRate h𝓖complete le_rfl (hiso.1 2 B h𝓖Brownian) hB0c hne]
      with ω hω t h
    refine hω t ?_
    have h1 : planeToComplex (B t ω) = -1 := (neg_eq_of_add_eq_zero_right h).symm
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · simpa [planeToComplex, complexToPlane] using congrArg Complex.re h1
    · simpa [planeToComplex, complexToPlane] using congrArg Complex.im h1
  have hlog := isComplexIsotropicWithRate_log (P := P.completion) (𝓕 := 𝓖) h𝓖complete
    (hiso.2 B h𝓖Brownian 1) hZ0
  obtain ⟨L₀, hLad, hLc, hLZ⟩ := hlog.1
  let L : ℝ≥0 → Ω → ℂ := fun t ω ↦ L₀ t ω - L₀ 0 ω
  have hLad' : Adapted 𝓖 L := fun t ↦ (hLad t).sub ((hLad 0).mono (𝓖.mono zero_le) le_rfl)
  have hLc' : ∀ᵐ ω ∂P.completion, Continuous fun t ↦ L t ω := by
    filter_upwards [hLc] with ω hω
    exact hω.sub continuous_const
  have hLZ' : ∀ᵐ ω ∂P.completion, ∀ t, Complex.exp (L t ω) = Z t ω := by
    filter_upwards [hLZ, hB0c] with ω hω h0 t
    have h1 : Complex.exp (L₀ 0 ω) = 1 := by rw [hω 0, h0, planeToComplex_zero, add_zero]
    change Complex.exp (L₀ t ω - L₀ 0 ω) = _
    rw [Complex.exp_sub, h1, div_one, hω t]
  let C : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ (‖Z t ω‖ ^ 2)⁻¹) (fun t _ ↦ (t : ℝ))
  have hC : ∀ t ω, C t ω = ∫ s in Set.Ioc 0 t, (‖Z s ω‖ ^ 2)⁻¹ ∂lebesgueNNReal := fun t ω ↦
    finiteVariationIntegral_time_eq_integral (V := fun t ω ↦ (‖Z t ω‖ ^ 2)⁻¹) t ω
  have hLiso : IsComplexIsotropicWithRate 𝓖 P.completion L C := hlog.2 L hLad' hLc' hLZ'
  let M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ complexToPlane (L t ω)
  have hMiso : IsIsotropicWithRate 𝓖 P.completion M C := by
    refine (isIsotropicWithRate_two_iff h𝓖complete).2 ?_
    simpa only [M, planeToComplex_complexToPlane] using hLiso
  have hL0 : ∀ ω, L 0 ω = 0 := fun ω ↦ sub_self _
  have hM0 : ∀ᵐ ω ∂P.completion, M 0 ω = 0 := ae_of_all _ fun ω ↦ by
    change complexToPlane (L 0 ω) = 0
    rw [hL0, complexToPlane_zero]
  have hratec : ∀ᵐ ω ∂P.completion, Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t,
      (‖1 + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) atTop atTop := by
    have h1 : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t,
      (‖1 + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) atTop atTop := hrate.mono fun ω h ↦ h.2.2
    exact h1
  have hCtop : ∀ᵐ ω ∂P.completion, terminalValue C ω = ∞ := by
    filter_upwards [hratec] with ω hω
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    obtain ⟨t, ht⟩ := (hω.eventually_ge_atTop (r : ℝ)).exists
    refine le_trans ?_ (le_iSup (fun t ↦ ENNReal.ofReal (C t ω)) t)
    rw [← ENNReal.ofReal_coe_nnreal, hC]
    exact ENNReal.ofReal_le_ofReal ht
  obtain ⟨_, W, hW, hWM⟩ := exists_brownian_timeChange_of_terminalValue_eq_top h𝓖complete hMiso hM0 hCtop
  refine ⟨L, W, isBrownianVec_of_completion hW.isBrownianVec, ?_⟩
  have hall : ∀ᵐ ω ∂P.completion, (Continuous fun t ↦ L t ω) ∧ L 0 ω = 0 ∧ (∀ t, Complex.exp (L t ω) = Z t ω) ∧
        ∀ t, L t ω = planeToComplex (W (∫ s in Set.Ioc 0 t, (‖Z s ω‖ ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal ω) := by
    filter_upwards [hLc', hLZ', hWM] with ω h1 h2 h3
    refine ⟨h1, hL0 ω, h2, fun t ↦ ?_⟩
    rw [← hC, ← h3.2 t]
    exact (planeToComplex_complexToPlane _).symm
  exact hall

/-! ### The skew product -/

/-- [kallenberg2021], Corollary 19.7 (Galmarino): let `Z` be a complex Brownian motion started at
`1`. There is a continuous version `V` of `arg Z` with `V 0 = 0`. For every such `V`, there is a
real Brownian motion `Y`, independent of the process `|Z|`, with `V_t = Y (∫_0^t |Z_s|⁻² ds)` almost
surely, at all times together. No extension of the space is needed. -/
theorem exists_continuous_arg_and_exists_brownian_indepFun_norm {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    {Z : ℝ≥0 → Ω → ℂ} (hZ : ∀ t ω, Z t ω = 1 + planeToComplex (B t ω)) :
    (∃ V : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) ∧ (∀ᵐ ω ∂P, V 0 ω = 0) ∧
      ∀ᵐ ω ∂P, ∀ t, Z t ω = ‖Z t ω‖ * Complex.exp (V t ω * Complex.I)) ∧
      ∀ V : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) → (∀ᵐ ω ∂P, V 0 ω = 0) →
        (∀ᵐ ω ∂P, ∀ t, Z t ω = ‖Z t ω‖ * Complex.exp (V t ω * Complex.I)) →
          ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧ IndepFun (fun ω t ↦ Y t ω) (fun ω t ↦ ‖Z t ω‖) P ∧
            ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖Z s ω‖ ^ 2)⁻¹) (Set.Ioc 0 t) lebesgueNNReal ∧
              V t ω = Y (∫ s in Set.Ioc 0 t, (‖Z s ω‖ ^ 2)⁻¹ ∂lebesgueNNReal).toNNReal ω := by
  obtain ⟨L, W, hW, hL⟩ := exists_log_eq_brownian_timeChange hB hZ
  have hpolar : ∀ᵐ ω ∂P, ∀ t, Z t ω = ‖Z t ω‖ * Complex.exp ((L t ω).im * Complex.I) := by
    filter_upwards [hL] with ω hω t
    rw [← hω.2.2.1 t, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  refine ⟨⟨fun t ω ↦ (L t ω).im, ?_, ?_, hpolar⟩, fun V hVc hV0 hVZ ↦ ?_⟩
  · filter_upwards [hL] with ω hω
    exact Complex.continuous_im.comp hω.1
  · filter_upwards [hL] with ω hω
    rw [hω.2.1, Complex.zero_im]
  refine ⟨fun t ω ↦ W t ω 1, hW.isBrownianReal 1, ?_, ?_⟩
  · have hind : IndepFun (fun ω (t : ℝ≥0) ↦ W t ω 1) (fun ω (t : ℝ≥0) ↦ W t ω 0) P :=
      hW.iIndepFun.indepFun (by decide : (1 : Fin 2) ≠ 0)
    refine (hind.comp measurable_id measurable_pathRadius).congr EventuallyEq.rfl ?_
    filter_upwards [hL, (hW.isBrownianReal 0).cont] with ω hω hX
    have hexp : ∀ t, ‖Z t ω‖ = Real.exp (L t ω).re := fun t ↦ by rw [← hω.2.2.1 t, Complex.norm_exp]
    refine pathRadius_eq (x := fun t ↦ W t ω 0) (z := fun t ↦ ‖Z t ω‖) hX ?_ fun t ↦ ?_
    · simp only [hexp]
      exact Real.continuous_exp.comp (Complex.continuous_re.comp hω.1)
    · rw [hexp t, hω.2.2.2 t]
      rfl
  · filter_upwards [hL, hpolar, hVc, hV0, hVZ, strictMono_and_tendsto_integral_inv_sq_norm_brownian hB (z := 1) one_ne_zero]
      with ω hω h1 h2 h3 h4 h5 t
    refine ⟨by simpa only [hZ] using h5.1 t, ?_⟩
    have hne : ∀ s, (‖Z s ω‖ : ℂ) ≠ 0 := fun s ↦ by
      rw [← hω.2.2.1 s]
      exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
    have hV : (fun t ↦ V t ω) = fun t ↦ (L t ω).im := by
      refine eq_of_exp_mul_I_eq h2 (Complex.continuous_im.comp hω.1) ?_ fun s ↦ ?_
      · rw [h3, hω.2.1, Complex.zero_im]
      · exact mul_left_cancel₀ (hne s) ((h4 s).symm.trans (h1 s))
    rw [congrFun hV t, hω.2.2.2 t]
    rfl

end Kallenberg.Internal.BrownianCalculus
