/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.DefinitionsStrongSolution
import Kallenberg.StochasticEquations.StrongSolutions
import Kallenberg.Internal.StochasticEquations.FiltrationTransfer
import Kallenberg.Internal.StochasticEquations.BrownianReconstruction
import Kallenberg.Martingale.HittingTimes
import Kallenberg.BrownianCalculus.CameronMartin
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: No adapted continuous solution on the raw Wiener filtration

Lemmas for the proofs of the statements of `Kallenberg.StochasticEquations.FiltrationSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg

local notation "E₁" => EuclideanSpace ℝ (Fin 1)

/-! ### Deterministic functions -/

/-- The increasing homeomorphism `u ↦ 1 - e⁻ᵘ` from `[0, ∞)` to `[0, 1)`. -/
private noncomputable def rawTau (u : ℝ) : ℝ≥0 := (1 - Real.exp (-u)).toNNReal

/-- The trivialisation of the tent function on `[0, 1)`, expressed in the scale `u = -log (1 - t)`.
-/
private noncomputable def rawH (s : ℝ) : ℝ :=
  Real.sin (Real.pi * -Real.log (1 - s)) ^ 2 / (-Real.log (1 - s) + 1)

private theorem coe_rawTau {u : ℝ} (hu : 0 ≤ u) : (rawTau u : ℝ) = 1 - Real.exp (-u) :=
  Real.coe_toNNReal _ (by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hu)])

private theorem rawTau_lt_one {u : ℝ} (hu : 0 ≤ u) : rawTau u < 1 := by
  rw [← NNReal.coe_lt_coe, coe_rawTau hu]; have := Real.exp_pos (-u); norm_num; exact this

private theorem rawTau_mono {u v : ℝ} (hu : 0 ≤ u) (h : u < v) : rawTau u < rawTau v := by
  rw [← NNReal.coe_lt_coe, coe_rawTau hu, coe_rawTau (hu.trans h.le)]
  linarith [Real.exp_lt_exp.2 (neg_lt_neg h)]

private theorem rawH_rawTau {u : ℝ} (hu : 0 ≤ u) : rawH (rawTau u) = Real.sin (Real.pi * u) ^ 2 / (u + 1) := by
  rw [rawH, coe_rawTau hu]; simp

private theorem rawH_zero : rawH 0 = 0 := by simp [rawH]

private theorem contDiffOn_rawH : ContDiffOn ℝ 1 rawH (Set.Ioo (-1) 1) := by
  intro x hx
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h2 : -Real.log (1 - x) + 1 ≠ 0 := by
    have : Real.log (1 - x) < 1 := by
      rw [Real.log_lt_iff_lt_exp (by linarith [hx.2])]
      have := Real.add_one_lt_exp (one_ne_zero)
      linarith [hx.1]
    linarith
  have hl : ContDiffAt ℝ 1 (fun s : ℝ ↦ Real.log (1 - s)) x := (contDiffAt_const.sub contDiffAt_id).log h1
  exact ((((contDiffAt_const.mul hl.neg).sin).pow 2).div (hl.neg.add contDiffAt_const) h2).contDiffWithinAt

/-- The derivative of the truncated shift defines a Cameron–Martin density. -/
private theorem isCameronMartinDensity_trunc {T : ℝ≥0} (hT : T < 1) :
    IsCameronMartinDensity (fun s ↦ (Set.Iic T).indicator (fun s : ℝ≥0 ↦ deriv rawH s) s • (EuclideanSpace.single 0 1 : E₁))
      (fun t ↦ rawH (min t T : ℝ≥0) • (EuclideanSpace.single 0 1 : E₁)) := by
  have hT' : (T : ℝ) < 1 := by exact_mod_cast hT
  have hc : ContinuousOn (deriv rawH) (Set.Icc 0 (T : ℝ)) :=
    (contDiffOn_rawH.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2.trans_lt hT'⟩
  have hm : Measurable fun s ↦ (Set.Iic T).indicator (fun s : ℝ≥0 ↦ deriv rawH s) s :=
    ((measurable_deriv rawH).comp measurable_coe_nnreal_real).indicator measurableSet_Iic
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨hm.smul_const _, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine lt_of_le_of_lt (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal C ^ 2) measurable_const fun s hs ↦ ?_) ?_
    · gcongr
      rw [enorm_smul]
      have : ‖(EuclideanSpace.single 0 1 : E₁)‖ₑ = 1 := by rw [← ofReal_norm]; simp
      rw [this, mul_one]
      by_cases h : s ∈ Set.Iic T
      · rw [Set.indicator_of_mem h, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC _ ⟨s.2, by exact_mod_cast h⟩)
      · rw [Set.indicator_of_notMem h]; simp
    · rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.mul_lt_top (by simp) (by simp)
  · rw [integral_smul_const]
    congr 1
    rw [setIntegral_indicator measurableSet_Iic]
    have e : Set.Ioc 0 t ∩ Set.Iic T = Set.Ioc 0 (min t T) := by ext x; simp
    rw [e, Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal_eq (F := deriv rawH) (show (0 : ℝ≥0) ≤ min t T from bot_le),
      intervalIntegral.integral_deriv_eq_sub]
    · simp [rawH_zero]
    · intro x hx
      rw [Set.uIcc_of_le (by positivity)] at hx
      have hx2 : x ≤ T := hx.2.trans (by exact_mod_cast min_le_right t T)
      have hx1 : 0 ≤ x := by simpa using hx.1
      exact (contDiffOn_rawH.contDiffAt (Ioo_mem_nhds (by linarith) (by linarith))).differentiableAt one_ne_zero
    · refine ContinuousOn.intervalIntegrable (hc.mono ?_)
      rw [Set.uIcc_of_le (by positivity)]
      exact Set.Icc_subset_Icc (by simp) (by exact_mod_cast min_le_right t T)

private theorem continuous_rawH_trunc : Continuous fun t : ℝ≥0 ↦ if t < 1 then rawH t else 0 := by
  have hcH : ∀ t : ℝ≥0, t < 1 → ContinuousAt (fun t : ℝ≥0 ↦ rawH t) t := fun t ht ↦ by
    have h1 : (t : ℝ) < 1 := by exact_mod_cast ht
    have h2 : (0 : ℝ) ≤ t := t.2
    exact ContinuousAt.comp (f := fun t : ℝ≥0 ↦ (t : ℝ))
      (contDiffOn_rawH.contDiffAt (Ioo_mem_nhds (by linarith) h1)).continuousAt NNReal.continuous_coe.continuousAt
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · refine (hcH t ht).congr ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact (ite_eq_left (show s < 1 from hs)).symm
  · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
    · have hu : Tendsto (fun s : ℝ≥0 ↦ -Real.log (1 - s) + 1) (𝓝[<] 1) atTop := by
        refine tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun s : ℝ≥0 ↦ 1 - (s : ℝ)) (𝓝 1) (𝓝 (1 - ((1 : ℝ≥0) : ℝ))) :=
            (continuous_const.sub NNReal.continuous_coe).tendsto 1
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          have : (s : ℝ) < 1 := by exact_mod_cast hs
          exact sub_pos.2 this
      have h0 := hu.inv_tendsto_atTop
      change Tendsto _ _ (𝓝 (if (1 : ℝ≥0) < 1 then rawH ((1 : ℝ≥0) : ℝ) else 0))
      rw [ite_eq_right (lt_irrefl _)]
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [self_mem_nhdsWithin, hu.eventually_gt_atTop 0] with s hs hs'
      rw [ite_eq_left (show s < 1 from hs), rawH, Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.inv_apply, inv_eq_one_div]
      gcongr
      exact Real.sin_sq_le_one _
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun s hs ↦ ite_eq_right (not_lt.2 (le_of_lt hs))) (ite_eq_right (lt_irrefl _))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (ite_eq_right (not_lt.2 (le_of_lt (show 1 < s from hs)))).symm

/-! ### Wiener space -/

section Wiener

variable {W : Measure C(ℝ≥0, E₁)} [IsProbabilityMeasure W]

private theorem null_translate (hW : IsBrownianVec (fun t w ↦ w t) W) {h : C(ℝ≥0, E₁)} {g : ℝ≥0 → E₁} (hg : IsCameronMartinDensity g h)
    {t : ℝ≥0} {A : Set C(ℝ≥0, E₁)} (hA : MeasurableSet[evalFiltration E₁ t] A) (h0 : W A = 0) : W {w | w + h ∈ A} = 0 := by
  let φ : C(ℝ≥0, E₁) → ContinuousPath E₁ := fun w ↦ ⟨w, w.continuous⟩
  let ψ : ContinuousPath E₁ → C(ℝ≥0, E₁) := fun x ↦ ⟨x.1, x.2⟩
  have hφ : Measurable φ := Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ measurable_eval t)
  have hP : IsBrownianVec (ContinuousPath.eval (S := E₁)) (W.map φ) := by
    refine (Kallenberg.Internal.StochasticEquations.isBrownianVec_map_iff hφ (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
      fun i ↦ ?_).2 hW
    convert MeasurableSet.univ
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp x.2
  have hPp : IsProbabilityMeasure (W.map φ) := (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  have hψ : MeasurableSet[Filtration.pathInduced (S := E₁) Continuous t] (ψ ⁻¹' A) := by
    have : (evalFiltration E₁ t).comap ψ ≤ Filtration.pathInduced (S := E₁) Continuous t := by
      change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E₁) ↦ x s) inferInstance).comap ψ ≤
        ⨆ s ≤ t, MeasurableSpace.comap (fun x : ContinuousPath E₁ ↦ x.1 s) inferInstance
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
      exact le_rfl
    exact this _ ⟨A, hA, rfl⟩
  have hψ' := (Filtration.pathInduced (S := E₁) Continuous).le t _ hψ
  have hz : W.map φ (ψ ⁻¹' A) = 0 := by rw [Measure.map_apply hφ hψ']; exact h0
  have hcm := ((map_translate_eq_zero_iff_iff_exists_isCameronMartinDensity hP (φ h)).2 ⟨g, hg⟩ t _ hψ).2 hz
  have hT : Measurable (ContinuousPath.translate (φ h)) :=
    Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ ((measurable_pi_apply t).comp measurable_subtype_coe).add_const _)
  rw [Measure.map_apply hT hψ', Measure.map_apply hφ (hT hψ')] at hcm
  exact hcm

private theorem mem_iff_of_agree {t : ℝ≥0} {A : Set C(ℝ≥0, E₁)} (hA : MeasurableSet[evalFiltration E₁ t] A) {w w' : C(ℝ≥0, E₁)}
    (h : ∀ s ≤ t, w s = w' s) : w ∈ A ↔ w' ∈ A := by
  let m' : MeasurableSpace C(ℝ≥0, E₁) :=
    { MeasurableSet' := fun A ↦ w ∈ A ↔ w' ∈ A
      measurableSet_empty := Iff.rfl
      measurableSet_compl := fun A hA ↦ not_congr hA
      measurableSet_iUnion := fun f hf ↦ by simp only [Set.mem_iUnion]; exact exists_congr hf }
  have : evalFiltration E₁ t ≤ m' := by
    refine iSup₂_le fun s hs ↦ ?_
    rintro _ ⟨B, -, rfl⟩
    change w s ∈ B ↔ w' s ∈ B
    rw [h s hs]
  exact this _ hA

end Wiener

/-! ### The integral of a deterministic step function -/

section Integral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private noncomputable def oneStep (𝓕 : Filtration ℝ≥0 m) (a c : ℝ≥0) (hac : a ≤ c) : StepProcess 𝓕 where
  length := 1
  time := ![fun _ ↦ a, fun _ ↦ c]
  coeff := fun _ _ ↦ 1
  isStoppingTime := fun k ↦ by fin_cases k <;> exact isStoppingTime_const 𝓕 _
  mono := fun ω i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact WithTop.coe_le_coe.2 hac
    · exact absurd hij (by decide)
    · exact le_rfl
  measurable_coeff := fun _ ↦ measurable_const

private theorem integral_step_eq (h𝓕 : 𝓕.IsCompleteFor P) {M I : ℝ≥0 → Ω → ℝ} {f : ℝ≥0 → ℝ} (hI : IsStochasticIntegral 𝓕 P M (fun t _ ↦ f t) I)
    {a c : ℕ → ℝ≥0} (hac : ∀ n, a n ≤ c n) {N : ℕ} {T : ℝ≥0} (hcT : ∀ n < N, c n ≤ T)
    (hf : ∀ t ≤ T, f t = ∑ n ∈ Finset.range N, (Set.Ioc (a n) (c n)).indicator (fun _ ↦ (1 : ℝ)) t) :
    ∀ᵐ ω ∂P, I T ω = ∑ n ∈ Finset.range N, (M (c n) ω - M (a n) ω) := by
  have hM := hI.integrator
  have hS := Kallenberg.Internal.StochasticEquations.isStochasticIntegral_sum_integrand h𝓕 (Finset.range N)
    fun n ↦ isStochasticIntegral_stepProcess h𝓕 hM (oneStep 𝓕 (a n) (c n) (hac n))
  have conv : ∀ {V J : ℝ≥0 → Ω → ℝ}, IsStochasticIntegral 𝓕 P M V J → IsSemimartingaleIntegrand 𝓕 P M V ∧ IsSemimartingaleIntegral 𝓕 P M V J :=
    fun {V J} h ↦ by
      have h1 := ((isSemimartingaleIntegral_special_cases h𝓕).1 M h.integrator h.integrand).2 h
      exact ⟨⟨M, fun _ _ ↦ 0, Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self h.integrator, h.integrand,
        Kallenberg.Internal.BrownianCalculus.isVariationIntegrand_zero_of_stronglyProgressive h.integrand.isStronglyProgressive⟩, h1⟩
  have hτ : IsStoppingTime 𝓕 fun _ ↦ (T : WithTop ℝ≥0) := isStoppingTime_const 𝓕 T
  have h1 := (isSemimartingaleIntegral_stoppedProcess h𝓕 (conv hI).1 (conv hI).2 hτ).2.2
  have h2 := (isSemimartingaleIntegral_stoppedProcess h𝓕 (conv hS).1 (conv hS).2 hτ).2.2
  have hstep : ∀ n t ω, (oneStep 𝓕 (a n) (c n) (hac n)).toProcess t ω = (Set.Ioc (a n) (c n)).indicator (fun _ ↦ (1 : ℝ)) t := by
    intro n t ω
    change ∑ k : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    by_cases h : t ∈ Set.Ioc (a n) (c n)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      · rfl
      · exact ⟨WithTop.coe_lt_coe.2 h.1, WithTop.coe_le_coe.2 h.2⟩
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      exact h ⟨WithTop.coe_lt_coe.1 h1, WithTop.coe_le_coe.1 h2⟩
  have he : (fun (t : ℝ≥0) (ω : Ω) ↦ {_ω : Ω | (t : WithTop ℝ≥0) ≤ T}.indicator (fun _ ↦ f t) ω) = fun (t : ℝ≥0) (ω : Ω) ↦ {_ω : Ω | (t : WithTop ℝ≥0) ≤ T}.indicator
      (fun ω ↦ ∑ n ∈ Finset.range N, (oneStep 𝓕 (a n) (c n) (hac n)).toProcess t ω) ω := by
    funext t ω
    by_cases ht : t ≤ T
    · rw [Set.indicator_of_mem (by exact_mod_cast ht), Set.indicator_of_mem (by exact_mod_cast ht), hf t ht]
      exact Finset.sum_congr rfl fun n _ ↦ (hstep n t ω).symm
    · rw [Set.indicator_of_notMem (by exact_mod_cast ht), Set.indicator_of_notMem (by exact_mod_cast ht)]
  rw [he] at h1
  filter_upwards [isSemimartingaleIntegral_unique h𝓕 h1 h2] with ω hω
  have h3 := hω T
  have hs : ∀ u : ℝ≥0 → Ω → ℝ, stoppedProcess u (fun _ ↦ (T : WithTop ℝ≥0)) T ω = u T ω := fun u ↦
    stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0)) le_rfl
  rw [hs, hs] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn' := hcT n (Finset.mem_range.1 hn)
  change ∑ k : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  change 1 * (stoppedProcess M (fun _ ↦ (c n : WithTop ℝ≥0)) T ω - stoppedProcess M (fun _ ↦ (a n : WithTop ℝ≥0)) T ω) = _
  have hg : ∀ s : ℝ≥0, s ≤ T → stoppedProcess M (fun _ ↦ (s : WithTop ℝ≥0)) T ω = M s ω := fun s hs ↦ by
    rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (s : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 hs)]; rfl
  rw [hg _ hn', hg _ ((hac n).trans hn'), one_mul]

end Integral

/-! ### The set of times -/

private noncomputable def rawStepFun : ℝ≥0 → ℝ :=
  (⋃ n : ℕ, Set.Ioc (rawTau n) (rawTau (n + 1 / 2))).indicator fun _ ↦ 1

private theorem rawStepFun_eq (N : ℕ) {t : ℝ≥0} (ht : t ≤ rawTau N) :
    rawStepFun t = ∑ n ∈ Finset.range N, (Set.Ioc (rawTau n) (rawTau (n + 1 / 2))).indicator (fun _ ↦ (1 : ℝ)) t := by
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → rawTau u ≤ rawTau v := fun hu h ↦ h.eq_or_lt.elim (fun h ↦ by rw [h]) fun h ↦ (rawTau_mono hu h).le
  by_cases h : t ∈ ⋃ n : ℕ, Set.Ioc (rawTau n) (rawTau (n + 1 / 2))
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
    have hnN : n < N := by
      by_contra hN
      exact absurd (hn.1.trans_le ht) (not_lt.2 (hle (by positivity) (by exact_mod_cast not_lt.1 hN)))
    rw [rawStepFun, Set.indicator_of_mem h, Finset.sum_eq_single_of_mem n (Finset.mem_range.2 hnN), Set.indicator_of_mem hn]
    intro k _ hk
    refine Set.indicator_of_notMem (fun hk' ↦ hk ?_) _
    rcases lt_trichotomy k n with h1 | h1 | h1
    · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h1
      exact absurd (hn.1.trans_le hk'.2) (not_lt.2 (hle (by positivity) (by linarith)))
    · exact h1
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast h1
      exact absurd (hk'.1.trans_le hn.2) (not_lt.2 (hle (by positivity) (by linarith)))
  · rw [rawStepFun, Set.indicator_of_notMem h]
    refine (Finset.sum_eq_zero fun n _ ↦ Set.indicator_of_notMem (fun hn ↦ h (Set.mem_iUnion.2 ⟨n, hn⟩)) _).symm

/-- The main clause: no adapted continuous modification exists on the raw Wiener space. -/
private theorem not_adapted {σ : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hσe : ∀ t x i j, σ t x i j = rawStepFun t) (hbe : ∀ t x i, b t x i = 0)
    {W : Measure C(ℝ≥0, E₁)} [IsProbabilityMeasure W] (hW : IsBrownianVec (fun t w ↦ w t) W) (X Y : C(ℝ≥0, E₁) → C(ℝ≥0, Fin 1 → ℝ))
    (hX : IsSDESolution (Ω := NullMeasurableSpace C(ℝ≥0, E₁) W) σ b ((evalFiltration E₁).augmentation W) W.completion (fun w ↦ w) X)
    (hXY : ∀ t, ∀ᵐ w ∂W, Y w t = X w t) : ¬ Adapted (evalFiltration E₁).rightCont fun t w ↦ Y w t := by
  intro hY
  have hWc : IsProbabilityMeasure W.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion W
  have := hX.isRightContinuous
  obtain ⟨-, -, -, -, -, J, hJ, hE⟩ := (isSDESolution_iff hσ hb).1 hX
  have hJ0 := hJ 0 0
  simp only [hσe] at hJ0
  have hac : ∀ n : ℕ, rawTau n ≤ rawTau (n + 1 / 2) := fun n ↦ (rawTau_mono (by positivity) (by linarith)).le
  let S : ℕ → C(ℝ≥0, E₁) → ℝ := fun N w ↦ ∑ n ∈ Finset.range N, (w (rawTau (n + 1 / 2)) 0 - w (rawTau n) 0)
  have hcN : ∀ N n : ℕ, n < N → rawTau (n + 1 / 2) ≤ rawTau N := fun N n h ↦ by
    have : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
    exact (rawTau_mono (by positivity) (by linarith)).le
  have key : ∀ N : ℕ, ∀ᵐ w ∂W, Y w (rawTau N) 0 - Y w 0 0 = S N w := by
    intro N
    have h1 : ∀ᵐ w ∂W, J 0 0 (rawTau N) w = S N w := integral_step_eq hX.isCompleteFor hJ0 hac (hcN N) fun t ht ↦ rawStepFun_eq N ht
    have hE' : ∀ᵐ w ∂W, ∀ (t : ℝ≥0) (i : Fin 1),
        X w t i = X w 0 i + ∑ j, J i j t w + ∫ s in Set.Ioc 0 t, b s (X w) i ∂lebesgueNNReal := hE
    filter_upwards [h1, hE', hXY (rawTau N), hXY 0] with w h1 h2 h3 h4
    rw [h3, h4, h2 (rawTau N) 0]
    simp [hbe]
    exact h1
  let B : ℕ → Set C(ℝ≥0, E₁) := fun N ↦ {w | ¬ (Y w (rawTau N) 0 - Y w 0 0 = S N w)}
  have hB0 : ∀ N, W (B N) = 0 := fun N ↦ key N
  let T : ℕ → ℝ≥0 := fun N ↦ rawTau (N + 1)
  have hNT : ∀ N : ℕ, rawTau N < T N := fun N ↦ rawTau_mono (by positivity) (by linarith)
  have hBm : ∀ N, MeasurableSet[evalFiltration E₁ (T N)] (B N) := by
    intro N
    have hrc : ∀ s < T N, (evalFiltration E₁).rightCont s ≤ evalFiltration E₁ (T N) := fun s hs ↦ by
      rw [Filtration.rightCont_eq]; exact iInf₂_le (T N) hs
    let _ : MeasurableSpace C(ℝ≥0, E₁) := evalFiltration E₁ (T N)
    have he : ∀ s ≤ T N, Measurable fun w : C(ℝ≥0, E₁) ↦ w s 0 := fun s hs ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable.comp
        (measurable_iff_comap_le.2 (le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ T N) ↦ MeasurableSpace.comap (fun x : C(ℝ≥0, E₁) ↦ x s) inferInstance) s hs))
    have hy : ∀ s < T N, Measurable fun w : C(ℝ≥0, E₁) ↦ Y w s 0 := fun s hs ↦
      (measurable_pi_apply 0).comp (Measurable.mono (hY s) (hrc s hs) le_rfl)
    have hS : Measurable (S N) := Finset.measurable_sum _ fun n hn ↦
      (he _ ((hcN N n (Finset.mem_range.1 hn)).trans (hNT N).le)).sub (he _ (((hac n).trans (hcN N n (Finset.mem_range.1 hn))).trans (hNT N).le))
    exact (measurableSet_eq_fun ((hy _ (hNT N)).sub (hy 0 (bot_le.trans_lt (hNT N)))) hS).compl
  let e : E₁ := EuclideanSpace.single 0 1
  let h : C(ℝ≥0, E₁) := ⟨fun t ↦ (if t < 1 then rawH t else 0) • e, continuous_rawH_trunc.smul continuous_const⟩
  have hB1 : ∀ N, W {w | w + h ∈ B N} = 0 := by
    intro N
    have hT1 : T N < 1 := rawTau_lt_one (by positivity)
    have hcm := isCameronMartinDensity_trunc hT1
    let hT : C(ℝ≥0, E₁) := ⟨fun t ↦ rawH (min t (T N) : ℝ≥0) • e, by
      have : (fun t : ℝ≥0 ↦ rawH (min t (T N) : ℝ≥0) • e) = fun t ↦ h (min t (T N)) := by
        funext t
        change _ = (if min t (T N) < 1 then rawH (min t (T N) : ℝ≥0) else 0) • e
        rw [ite_eq_left ((min_le_right _ _).trans_lt hT1)]
      rw [this]
      exact h.continuous.comp (continuous_id.min continuous_const)⟩
    refine measure_mono_null (fun w hw ↦ ?_) (null_translate hW (h := hT) hcm (hBm N) (hB0 N))
    refine (mem_iff_of_agree (hBm N) fun s hs ↦ ?_).1 hw
    change w s + (if s < 1 then rawH s else 0) • e = w s + rawH (min s (T N) : ℝ≥0) • e
    rw [ite_eq_left (hs.trans_lt hT1), min_eq_left hs]
  obtain ⟨w, hw0, hw1⟩ : ∃ w, (∀ N, w ∉ B N) ∧ ∀ N, w + h ∉ B N := by
    have h1 : ∀ᵐ w ∂W, ∀ N, w ∉ B N := ae_all_iff.2 fun N ↦ measure_eq_zero_iff_ae_notMem.1 (hB0 N)
    have h2 : ∀ᵐ w ∂W, ∀ N, w + h ∉ B N := ae_all_iff.2 fun N ↦ measure_eq_zero_iff_ae_notMem.1 (hB1 N)
    exact (h1.and h2).exists
  have hh : ∀ u : ℝ, 0 ≤ u → h (rawTau u) 0 = Real.sin (Real.pi * u) ^ 2 / (u + 1) := fun u hu ↦ by
    change ((if rawTau u < 1 then rawH (rawTau u) else 0) • e) 0 = _
    rw [ite_eq_left (rawTau_lt_one hu), rawH_rawTau hu]
    simp [e]
  have hdiff : ∀ N : ℕ, (Y (w + h) (rawTau N) 0 - Y (w + h) 0 0) - (Y w (rawTau N) 0 - Y w 0 0) =
      ∑ n ∈ Finset.range N, 1 / ((n : ℝ) + 1 / 2 + 1) := by
    intro N
    rw [not_not.1 (hw1 N), not_not.1 (hw0 N), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have h1 : h (rawTau n) 0 = 0 := by
      rw [hh n (by positivity), mul_comm, Real.sin_nat_mul_pi]; simp
    have h2 : h (rawTau (n + 1 / 2)) 0 = 1 / ((n : ℝ) + 1 / 2 + 1) := by
      rw [hh _ (by positivity)]
      congr 1
      have : Real.pi * ((n : ℝ) + 1 / 2) = n * Real.pi + Real.pi / 2 := by ring
      rw [this, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]; simp
    change (w _ 0 + h _ 0 - (w _ 0 + h _ 0)) - _ = _
    rw [h1, h2]; ring
  have hlim : Tendsto (fun N : ℕ ↦ rawTau N) atTop (𝓝 1) := by
    rw [← NNReal.tendsto_coe]
    have h1 : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-(N : ℝ))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((Real.tendsto_exp_neg_atTop_nhds_zero).comp tendsto_natCast_atTop_atTop)
    simpa [coe_rawTau] using h1
  have hYl : ∀ v : C(ℝ≥0, E₁), Tendsto (fun N : ℕ ↦ Y v (rawTau N) 0 - Y v 0 0) atTop (𝓝 (Y v 1 0 - Y v 0 0)) := fun v ↦
    ((((continuous_apply 0).comp (Y v).continuous).tendsto 1).comp hlim).sub_const _
  have hfin := (hYl (w + h)).sub (hYl w)
  simp only [hdiff] at hfin
  refine not_tendsto_atTop_of_tendsto_nhds hfin ?_
  refine tendsto_atTop_mono (fun N ↦ ?_) (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by have : (0 : ℝ) ≤ n := by positivity
                                                     linarith)

/-! ### Coefficients -/

section Coefficients

private theorem weakExistence_of_lipschitz {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    (hLip : IsLipschitzCoefficients σ b) (x : Fin d → ℝ) : WeakExistence σ b (Measure.dirac x) := by
  obtain ⟨Ω, m, P, 𝓕, B, ξ, hP, hT, hξ⟩ := Kallenberg.Internal.StochasticEquations.exists_isBasicTriple (r := r) (Measure.dirac x)
  obtain ⟨Φ, hΦ⟩ := exists_stochastic_flow hT.isCompleteFor hT.isFiltrationBrownianVec hσ hb hbdd hLip
  obtain ⟨h1, -, h2, -⟩ := hΦ ξ hT.measurable_initial
  have hX : Measurable fun ω ↦ flowPath (Φ ω) (ξ ω) :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (h1.adapted t).mono (𝓕.rightCont.le t) le_rfl
  refine ⟨P.map fun ω ↦ flowPath (Φ ω) (ξ ω), ⟨Ω, m, P, _, B, _, hP, h1, rfl⟩, ?_⟩
  rw [Measure.map_map (measurable_eval 0) hX, ← hξ]
  exact Measure.map_congr h2

private theorem pathwiseUniqueness_of_lipschitz {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hbdd : IsBoundedCoefficients σ b)
    (hLip : IsLipschitzCoefficients σ b) (μ : Measure (Fin d → ℝ)) : PathwiseUniqueness σ b μ := by
  intro Ω m P 𝓕 B X Y hP hX hY h0 _
  have := hX.isRightContinuous
  have hrc : 𝓕.rightCont = 𝓕 := Filtration.IsRightContinuous.eq
  obtain ⟨Φ, hΦ⟩ := exists_stochastic_flow hX.isCompleteFor hX.isFiltrationBrownianVec hσ hb hbdd hLip
  obtain ⟨-, -, -, h⟩ := hΦ (fun ω ↦ X ω 0) (hX.adapted 0)
  rw [hrc] at h
  filter_upwards [h X hX (ae_of_all _ fun _ ↦ rfl), h Y hY (h0.mono fun _ h ↦ h.symm)] with ω h1 h2
  rw [h1, h2]

private theorem step_coefficients {f : ℝ≥0 → ℝ} (hf : Measurable f) (hf1 : ∀ t, |f t| ≤ 1) :
    IsProgressiveFunctional (fun t (_ : C(ℝ≥0, Fin 1 → ℝ)) ↦ (Matrix.of fun _ _ ↦ f t : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      IsProgressiveFunctional (fun _ (_ : C(ℝ≥0, Fin 1 → ℝ)) ↦ (0 : Fin 1 → ℝ)) ∧
      IsBoundedCoefficients (fun t (_ : C(ℝ≥0, Fin 1 → ℝ)) ↦ (Matrix.of fun _ _ ↦ f t : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 0) ∧
      IsLipschitzCoefficients (fun t (_ : C(ℝ≥0, Fin 1 → ℝ)) ↦ (Matrix.of fun _ _ ↦ f t : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ 0) := by
  refine ⟨?_, ?_, ⟨1, fun t x ↦ ⟨fun i j ↦ by simpa using hf1 t, fun i ↦ by simp⟩⟩, fun T ↦ ⟨0, fun t _ x y ↦ by simp⟩⟩
  · intro t
    have hc : Continuous fun a : ℝ ↦ (Matrix.of fun _ _ ↦ a : Matrix (Fin 1) (Fin 1) ℝ) :=
      continuous_matrix fun _ _ ↦ continuous_id
    let _ : MeasurableSpace C(ℝ≥0, Fin 1 → ℝ) := evalFiltration (Fin 1 → ℝ) t
    have h1 : Measurable fun p : Set.Iic t × C(ℝ≥0, Fin 1 → ℝ) ↦ f p.1 := hf.comp (measurable_subtype_coe.comp measurable_fst)
    exact hc.comp_stronglyMeasurable h1.stronglyMeasurable
  · intro t
    exact stronglyMeasurable_const

private theorem isFiltrationBrownianVec_evalFiltration {n : ℕ} {W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure W]
    (hW : IsBrownianVec (fun t w ↦ w t) W) : IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin n))) W (fun t w ↦ w t) :=
  (isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced (𝓕 := evalFiltration (EuclideanSpace ℝ (Fin n)))).2
    (fun t ↦ measurable_eval t) hW

end Coefficients

namespace Internal.StochasticEquations

/-- A counterexample for the reading of [kallenberg2021], Theorem 32.14 (i), that requires a
solution with continuous paths at every sample point and adaptedness to the given filtration even
when it is incomplete. There are bounded progressive coefficients in dimension `1`, satisfying the
Lipschitz condition (8), for which weak existence and pathwise uniqueness hold from every point. On
continuous path space with Wiener measure `W`, let `B` be the canonical process and `𝓖` its raw
filtration. Then `B` is a Brownian motion for `𝓖`, and each constant `x` is `𝓖_0`-measurable. The
predicate `IsBasicTriple` requires a complete right-continuous filtration. If `X` solves the
equation for `B` under the augmentation of `𝓖` and the completion of `W`, no continuous-path
modification `Y` of `X` is adapted to the right-continuous filtration `𝓖⁺`, hence none is adapted to
`𝓖`. This includes `Y = X`. The assertion applies to every probability law `W` on this path space
under which the canonical process is Brownian. For strong existence in the sense of
`IsStrongSolution`, see `exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness`. Take
`b = 0` and `σ(t, x) = f(t)`, where `f` is the indicator of the union of the intervals
`(τ n, τ (n + 1/2)]`, `n = 0, 1, …`, with `τ u = 1 - e⁻ᵘ`. A continuous adapted version would have
finite values at time `1` on two paths `w` and `w + h`, although the difference of its increments on
`[0, τ N]` along these paths is `∑_{n < N} 1 / (n + 3/2)`. -/
theorem exists_pathwiseUniqueness_forall_modification_not_adapted :
    ∃ (σ : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ),
      IsProgressiveFunctional σ ∧ IsProgressiveFunctional b ∧ IsBoundedCoefficients σ b ∧ IsLipschitzCoefficients σ b ∧
        (∀ x, WeakExistence σ b (Measure.dirac x)) ∧ (∀ x, PathwiseUniqueness σ b (Measure.dirac x)) ∧
          ∀ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure W → IsBrownianVec (fun t w ↦ w t) W →
            IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin 1))) W (fun t w ↦ w t) ∧
              ∀ X Y : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ),
                IsSDESolution (Ω := NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W) σ b
                  ((evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W) W.completion (fun w ↦ w) X →
                (∀ t, ∀ᵐ w ∂W, Y w t = X w t) →
                  ¬ Adapted (evalFiltration (EuclideanSpace ℝ (Fin 1))).rightCont fun t w ↦ Y w t := by
  have hm : Measurable rawStepFun := measurable_const.indicator (MeasurableSet.iUnion fun n ↦ measurableSet_Ioc)
  have h1 : ∀ t, |rawStepFun t| ≤ 1 := fun t ↦ by
    unfold rawStepFun
    by_cases h : t ∈ ⋃ n : ℕ, Set.Ioc (rawTau n) (rawTau (n + 1 / 2))
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  obtain ⟨hσ, hb, hbd, hL⟩ := step_coefficients hm h1
  refine ⟨_, _, hσ, hb, hbd, hL, weakExistence_of_lipschitz hσ hb hbd hL, fun x ↦ pathwiseUniqueness_of_lipschitz hσ hb hbd hL _, ?_⟩
  intro W hW1 hW
  refine ⟨isFiltrationBrownianVec_evalFiltration hW, fun X Y hX hXY ↦ ?_⟩
  exact not_adapted hσ hb (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hW X Y hX hXY

/-- A counterexample for the reading of [kallenberg2021], Lemma 32.15 (ii), that requires
adaptedness to an incomplete target filtration for some choice of `F`. For some bounded progressive
coefficients in dimension `1`, satisfying the Lipschitz condition (8), there is a solution `(X, B)`
with `X_0 = 0` everywhere and with `X` adapted to the completed filtration induced by `X_0` and `B`.
On continuous path space let `B'` be the canonical process, `𝓖` its raw filtration, and `ξ = 0`,
which has the law of `X_0`. Under any canonical Brownian probability law `W`, `B'` is Brownian for
`𝓖`. No Borel measurable `F` with `X = F(X_0, B)` almost surely makes `F(ξ, B')` adapted to the
right-continuous filtration `𝓖⁺` or to `𝓖`. Such maps `F` exist by
`exists_measurable_eq_comp_initial_brownian`. The coefficients are those of
`exists_pathwiseUniqueness_forall_modification_not_adapted`. The example
`exists_functional_solution_not_adapted` exhibits one nonadapted choice of `F` for an equation that
also has an adapted choice. -/
theorem exists_isSDESolution_forall_functional_not_adapted :
    ∃ (σ : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → Fin 1 → ℝ),
      IsProgressiveFunctional σ ∧ IsProgressiveFunctional b ∧ IsBoundedCoefficients σ b ∧ IsLipschitzCoefficients σ b ∧
        ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
          (X : Ω → C(ℝ≥0, Fin 1 → ℝ)), IsProbabilityMeasure P ∧ IsSDESolution σ b 𝓕 P B X ∧ (∀ ω, X ω 0 = 0) ∧
            (∀ t : ℝ≥0, Measurable[(driverFiltration 1 1 t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
              MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t) ∧
            ∀ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure W → IsBrownianVec (fun t w ↦ w t) W →
              IsFiltrationBrownianVec (evalFiltration (EuclideanSpace ℝ (Fin 1))) W (fun t w ↦ w t) ∧
                ∀ F : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ), Measurable F →
                  (∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) →
                    ¬ Adapted (evalFiltration (EuclideanSpace ℝ (Fin 1))).rightCont fun t w ↦ F (0, w) t := by
  classical
  obtain ⟨σ, b, hσ, hb, hbd, hL, hex, huniq, hA⟩ := exists_pathwiseUniqueness_forall_modification_not_adapted
  refine ⟨σ, b, hσ, hb, hbd, hL, ?_⟩
  obtain ⟨W, ⟨hW1, hW2⟩, -⟩ := Kallenberg.existsUnique_isBrownianVec_eval 1
  have hBW := isFiltrationBrownianVec_evalFiltration hW2
  obtain ⟨X₀, hX₀⟩ := (exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness hσ hb hex huniq (Measure.dirac 0)).1 _ _ W
    (evalFiltration (EuclideanSpace ℝ (Fin 1))) (fun w ↦ w) (fun _ ↦ 0) hW1 hBW measurable_const (by simp [Measure.map_const])
  let X : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ) := fun w ↦ if X₀ w 0 = 0 then X₀ w else 0
  have hXX : ∀ᵐ w ∂W, X w = X₀ w := by
    filter_upwards [hX₀.ae_eq_initial] with w hw
    simp [X, hw]
  have hc : ∀ t, Measurable[(evalFiltration (EuclideanSpace ℝ (Fin 1))).completed W t] fun w ↦ X w t := fun t ↦ by
    obtain ⟨g, hg, h⟩ := (W.measurable_completionWithin_iff _ ((evalFiltration (EuclideanSpace ℝ (Fin 1))).le t) (fun w ↦ X₀ w t)).1
      (hX₀.adapted_completed t)
    refine (W.measurable_completionWithin_iff _ ((evalFiltration (EuclideanSpace ℝ (Fin 1))).le t) (fun w ↦ X w t)).2 ⟨g, hg, ?_⟩
    filter_upwards [hXX, h] with w h1 h2
    rw [h1, h2]
  have h0 := hX₀.isSDESolution_augmentation
  have hWc : IsProbabilityMeasure W.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion W
  have hle : ∀ t, (evalFiltration (EuclideanSpace ℝ (Fin 1))).completed W t ≤ (evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W t := by
    rintro t A ⟨C, hC, h⟩
    exact ⟨C, (evalFiltration (EuclideanSpace ℝ (Fin 1))).le_rightCont t C hC, h⟩
  have hsol : IsSDESolution (Ω := NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W) σ b
      ((evalFiltration (EuclideanSpace ℝ (Fin 1))).augmentation W) W.completion (fun w ↦ w) X := by
    refine Kallenberg.Internal.StochasticEquations.IsSDESolution.of_map_eq hσ hb h0 h0.isRightContinuous h0.isCompleteFor h0.isFiltrationBrownianVec
      (fun t ↦ Measurable.mono (hc t) (hle t) le_rfl) (Measure.map_congr ?_)
    have hXX' : ∀ᵐ w : NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W ∂W.completion, X w = X₀ w := hXX
    filter_upwards [hXX'] with w hw
    rw [hw]
  have hXz : ∀ w, X w 0 = 0 := fun w ↦ by by_cases h : X₀ w 0 = 0 <;> simp [X, h]
  have hd : ∀ t : ℝ≥0, Measurable[(driverFiltration 1 1 t).comap (fun w ↦ (X w 0, w)) ⊔
      MeasurableSpace.generateFrom {A | W A = 0}] fun w ↦ X w t := by
    intro t
    refine Measurable.mono (hc t) ?_ le_rfl
    refine (Kallenberg.completed_eq_generateFrom (evalFiltration (EuclideanSpace ℝ (Fin 1))) W t).le.trans
      (MeasurableSpace.generateFrom_le ?_)
    rintro C (hC | hC)
    · exact le_sup_left (a := MeasurableSpace.comap _ _) C
        ⟨Prod.snd ⁻¹' C, le_sup_right (a := MeasurableSpace.comap Prod.fst _) _ ⟨C, hC, rfl⟩, rfl⟩
    · exact le_sup_right (a := MeasurableSpace.comap _ _) C (MeasurableSpace.measurableSet_generateFrom hC)
  refine ⟨NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W, inferInstance, W.completion, _, fun w ↦ w, X, hWc, hsol, hXz, hd, ?_⟩
  intro W' hW1' hW2'
  refine ⟨isFiltrationBrownianVec_evalFiltration hW2', fun F hF hXF ↦ ?_⟩
  have hlaw : W'.map (fun _ ↦ (0 : Fin 1 → ℝ)) = W.completion.map
      (fun w : NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W ↦ X w 0) := by
    have e : (fun w : NullMeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) W ↦ X w 0) = fun _ ↦ 0 := funext hXz
    rw [e, Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  have hs := isStrongSolution_comp hsol hd hF hXF (isFiltrationBrownianVec_evalFiltration hW2') (ξ := fun _ ↦ 0) measurable_const hlaw
  exact (hA W' hW1' hW2').2 _ _ hs.isSDESolution_augmentation fun t ↦ ae_of_all _ fun w ↦ rfl

end Internal.StochasticEquations

end Kallenberg
