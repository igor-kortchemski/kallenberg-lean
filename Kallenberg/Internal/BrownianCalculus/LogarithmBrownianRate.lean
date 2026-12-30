/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.MartingaleLogarithm
public import Kallenberg.Internal.BrownianCalculus.BrownianPointAvoidance
public import Kallenberg.Internal.BrownianCalculus.AnalyticBrownianRate
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.ComplexMartingales
public import Kallenberg.Internal.BrownianCalculus.PlanarCoordinates
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.MonotoneLimit
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths

/-! # Auxiliary results: the rate of the logarithm along a planar Brownian motion tends to infinity

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Planar coordinates and Brownian path facts -/

/-! ### Integrals of positive continuous functions -/

/-! ### Real and imaginary parts of complex local martingales -/

/-! ### Monotone functions and natural times -/

/-- Almost surely, the inverse squared norm of a planar Brownian motion started at `z ≠ 0` is
integrable on every `(0, t]` and its integral is strictly increasing. -/
private lemma ae_integrableOn_and_strictMono_inv_sq_norm_brownian {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) {z : ℂ} (hz : z ≠ 0) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹)
        (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t,
        (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) := by
  classical
  let Z : ℝ≥0 → Ω → ℂ := fun t ω => z + planeToComplex (B t ω)
  let V : ℝ≥0 → Ω → ℝ := fun t ω => (‖Z t ω‖ ^ 2)⁻¹
  have hZ0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω ≠ 0 := by
    have hhit : ∀ᵐ ω ∂P, hittingPos B {complexToPlane (-z)} ω = ⊤ :=
      ae_hittingPos_singleton_eq_top (by norm_num : 2 ≤ 2) hB (complexToPlane (-z))
    have hB0 := eval_zero_ae_eq_zero_of_isBrownianVec hB
    filter_upwards [hhit, hB0] with ω hhitω hB0ω t hZt
    by_cases ht : t = 0
    · subst ht
      have hz0 : z = 0 := by simpa [Z, hB0ω, planeToComplex_zero] using hZt
      exact hz hz0
    · have hsum : z + planeToComplex (B t ω) = 0 := by simpa [Z] using hZt
      have hplt : planeToComplex (B t ω) = -z :=
        eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)
      have hBt : B t ω = complexToPlane (-z) := by
        have := congrArg complexToPlane hplt
        simpa [complexToPlane_planeToComplex] using this
      have hnot := (hittingPos_eq_top_iff.mp hhitω) t (pos_iff_ne_zero.mpr ht)
      exact hnot (by simp [hBt])
  filter_upwards [hZ0, ae_continuous_brownianVec_fin_two hB] with ω hZ0ω hBcont
  have hZcont : Continuous fun t : ℝ≥0 => Z t ω :=
    continuous_const.add (continuous_planeToComplex.comp hBcont)
  have hVcont : Continuous fun s : ℝ≥0 => V s ω := by
    have hsq : Continuous fun s : ℝ≥0 => ‖Z s ω‖ ^ 2 := (hZcont.norm).pow 2
    refine hsq.inv₀ fun s => ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hZ0ω s))
  have hInt : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => V s ω) (Set.Ioc 0 t)
      lebesgueNNReal := by
    intro t
    refine hVcont.continuousOn.integrableOn_of_subset_isCompact (K := Set.Icc 0 t)
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self ?_
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hpos_interval : ∀ a b : ℝ≥0, a < b →
      0 < ∫ s in Set.Ioc a b, V s ω ∂lebesgueNNReal := by
    intro a b hab
    have hgint_b : IntegrableOn (fun s : ℝ≥0 => V s ω) (Set.Ioc a b) lebesgueNNReal := by
      refine (hInt b).mono_set ?_
      intro s hs
      exact ⟨lt_of_le_of_lt zero_le hs.1, hs.2⟩
    have hnonneg : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Ioc a b)]
        (fun s : ℝ≥0 => V s ω) :=
      Eventually.of_forall fun s => by
        dsimp [V]
        exact inv_nonneg.mpr (sq_nonneg _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hgint_b]
    have hsupp : Set.Ioc a b ⊆ Function.support (fun s : ℝ≥0 => V s ω) ∩ Set.Ioc a b := by
      intro s hs
      refine ⟨?_, hs⟩
      dsimp [V]
      exact inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hZ0ω s)))
    have hIoc_pos : 0 < lebesgueNNReal (Set.Ioc a b) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact tsub_pos_of_lt (ENNReal.coe_lt_coe.mpr hab)
    exact lt_of_lt_of_le hIoc_pos (measure_mono hsupp)
  refine ⟨fun t => hInt t, ?_⟩
  intro a b hab
  have hsplit : (∫ s in Set.Ioc 0 b, V s ω ∂lebesgueNNReal) =
      (∫ s in Set.Ioc 0 a, V s ω ∂lebesgueNNReal) +
        (∫ s in Set.Ioc a b, V s ω ∂lebesgueNNReal) := by
    have hunion : Set.Ioc (0 : ℝ≥0) a ∪ Set.Ioc a b = Set.Ioc 0 b :=
      Set.Ioc_union_Ioc_eq_Ioc zero_le hab.le
    rw [← hunion, setIntegral_union]
    · refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    · exact measurableSet_Ioc
    · exact hInt a
    · refine (hInt b).mono_set ?_
      intro s hs
      exact ⟨lt_of_le_of_lt zero_le hs.1, hs.2⟩
  have hpos := hpos_interval a b hab
  linarith

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for the multivalued logarithm: let `B`
be a complex Brownian motion started at `z ≠ 0`. Then almost surely the rate
`∫_0^t |B_s|⁻² ds` of `log B` is finite, strictly increasing in `t`, and tends to infinity. -/
theorem strictMono_and_tendsto_integral_inv_sq_norm_brownian {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) {z : ℂ}
    (hz : z ≠ 0) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) ∧
        Tendsto (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) atTop atTop := by
  classical
  let Z : ℝ≥0 → Ω → ℂ := fun t ω => z + planeToComplex (B t ω)
  let V : ℝ≥0 → Ω → ℝ := fun t ω => (‖Z t ω‖ ^ 2)⁻¹
  let F : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal
  let Q : ℝ≥0 → Ω → ℝ :=
    finiteVariationIntegral (fun t ω => (‖Z t ω‖ ^ 2)⁻¹) (fun t _ => (t : ℝ))
  have hstrict : ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹)
        (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t,
        (‖z + planeToComplex (B s ω)‖ ^ 2)⁻¹ ∂lebesgueNNReal) :=
    ae_integrableOn_and_strictMono_inv_sq_norm_brownian hB hz
  have hrec := ae_forall_ball_frequently_mem_planar hB z
  have hZ0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z t ω ≠ 0 := by
    have hhit : ∀ᵐ ω ∂P, hittingPos B {complexToPlane (-z)} ω = ⊤ :=
      ae_hittingPos_singleton_eq_top (by norm_num : 2 ≤ 2) hB (complexToPlane (-z))
    have hB0 := eval_zero_ae_eq_zero_of_isBrownianVec hB
    filter_upwards [hhit, hB0] with ω hhitω hB0ω t hZt
    by_cases ht : t = 0
    · subst ht
      have hz0 : z = 0 := by simpa [Z, hB0ω, planeToComplex_zero] using hZt
      exact hz hz0
    · have hsum : z + planeToComplex (B t ω) = 0 := by simpa [Z] using hZt
      have hplt : planeToComplex (B t ω) = -z :=
        eq_neg_of_add_eq_zero_left (by rwa [add_comm] at hsum)
      have hBt : B t ω = complexToPlane (-z) := by
        have := congrArg complexToPlane hplt
        simpa [complexToPlane_planeToComplex] using this
      have hnot := (hittingPos_eq_top_iff.mp hhitω) t (pos_iff_ne_zero.mpr ht)
      exact hnot (by simp [hBt])
  obtain ⟨𝓖, -, h𝓖complete, h𝓖rc, h𝓖Brownian⟩ :=
    exists_completeInduced_of_isBrownianVec (P := P) (B := B) hB
  let nodeCompletionProbabilityMeasure : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  let nodeRightContinuousGallery : 𝓖.IsRightContinuous := h𝓖rc
  have hZiso : IsComplexIsotropicWithRate 𝓖 P.completion Z (fun t _ => (t : ℝ)) :=
    (isIsotropicWithRate_brownian (P := P.completion) (𝓕 := 𝓖) h𝓖complete).2 B h𝓖Brownian z
  have hZ0c : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, Z t ω ≠ 0 := hZ0
  have hlog := isComplexIsotropicWithRate_log (P := P.completion) (𝓕 := 𝓖)
    h𝓖complete hZiso hZ0c
  obtain ⟨L, hLad, hLc, hLZ⟩ := hlog.1
  have hLiso : IsComplexIsotropicWithRate 𝓖 P.completion L
      (finiteVariationIntegral (fun t ω => (‖Z t ω‖ ^ 2)⁻¹) (fun t _ => (t : ℝ))) :=
    hlog.2 L hLad hLc hLZ
  have hL_re : IsContinuousLocalMartingale 𝓖 P.completion (fun t ω => (L t ω).re) :=
    isContinuousLocalMartingale_re_of_complex hLiso.isContinuousLocalMartingale
  have hconv_L := ae_tendsto_of_terminalValue_lt_top (P := P.completion) (𝓕 := 𝓖)
    h𝓖complete hL_re hLiso.isCovariation_re
  have htop_ae : ∀ᵐ ω ∂P, (⨆ t : ℝ≥0, ENNReal.ofReal (F t ω)) = ⊤ := by
    filter_upwards [hconv_L, hrec, hLZ] with ω hconvω hrecω hLZω
    by_contra hne
    have hQeqF : (fun t : ℝ≥0 => Q t ω) = fun t : ℝ≥0 => F t ω := by
      funext t
      simpa [Q, F, V] using finiteVariationIntegral_time_eq_integral (V := V) t ω
    have hterm : terminalValue Q ω < ⊤ := by
      have hterm_eq : terminalValue Q ω = ⨆ t : ℝ≥0, ENNReal.ofReal (F t ω) := by
        change (⨆ t : ℝ≥0, ENNReal.ofReal (Q t ω)) = _
        exact iSup_congr fun t => by rw [congrFun hQeqF t]
      rw [hterm_eq]
      exact lt_top_iff_ne_top.mpr hne
    obtain ⟨l, hLlim⟩ := hconvω hterm
    have hLnat : Tendsto (fun n : ℕ => (L (n : ℝ≥0) ω).re) atTop (𝓝 l) :=
      hLlim.comp tendsto_natCast_atTop_atTop
    have hnorm_nat : Tendsto (fun n : ℕ => ‖Z (n : ℝ≥0) ω‖) atTop (𝓝 (Real.exp l)) := by
      have hexp : Tendsto (fun n : ℕ => Real.exp ((L (n : ℝ≥0) ω).re)) atTop
          (𝓝 (Real.exp l)) :=
        (Real.continuous_exp.tendsto l).comp hLnat
      have hEq : (fun n : ℕ => Real.exp ((L (n : ℝ≥0) ω).re)) =
          fun n : ℕ => ‖Z (n : ℝ≥0) ω‖ := by
        funext n
        rw [← hLZω (n : ℝ≥0), Complex.norm_exp]
      rwa [hEq] at hexp
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hnorm_nat 1 (by norm_num : (0 : ℝ) < 1)
    have hinf1 : {n : ℕ | Z (n : ℝ≥0) ω ∈ Metric.ball (1 : ℂ) (1 / 2)}.Infinite := by
      simpa [Z] using hrecω (1 : ℂ) (1 / 2) (by norm_num)
    have hinf2 : {n : ℕ | Z (n : ℝ≥0) ω ∈ Metric.ball (10 : ℂ) (1 / 2)}.Infinite := by
      simpa [Z] using hrecω (10 : ℂ) (1 / 2) (by norm_num)
    obtain ⟨n₁, hn₁mem, hn₁gt⟩ := hinf1.exists_gt N₀
    obtain ⟨n₂, hn₂mem, hn₂gt⟩ := hinf2.exists_gt N₀
    have hd1 : ‖Z (n₁ : ℝ≥0) ω - (1 : ℂ)‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hn₁mem
    have hnorm1 : ‖Z (n₁ : ℝ≥0) ω‖ < (3 : ℝ) / 2 := by
      have htri : ‖Z (n₁ : ℝ≥0) ω‖ ≤ ‖Z (n₁ : ℝ≥0) ω - 1‖ + ‖(1 : ℂ)‖ := by
        calc
          ‖Z (n₁ : ℝ≥0) ω‖ = ‖(Z (n₁ : ℝ≥0) ω - 1) + 1‖ := by ring_nf
          _ ≤ ‖Z (n₁ : ℝ≥0) ω - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      have hnorm_one : ‖(1 : ℂ)‖ = 1 := norm_one
      linarith
    have hd2 : ‖Z (n₂ : ℝ≥0) ω - (10 : ℂ)‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hn₂mem
    have hnorm2 : (19 : ℝ) / 2 < ‖Z (n₂ : ℝ≥0) ω‖ := by
      have htri : ‖(10 : ℂ)‖ ≤ ‖Z (n₂ : ℝ≥0) ω‖ + ‖Z (n₂ : ℝ≥0) ω - (10 : ℂ)‖ := by
        have hnorm_decomp : ‖(10 : ℂ)‖ =
            ‖Z (n₂ : ℝ≥0) ω + ((10 : ℂ) - Z (n₂ : ℝ≥0) ω)‖ := by
          congr 1
          ring
        calc
          ‖(10 : ℂ)‖ = ‖Z (n₂ : ℝ≥0) ω + ((10 : ℂ) - Z (n₂ : ℝ≥0) ω)‖ := hnorm_decomp
          _ ≤ ‖Z (n₂ : ℝ≥0) ω‖ + ‖(10 : ℂ) - Z (n₂ : ℝ≥0) ω‖ := norm_add_le _ _
          _ = ‖Z (n₂ : ℝ≥0) ω‖ + ‖Z (n₂ : ℝ≥0) ω - (10 : ℂ)‖ := by rw [norm_sub_rev]
      have hnorm10 : ‖(10 : ℂ)‖ = 10 := by norm_num
      linarith
    have hnear1 : Real.exp l < ‖Z (n₁ : ℝ≥0) ω‖ + 1 := by
      have h := hN₀ n₁ hn₁gt.le
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    have hnear2 : ‖Z (n₂ : ℝ≥0) ω‖ < Real.exp l + 1 := by
      have h := hN₀ n₂ hn₂gt.le
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hdiff : ‖Z (n₂ : ℝ≥0) ω‖ - ‖Z (n₁ : ℝ≥0) ω‖ < 2 := by linarith
    have hbig : 8 < ‖Z (n₂ : ℝ≥0) ω‖ - ‖Z (n₁ : ℝ≥0) ω‖ := by linarith
    linarith
  filter_upwards [hstrict, htop_ae] with ω hStrict htopω
  refine ⟨hStrict.1, hStrict.2, ?_⟩
  have htend := tendsto_atTop_of_iSup_ofReal_eq_top hStrict.2.monotone htopω
  simpa [F, V, Z] using htend

end Kallenberg.Internal.BrownianCalculus
