/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.InvariantLimit
public import Kallenberg.Internal.OneDimensionalDiffusions.StationarySpeed
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.RatioLimitLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Equivalence of positive recurrence criteria

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

local instance positiveReturnSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν : Measure ℝ}

/-- [kallenberg2021], Lemma 33.19: for a regular, recurrent diffusion in `I`, on a natural scale,
with speed measure `ν`, the following are equivalent: (i) `ν I < ∞`; (ii) the diffusion is
positive-recurrent; (iii) it has an invariant distribution. -/
theorem tfae_isPositiveRecurrentDiffusion (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) :
    [ν I < ∞, IsPositiveRecurrentDiffusion I P, ∃ π : Measure ℝ, IsInvariantDiffusionLaw I P π].TFAE := by
  classical
  tfae_have 1 → 2 := by
    intro hfin
    refine ⟨hr, ?_⟩
    intro hnull
    obtain ⟨x₀, hx₀⟩ := hP.nonempty_interior
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
    let a : ℝ := x₀ - ε₀ / 2
    let b : ℝ := x₀ + ε₀ / 2
    have ha_int : a ∈ interior I := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : a - x₀ = -(ε₀ / 2) := by dsimp [a]; ring
      rw [hsub, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hb_int : b ∈ interior I := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : b - x₀ = ε₀ / 2 := by dsimp [b]; ring
      rw [hsub, abs_of_pos (by linarith)]
      linarith
    have hab : a < b := by dsimp [a, b]; linarith
    let K : Set ℝ := Set.Icc a b
    have hK_sub_int : K ⊆ interior I := by
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · have : x₀ - ε₀ / 2 ≤ y := hy.1
        linarith
      · have : y ≤ x₀ + ε₀ / 2 := hy.2
        linarith
    have hK_sub_I : K ⊆ I := fun y hy ↦ interior_subset (hK_sub_int hy)
    have hK_compact : IsCompact K := isCompact_Icc
    have hK_meas : MeasurableSet K := measurableSet_Icc
    have ha_I : a ∈ I := hK_sub_I ⟨le_rfl, hab.le⟩
    have hνK_pos_fin := hν.measure_Icc a ha_int b hb_int hab
    have hνK_pos : 0 < ν K := hνK_pos_fin.1
    have hνK_lt_top : ν K < ∞ := hνK_pos_fin.2
    have hs : IsOnNaturalScale I P := isOnNaturalScale_of_isTimeChangeMeasure hP hν
    have hIclosed : IsClosed I := ((NaturalReturn.classify hP hs).mp hr).1
    have hν_compl : ν Iᶜ = 0 := by
      rw [← hIclosed.closure_eq]
      exact hν.measure_compl_closure
    have hν_univ : ν Set.univ = ν I := by
      calc ν Set.univ = ν (I ∪ Iᶜ) := by rw [Set.union_compl_self]
        _ = ν I + ν Iᶜ := measure_union disjoint_compl_right hIclosed.measurableSet.compl
        _ = ν I := by rw [hν_compl, add_zero]
    have hνI_pos : 0 < ν I := lt_of_lt_of_le hνK_pos (measure_mono hK_sub_I)
    have hνI_ne_zero : ν I ≠ 0 := hνI_pos.ne'
    let f : ℝ → ℝ≥0∞ := K.indicator (1 : ℝ → ℝ≥0∞)
    let g : ℝ → ℝ≥0∞ := fun _ ↦ 1
    have hf : Measurable f := measurable_const.indicator hK_meas
    have hg : Measurable g := measurable_const
    have hνf_eq : ∫⁻ y, f y ∂ν = ν K := by
      simpa [f] using lintegral_indicator_one (μ := ν) hK_meas
    have hνg_eq : ∫⁻ y, g y ∂ν = ν I := by
      calc ∫⁻ y, g y ∂ν = ν Set.univ := by simp [g]
        _ = ν I := hν_univ
    have hνf_ne : ∫⁻ y, f y ∂ν ≠ ∞ := by
      rw [hνf_eq]
      exact hνK_lt_top.ne
    have hνg_ne : ∫⁻ y, g y ∂ν ≠ 0 := by
      rw [hνg_eq]
      exact hνI_ne_zero
    let L : ℝ≥0∞ := ν K / ν I
    have hL_lt_top : L < ∞ := ENNReal.div_lt_top hνK_lt_top.ne hνI_ne_zero
    have hL_pos : 0 < L := ENNReal.div_pos hνK_pos.ne' hfin.ne
    have hratio := ae_tendsto_lintegral_div_lintegral hP hr hν hf hg hνf_ne hνg_ne ha_I
    have hratio' : ∀ᵐ ω ∂P (a : EReal), Tendsto (fun t : ℝ≥0 ↦
        (∫⁻ s in Set.Iic t, f (ω.1 s).toReal ∂lebesgueNNReal) / (t : ℝ≥0∞)) atTop (𝓝 L) := by
      filter_upwards [hratio] with ω hω
      simpa [g, L, hνf_eq, hνg_eq, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] using hω
    let H : ℝ≥0 → ContinuousPath EReal → ℝ≥0∞ := fun s ω ↦ f (ω.1 s).toReal
    have hH : Measurable (Function.uncurry H) := by
      have heval : Measurable fun p : ℝ≥0 × ContinuousPath EReal ↦ p.2.1 p.1 :=
        measurable_uncurry_of_continuous_of_measurable
          (u := fun (t : ℝ≥0) (ω : ContinuousPath EReal) ↦ ω.1 t)
          (fun ω ↦ ω.2) (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
      exact hf.comp (measurable_ereal_toReal.comp heval)
    have hSmeas : ∀ m : ℕ, Measurable fun ω : ContinuousPath EReal ↦
        ∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal := by
      intro m
      have h := Measurable.lintegral_prod_left (f := H)
        (μ := lebesgueNNReal.restrict (Set.Iic (m : ℝ≥0))) hH
      simpa [H] using h
    let F : ℕ → ContinuousPath EReal → ℝ≥0∞ := fun n ω ↦
      (∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) /
        ((n + 1 : ℕ) : ℝ≥0∞)
    have hFmeas : ∀ n : ℕ, Measurable (F n) := by
      intro n
      exact (hSmeas (n + 1)).div_const ((n + 1 : ℕ) : ℝ≥0∞)
    have hae_path : ∀ᵐ ω ∂P (a : EReal), Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 L) := by
      have hcomp : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      filter_upwards [hratio'] with ω hω
      simpa [F, Function.comp_def] using hω.comp hcomp
    have hbdd : ∀ n : ℕ, F n ≤ᵐ[P (a : EReal)] fun _ ↦ (1 : ℝ≥0∞) := by
      intro n
      refine ae_of_all _ fun ω ↦ ?_
      have hle : ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal
          ≤ ((n + 1 : ℕ) : ℝ≥0∞) := by
        calc ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal
            ≤ ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), (1 : ℝ≥0∞) ∂lebesgueNNReal := by
                refine setLIntegral_mono measurable_const (fun s _ ↦ ?_)
                by_cases hmem : (ω.1 s).toReal ∈ K <;> simp [f, hmem]
          _ = ((n + 1 : ℕ) : ℝ≥0∞) := by
                rw [setLIntegral_one, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
                norm_cast
      have hm0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (show n + 1 ≠ 0 by omega)
      have hmtop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      calc F n ω = (∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) /
            ((n + 1 : ℕ) : ℝ≥0∞) := rfl
        _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) := ENNReal.div_le_div_right hle _
        _ = 1 := ENNReal.div_self hm0 hmtop
    have : IsProbabilityMeasure (P (a : EReal)) :=
      hP.toIsDiffusion.isMarkovKernel.isProbabilityMeasure (a : EReal)
    have hDCT := tendsto_lintegral_of_dominated_convergence
      (F := F) (f := fun _ ↦ L) (bound := fun _ ↦ (1 : ℝ≥0∞))
      hFmeas hbdd (by rw [lintegral_one, measure_univ]; simp) hae_path
    have hLint : ∫⁻ _ : ContinuousPath EReal, L ∂P (a : EReal) = L := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [hLint] at hDCT
    let ms : ℝ≥0 → ℝ≥0∞ := fun s ↦ P (a : EReal) {ω | ω.1 s ∈ ((↑) '' K : Set EReal)}
    have hcoeK_meas : MeasurableSet ((↑) '' K : Set EReal) :=
      (hK_compact.image continuous_coe_real_ereal).isClosed.measurableSet
    have hev_s : ∀ s : ℝ≥0, Measurable fun ω : ContinuousPath EReal ↦ ω.1 s := fun s ↦
      (measurable_pi_apply s).comp measurable_subtype_coe
    have hconf : ∀ᵐ ω ∂P (a : EReal), ∀ t, ω.1 t ∈ ((↑) '' I : Set EReal) :=
      NaturalReturn.confined hP hr ha_I
    have hinner_s : ∀ s : ℝ≥0, ∫⁻ ω, f (ω.1 s).toReal ∂P (a : EReal) = ms s := by
      intro s
      have hcongr : (fun ω : ContinuousPath EReal ↦ f (ω.1 s).toReal) =ᵐ[P (a : EReal)]
          (fun ω ↦ if ω.1 s ∈ ((↑) '' K : Set EReal) then (1 : ℝ≥0∞) else 0) := by
        filter_upwards [hconf] with ω hω
        obtain ⟨y, -, hy⟩ := hω s
        have htoReal : (ω.1 s).toReal = y := by rw [← hy, EReal.toReal_coe]
        have hmem : (ω.1 s).toReal ∈ K ↔ ω.1 s ∈ ((↑) '' K : Set EReal) := by
          rw [htoReal, ← hy]
          constructor
          · intro h
            exact ⟨y, h, rfl⟩
          · rintro ⟨z, hz, hzy⟩
            exact EReal.coe_injective hzy ▸ hz
        by_cases h : (ω.1 s).toReal ∈ K
        · have h' : ω.1 s ∈ ((↑) '' K : Set EReal) := hmem.mp h
          simp [f, h, h']
        · have h' : ω.1 s ∉ ((↑) '' K : Set EReal) := fun h'' ↦ h (hmem.mpr h'')
          simp [f, h, h']
      have hpre_meas : MeasurableSet {ω : ContinuousPath EReal | ω.1 s ∈ ((↑) '' K : Set EReal)} :=
        hev_s s hcoeK_meas
      rw [lintegral_congr_ae hcongr]
      have hfun : (fun ω : ContinuousPath EReal ↦
          if ω.1 s ∈ ((↑) '' K : Set EReal) then (1 : ℝ≥0∞) else 0)
          = {ω : ContinuousPath EReal | ω.1 s ∈ ((↑) '' K : Set EReal)}.indicator
              (1 : ContinuousPath EReal → ℝ≥0∞) := by
        funext ω
        simp [Set.indicator]
      rw [hfun, lintegral_indicator_one hpre_meas]
    have hFint : ∀ m : ℕ, 1 ≤ m →
        ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞)
          ∂P (a : EReal)
        = (∫⁻ s in Set.Iic (m : ℝ≥0), ms s ∂lebesgueNNReal) / (m : ℝ≥0∞) := by
      intro m hm
      have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
      have hfun : (fun ω : ContinuousPath EReal ↦
          (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞))
          = fun ω : ContinuousPath EReal ↦
            (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
        funext ω
        rw [ENNReal.div_eq_inv_mul, mul_comm]
      calc
        ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞)
            ∂P (a : EReal)
            = ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹
                ∂P (a : EReal) := by
                rw [hfun]
        _ = (∫⁻ ω, ∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal ∂P (a : EReal)) *
              (m : ℝ≥0∞)⁻¹ := by
                rw [lintegral_mul_const _ (hSmeas m)]
        _ = (∫⁻ s in Set.Iic (m : ℝ≥0), ∫⁻ ω, f (ω.1 s).toReal ∂P (a : EReal)
              ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
                congr 1
                exact (lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Iic (m : ℝ≥0)))
                  (ν := P (a : EReal)) (f := H) hH.aemeasurable).symm
        _ = (∫⁻ s in Set.Iic (m : ℝ≥0), ms s ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
                congr 1
                exact lintegral_congr fun s ↦ hinner_s s
        _ = (∫⁻ s in Set.Iic (m : ℝ≥0), ms s ∂lebesgueNNReal) / (m : ℝ≥0∞) := by
                rw [ENNReal.div_eq_inv_mul, mul_comm]
    have hmarg : Tendsto ms atTop (𝓝 0) :=
      hnull.tendsto_measure_compact a ha_I K hK_sub_I hK_compact
    let ε : ℝ≥0∞ := L / 2
    have hε_pos : 0 < ε := ENNReal.div_pos hL_pos.ne' (by simp)
    have hε_lt : ε < L := ENNReal.half_lt_self hL_pos.ne' hL_lt_top.ne
    obtain ⟨r, hr⟩ := (ENNReal.tendsto_atTop_zero.mp hmarg) ε hε_pos
    have hF_le : ∀ n : ℕ, r < ((n + 1 : ℕ) : ℝ≥0) →
        ∫⁻ ω, F n ω ∂P (a : EReal) ≤ (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) + ε := by
      intro n hn
      set m : ℕ := n + 1 with hm_def
      have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
      have hrm : r ≤ (m : ℝ≥0) := hn.le
      have hsplit : Set.Iic (m : ℝ≥0) = Set.Iic r ∪ Set.Ioc r (m : ℝ≥0) := by
        ext s
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hs
          by_cases hsr : s ≤ r
          · exact Or.inl hsr
          · exact Or.inr ⟨lt_of_not_ge hsr, hs⟩
        · rintro (hs | ⟨hs1, hs2⟩)
          · exact le_trans hs hrm
          · exact hs2
      have hpart1 : ∫⁻ s in Set.Iic r, ms s ∂lebesgueNNReal ≤ (r : ℝ≥0∞) := by
        calc ∫⁻ s in Set.Iic r, ms s ∂lebesgueNNReal
            ≤ ∫⁻ s in Set.Iic r, (1 : ℝ≥0∞) ∂lebesgueNNReal := by
                refine setLIntegral_mono measurable_const (fun s _ ↦ ?_)
                exact prob_le_one
          _ = (r : ℝ≥0∞) := by
                rw [setLIntegral_one, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
      have hpart2 : ∫⁻ s in Set.Ioc r (m : ℝ≥0), ms s ∂lebesgueNNReal ≤ ε * (m : ℝ≥0∞) := by
        calc ∫⁻ s in Set.Ioc r (m : ℝ≥0), ms s ∂lebesgueNNReal
            ≤ ∫⁻ s in Set.Ioc r (m : ℝ≥0), ε ∂lebesgueNNReal := by
                refine setLIntegral_mono measurable_const (fun s hs ↦ ?_)
                exact hr s hs.1.le
          _ = ε * lebesgueNNReal (Set.Ioc r (m : ℝ≥0)) := by
                rw [setLIntegral_const]
          _ ≤ ε * (m : ℝ≥0∞) := by
                have hle_m : lebesgueNNReal (Set.Ioc r (m : ℝ≥0)) ≤ (m : ℝ≥0∞) := by
                  calc lebesgueNNReal (Set.Ioc r (m : ℝ≥0))
                      ≤ lebesgueNNReal (Set.Iic (m : ℝ≥0)) := measure_mono (fun s hs ↦ hs.2)
                    _ = (m : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic (m : ℝ≥0)
                simpa [mul_comm] using mul_le_mul_left hle_m ε
      have hlin : ∫⁻ s in Set.Iic (m : ℝ≥0), ms s ∂lebesgueNNReal
          ≤ (r : ℝ≥0∞) + ε * (m : ℝ≥0∞) := by
        rw [hsplit]
        exact le_trans (lintegral_union_le ms (Set.Iic r) (Set.Ioc r (m : ℝ≥0)))
          (add_le_add hpart1 hpart2)
      have hdiv := ENNReal.div_le_div_right hlin (m : ℝ≥0∞)
      have hadd_div : ((r : ℝ≥0∞) + ε * (m : ℝ≥0∞)) / (m : ℝ≥0∞)
          = (r : ℝ≥0∞) / (m : ℝ≥0∞) + ε := by
        rw [ENNReal.add_div]
        congr 1
        exact ENNReal.mul_div_cancel_right hm0 hmtop
      have hFint_m := hFint m (by omega)
      calc ∫⁻ ω, F n ω ∂P (a : EReal)
          = (∫⁻ s in Set.Iic (m : ℝ≥0), ms s ∂lebesgueNNReal) / (m : ℝ≥0∞) := by
              simpa [F, m] using hFint_m
        _ ≤ ((r : ℝ≥0∞) + ε * (m : ℝ≥0∞)) / (m : ℝ≥0∞) := hdiv
        _ = (r : ℝ≥0∞) / (m : ℝ≥0∞) + ε := hadd_div
        _ = (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) + ε := by rfl
    obtain ⟨N, hN⟩ := (Filter.Tendsto.eventually_gt_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ≥0)) r).exists
    have hbound_ev : ∀ᶠ n : ℕ in atTop,
        ∫⁻ ω, F n ω ∂P (a : EReal) ≤ (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) + ε := by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      refine hF_le n ?_
      exact lt_of_lt_of_le hN (Nat.cast_le.mpr (by omega))
    have hbound_tendsto : Tendsto (fun n : ℕ ↦ (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) + ε)
        atTop (𝓝 ε) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      have hzero : Tendsto (fun n : ℕ ↦ (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ (r : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hinv_real : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
          have hmul : Tendsto (fun n : ℕ ↦ (r : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹)) atTop
              (𝓝 ((r : ℝ) * 0)) := tendsto_const_nhds.mul hinv_real
          simpa [div_eq_mul_inv, mul_zero] using hmul
        have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((r : ℝ) / ((n + 1 : ℕ) : ℝ)))
            atTop (𝓝 0) := by
          simpa using ENNReal.tendsto_ofReal hreal
        refine hof.congr' (Eventually.of_forall fun n ↦ ?_)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        change ENNReal.ofReal ((r : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          (r : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞)
        rw [← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_natCast (n + 1),
          ← ENNReal.ofReal_div_of_pos hpos]
      simpa using hzero.add tendsto_const_nhds
    have hL_le : L ≤ ε := le_of_tendsto_of_tendsto hDCT hbound_tendsto hbound_ev
    exact (not_le.mpr hε_lt) hL_le
  tfae_have 2 → 3 := fun hpos ↦ exists_isInvariantDiffusionLaw hP hpos
  tfae_have 3 → 1 := by
    rintro ⟨π, hπ⟩
    exact StationarySpeed.finite hP hr hν hπ
  tfae_finish

end Kallenberg.Internal.OneDimensionalDiffusions
