/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonProductTailBound
public import Kallenberg.Internal.PointProcesses.PoissonProductDecoupling
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.PiSystem

/-! Basic identities and convergence estimates for the `oneSubExpNeg` kernel and the exceptional
value `∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Truncation marginals of an indicator -/

/-- Check of `truncMarginalFst` and `truncMarginalSnd`: for the indicator function of `A × B`, they
are `f₁(s) = 1_A(s) ν(B)` and `f₂(t) = 1_B(t) μ(A)`. -/
theorem truncMarginal_indicator_prod {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) (ν : Measure T) {A : Set S} {B : Set T}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    truncMarginalFst ν ((A ×ˢ B).indicator fun _ ↦ 1) = A.indicator (fun _ ↦ ν B) ∧
      truncMarginalSnd μ ((A ×ˢ B).indicator fun _ ↦ 1) = B.indicator (fun _ ↦ μ A) := by
  constructor
  · funext s
    rw [truncMarginalFst]
    by_cases hs : s ∈ A
    · have hfun : (fun t ↦ min (((A ×ˢ B).indicator fun _ ↦ (1 : ℝ≥0∞)) (s, t)) 1) =
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext t
        by_cases ht : t ∈ B <;> simp [hs, ht]
      rw [hfun, lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ]
      simp [Set.indicator_of_mem hs]
    · have hfun : (fun t ↦ min (((A ×ˢ B).indicator fun _ ↦ (1 : ℝ≥0∞)) (s, t)) 1) = 0 := by
        funext t
        by_cases ht : t ∈ B <;> simp [hs, ht]
      rw [hfun, lintegral_zero_fun]
      simp [hs]
  · funext t
    rw [truncMarginalSnd]
    by_cases ht : t ∈ B
    · have hfun : (fun s ↦ min (((A ×ˢ B).indicator fun _ ↦ (1 : ℝ≥0∞)) (s, t)) 1) =
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext s
        by_cases hs : s ∈ A <;> simp [hs, ht]
      rw [hfun, lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
      simp [Set.indicator_of_mem ht]
    · have hfun : (fun s ↦ min (((A ×ˢ B).indicator fun _ ↦ (1 : ℝ≥0∞)) (s, t)) 1) = 0 := by
        funext s
        by_cases hs : s ∈ A <;> simp [hs, ht]
      rw [hfun, lintegral_zero_fun]
      simp [ht]

/-! ### Target 5: the value `∞` must be excluded -/

/-- Check of 15.21: the value `∞` must be excluded in the criterion. On two points, with
`μ = δ₀ + δ₁` and `f = ∞` at `(0, 1)` only, the function `f` is non-diagonal and the three
conditions hold, but `ξ η f = ∞` with positive probability. -/
theorem not_ae_lintegral_prod_lt_top_of_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ η : Ω → Measure Bool} {μ : Measure Bool}
    (hμ : μ = Measure.dirac false + Measure.dirac true) (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P) {f : Bool × Bool → ℝ≥0∞}
    (hf : f = fun z ↦ if z = (false, true) then ∞ else 0) :
    (∀ x, f (x, x) = 0) ∧ (∀ x, max (truncMarginalFst μ f x) (truncMarginalSnd μ f x) ≤ 1) ∧
      ∫⁻ z, min (f z) 1 ∂μ.prod μ = 1 ∧ ¬ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞ := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  have hμfin : IsFiniteMeasure μ := by
    rw [hμ]
    infer_instance
  let _ := hμfin
  rw [hf]
  have htruncFst : ∀ x : Bool, truncMarginalFst μ (fun z : Bool × Bool ↦
      if z = (false, true) then (∞ : ℝ≥0∞) else 0) x =
      if x = false then 1 else 0 := by
    intro x
    rw [truncMarginalFst, hμ]
    by_cases hx : x = false
    · subst hx
      have hfun : (fun t : Bool ↦ min (if (false, t) = (false, true) then (∞ : ℝ≥0∞) else 0) 1) =
          fun t : Bool ↦ if t = true then 1 else 0 := by
        funext t
        by_cases ht : t = true <;> simp [ht]
      rw [hfun, lintegral_add_measure]
      change (∫⁻ t : Bool, (if t = true then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac false)) +
        (∫⁻ t : Bool, (if t = true then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac true)) = _
      rw [lintegral_dirac, lintegral_dirac]
      simp
    · have hx' : x = true := Bool.eq_true_of_not_eq_false hx
      subst hx'
      have hfun : (fun t : Bool ↦ min (if (true, t) = (false, true) then (∞ : ℝ≥0∞) else 0) 1) =
          fun _ : Bool ↦ 0 := by
        funext t
        by_cases ht : t = true <;> simp [ht]
      rw [hfun, lintegral_add_measure]
      change (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(Measure.dirac false)) +
        (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(Measure.dirac true)) = _
      simp
  have htruncSnd : ∀ x : Bool, truncMarginalSnd μ (fun z : Bool × Bool ↦
      if z = (false, true) then (∞ : ℝ≥0∞) else 0) x =
      if x = true then 1 else 0 := by
    intro x
    rw [truncMarginalSnd, hμ]
    by_cases hx : x = true
    · subst hx
      have hfun : (fun s : Bool ↦ min (if (s, true) = (false, true) then (∞ : ℝ≥0∞) else 0) 1) =
          fun s : Bool ↦ if s = false then 1 else 0 := by
        funext s
        by_cases hs : s = false <;> simp [hs]
      rw [hfun, lintegral_add_measure]
      change (∫⁻ s : Bool, (if s = false then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac false)) +
        (∫⁻ s : Bool, (if s = false then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac true)) = _
      rw [lintegral_dirac, lintegral_dirac]
      simp
    · have hx' : x = false := Bool.eq_false_of_not_eq_true hx
      subst hx'
      have hfun : (fun s : Bool ↦ min (if (s, false) = (false, true) then (∞ : ℝ≥0∞) else 0) 1) =
          fun _ : Bool ↦ 0 := by
        funext s
        by_cases hs : s = false <;> simp [hs]
      rw [hfun, lintegral_add_measure]
      change (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(Measure.dirac false)) +
        (∫⁻ _ : Bool, (0 : ℝ≥0∞) ∂(Measure.dirac true)) = _
      simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp
  · intro x
    rw [htruncFst x, htruncSnd x]
    cases x <;> simp
  · have hmeas : Measurable (fun z : Bool × Bool ↦
        min (if z = (false, true) then (∞ : ℝ≥0∞) else 0) 1) := by fun_prop
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hfun2 : (fun s : Bool ↦ ∫⁻ t, min (if (s, t) = (false, true) then (∞ : ℝ≥0∞) else 0) 1
        ∂μ) = fun s : Bool ↦ if s = false then 1 else 0 :=
      funext fun s => htruncFst s
    rw [hfun2, hμ, lintegral_add_measure]
    have hsplit : (∫⁻ s : Bool, (if s = false then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac false)) +
        (∫⁻ s : Bool, (if s = false then (1 : ℝ≥0∞) else 0) ∂(Measure.dirac true)) = 1 := by
      rw [lintegral_dirac, lintegral_dirac]
      simp
    exact hsplit
  · let A : Set Ω := {ω | 0 < ξ ω {false}}
    let B : Set Ω := {ω | 0 < η ω {true}}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const
        ((Measure.measurable_coe (measurableSet_singleton false)).comp hξ.measurable)
    have hB_meas : MeasurableSet B :=
      measurableSet_lt measurable_const
        ((Measure.measurable_coe (measurableSet_singleton true)).comp hη.measurable)
    have hXtop : ∀ ω ∈ A ∩ B, (∫⁻ z, (if z = (false, true) then (∞ : ℝ≥0∞) else 0)
        ∂(ξ ω).prod (η ω)) = ∞ := by
      rintro ω ⟨hωA, hωB⟩
      have hfun : (fun z : Bool × Bool ↦ if z = (false, true) then (∞ : ℝ≥0∞) else 0) =
          ({(false, true)} : Set (Bool × Bool)).indicator (fun _ ↦ ∞) := by
        funext z
        simp [Set.indicator_apply]
      rw [hfun, lintegral_indicator (measurableSet_singleton _)]
      rw [lintegral_const, Measure.restrict_apply_univ]
      have hprod : ((ξ ω).prod (η ω)) {(false, true)} = ξ ω {false} * η ω {true} := by
        rw [show ({(false, true)} : Set (Bool × Bool)) =
          ({false} : Set Bool) ×ˢ ({true} : Set Bool) by ext z; simp]
        exact Measure.prod_prod {false} {true}
      rw [hprod]
      have hpos : 0 < ξ ω {false} * η ω {true} := ENNReal.mul_pos_iff.2 ⟨hωA, hωB⟩
      exact ENNReal.top_mul (ne_of_gt hpos)
    have hPAB_pos : 0 < P (A ∩ B) := by
      have hμfalse : μ {false} = 1 := by rw [hμ]; simp
      have hμtrue : μ {true} = 1 := by rw [hμ]; simp
      have hPA : P A = ENNReal.oneSubExpNeg 1 := by
        simpa [A, hμfalse] using measure_poisson_pos hξ (B := {false}) (measurableSet_singleton false)
      have hPB : P B = ENNReal.oneSubExpNeg 1 := by
        simpa [B, hμtrue] using measure_poisson_pos hη (B := {true}) (measurableSet_singleton true)
      have hindAB : P (A ∩ B) = P A * P B := by
        have hcounts : IndepFun (fun ω => ξ ω {false}) (fun ω => η ω {true}) P :=
          hind.comp (Measure.measurable_coe (measurableSet_singleton false))
            (Measure.measurable_coe (measurableSet_singleton true))
        have hm := hcounts.measure_inter_preimage_eq_mul {x : ℝ≥0∞ | 0 < x} {x : ℝ≥0∞ | 0 < x}
          (measurableSet_lt measurable_const measurable_id)
          (measurableSet_lt measurable_const measurable_id)
        simpa only [A, B, Set.preimage_ofPred_eq] using hm
      rw [hindAB, hPA, hPB]
      have hψpos : 0 < ENNReal.oneSubExpNeg 1 := by
        rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) by norm_num, oneSubExpNeg_spec.1]
        apply ENNReal.ofReal_pos.2
        have hlt : Real.exp (-((1 : ℝ≥0) : ℝ)) < 1 := by
          rw [show -((1 : ℝ≥0) : ℝ) = (-1 : ℝ) by norm_num, ← Real.exp_zero]
          exact Real.exp_lt_exp.mpr (by norm_num)
        linarith
      exact ENNReal.mul_pos_iff.2 ⟨hψpos, hψpos⟩
    have hsub : A ∩ B ⊆ {ω | ¬ (∫⁻ z, (if z = (false, true) then (∞ : ℝ≥0∞) else 0)
        ∂(ξ ω).prod (η ω)) < ∞} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_lt]
      exact ge_of_eq (hXtop ω hω)
    intro hae
    rw [ae_iff] at hae
    have hle : P (A ∩ B) ≤ P {ω | ¬ (∫⁻ z, (if z = (false, true) then (∞ : ℝ≥0∞) else 0)
        ∂(ξ ω).prod (η ω)) < ∞} := measure_mono hsub
    rw [hae] at hle
    exact (ne_of_gt hPAB_pos) (le_antisymm hle bot_le)

/-! ### Helpers for the finiteness criterion -/

/-- For `z ≠ ∞`, `oneSubExpNeg z = ofReal (1 - exp (-z.toReal))`. -/
lemma oneSubExpNeg_eq_ofReal_toReal {z : ℝ≥0∞} (hz : z ≠ ∞) :
    ENNReal.oneSubExpNeg z = ENNReal.ofReal (1 - Real.exp (-z.toReal)) := by
  have hzco : ((z.toNNReal : ℝ≥0) : ℝ≥0∞) = z := ENNReal.coe_toNNReal hz
  conv_lhs => rw [← hzco]
  rw [oneSubExpNeg_spec.1]
  congr 2

/-- As `n → ∞`, `oneSubExpNeg ((n + 1)⁻¹ * x)` tends to `1` if `x = ∞` and to `0` otherwise. -/
lemma tendsto_oneSubExpNeg_inv_mul (x : ℝ≥0∞) :
    Tendsto (fun n : ℕ => ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * x)) atTop
      (𝓝 (if x = ∞ then 1 else 0)) := by
  by_cases hx : x = ∞
  · rw [ite_eq_left hx, hx]
    have hne : ∀ n : ℕ, (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ 0 := by
      intro n
      simp
    have hfun : (fun n : ℕ => ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∞)) =
        fun _ => 1 := by
      funext n
      rw [ENNReal.mul_top (hne n)]
      exact oneSubExpNeg_spec.2
    rw [hfun]
    exact tendsto_const_nhds
  · rw [ite_eq_right hx]
    have hxreal : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    rw [hxreal]
    have hlim : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) * x.toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa only [zero_mul] using h1.mul_const x.toReal
    have hfun : (fun n : ℕ => ENNReal.oneSubExpNeg
        (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal x.toReal)) =
        fun n : ℕ => ENNReal.ofReal (1 - Real.exp (-((((n + 1 : ℕ) : ℝ)⁻¹) * x.toReal))) := by
      funext n
      have hfin : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal x.toReal) ≠ ∞ := by
        exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by simp)) ENNReal.ofReal_ne_top
      rw [oneSubExpNeg_eq_ofReal_toReal hfin]
      congr 1
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    rw [hfun]
    have hexp : Tendsto (fun n : ℕ => Real.exp (-((((n + 1 : ℕ) : ℝ)⁻¹) * x.toReal)))
        atTop (𝓝 1) := by
      have hneg : Tendsto (fun n : ℕ => -((((n + 1 : ℕ) : ℝ)⁻¹) * x.toReal))
          atTop (𝓝 0) := by
        simpa only [neg_zero] using hlim.neg
      simpa only [Real.exp_zero, Function.comp_def] using
        (Real.continuous_exp.tendsto 0).comp hneg
    have hsub : Tendsto (fun n : ℕ => 1 - Real.exp (-((((n + 1 : ℕ) : ℝ)⁻¹) * x.toReal)))
        atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
      simpa only [sub_self] using this
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hsub

/-- As `n → ∞`, `∫ oneSubExpNeg ((n + 1)⁻¹ * X)` tends to `P {X = ∞}`. -/
lemma tendsto_lintegral_oneSubExpNeg_inv_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P)
      atTop (𝓝 (P {ω | X ω = ∞})) := by
  let g : Ω → ℝ≥0∞ := hX.mk X
  have hg : Measurable g := hX.measurable_mk
  have hXg : X =ᵐ[P] g := hX.ae_eq_mk
  have hfun_eq : (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P) =
      fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * g ω) ∂P := by
    funext n
    refine lintegral_congr_ae (hXg.mono fun ω hω => ?_)
    change ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) =
      ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * g ω)
    rw [hω]
  rw [hfun_eq]
  have hF_meas : ∀ n : ℕ, AEMeasurable (fun ω => ENNReal.oneSubExpNeg
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * g ω)) P := fun n =>
    (measurable_oneSubExpNeg.comp (measurable_const.mul hg)).aemeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * g ω) ≤ 1 :=
    fun _ => Filter.Eventually.of_forall fun _ => oneSubExpNeg_le_one _
  have hfin : ∫⁻ _, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => ENNReal.oneSubExpNeg
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * g ω)) atTop (𝓝 (if g ω = ∞ then 1 else 0)) :=
    Filter.Eventually.of_forall fun ω => tendsto_oneSubExpNeg_inv_mul (g ω)
  have htend := tendsto_lintegral_of_dominated_convergence' (bound := fun _ => 1)
    hF_meas hbound hfin hlim
  have hlimset : ∫⁻ ω, (if g ω = ∞ then 1 else 0) ∂P = P {ω | g ω = ∞} := by
    have hset : MeasurableSet {ω | g ω = ∞} :=
      MeasurableSet.preimage (measurableSet_singleton ∞) hg
    have hfun : (fun ω => if g ω = ∞ then (1 : ℝ≥0∞) else 0) =
        {ω | g ω = ∞}.indicator (fun _ => 1) := by
      funext ω
      by_cases hω : g ω = ∞ <;> simp [hω]
    rw [hfun]
    change ∫⁻ ω : Ω, {ω | g ω = ∞}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P = P {ω | g ω = ∞}
    rw [lintegral_indicator hset (fun _ : Ω => (1 : ℝ≥0∞))]
    rw [lintegral_const, Measure.restrict_apply_univ]
    simp
  rw [hlimset] at htend
  have hmeas_eq : P {ω | g ω = ∞} = P {ω | X ω = ∞} := by
    apply measure_congr
    have hnull : P {ω | X ω ≠ g ω} = 0 := ae_iff.1 hXg
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hnull
      intro ω hω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hω ⊢
      intro h
      exact hω.2 (by rw [h, hω.1])
    · refine measure_mono_null ?_ hnull
      intro ω hω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hω ⊢
      intro h
      exact hω.2 (by rw [← h, hω.1])
  rwa [hmeas_eq] at htend

/-- [kallenberg2021], Theorem 15.21, first assertion: for independent Poisson processes `ξ`, `η`
with the same intensity and a measurable, non-diagonal `f ≥ 0` on `S²`, the integral `ξ η f` is
almost surely finite iff `ξ² f` is. Here `f` may take the value `∞`. -/
theorem ae_lintegral_prod_lt_top_iff_prod_self {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0) :
    (∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (ξ ω) < ∞ := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, f z ∂(ξ ω).prod (η ω)
  let Y : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, f z ∂(ξ ω).prod (ξ ω)
  have hX : AEMeasurable X P := aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hf
  have hY : AEMeasurable Y P := aemeasurable_lintegral_prod_of_isPoissonProcess hξ hξ hf
  have hlimX : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P) atTop (𝓝 (P {ω | X ω = ∞})) :=
    tendsto_lintegral_oneSubExpNeg_inv_mul hX
  have hlimY : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Y ω) ∂P) atTop (𝓝 (P {ω | Y ω = ∞})) :=
    tendsto_lintegral_oneSubExpNeg_inv_mul hY
  have hstep1 : ∀ n : ℕ, ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Y ω) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P := by
    intro n
    let c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    let fn : S × S → ℝ≥0∞ := fun z => c * f z
    have hfn : Measurable fn := measurable_const.mul hf
    have hdiagfn : ∀ x, fn (x, x) = 0 := by
      intro x
      simp [fn, hdiag x]
    have h := lintegral_oneSubExpNeg_prod_self_le hξ hη hind hfn hdiagfn
    have hYeq : ∀ ω, ∫⁻ z, fn z ∂(ξ ω).prod (ξ ω) = c * Y ω := fun ω =>
      lintegral_const_mul c hf
    have hXeq : ∀ ω, ∫⁻ z, fn z ∂(ξ ω).prod (η ω) = c * X ω := fun ω =>
      lintegral_const_mul c hf
    simp_rw [hYeq, hXeq] at h
    exact h
  have hstep2 : ∀ n : ℕ, ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Y ω) ∂P := by
    intro n
    let c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
    let fn : S × S → ℝ≥0∞ := fun z => c * f z
    have hfn : Measurable fn := measurable_const.mul hf
    have h := lintegral_oneSubExpNeg_prod_le hξ hη hind hfn
    have hYeq : ∀ ω, ∫⁻ z, fn z ∂(ξ ω).prod (ξ ω) = c * Y ω := fun ω =>
      lintegral_const_mul c hf
    have hXeq : ∀ ω, ∫⁻ z, fn z ∂(ξ ω).prod (η ω) = c * X ω := fun ω =>
      lintegral_const_mul c hf
    simp_rw [hYeq, hXeq] at h
    exact h
  have hleYX : P {ω | Y ω = ∞} ≤ 4 * P {ω | X ω = ∞} := by
    have hlim4 : Tendsto (fun n : ℕ => 4 * ∫⁻ ω, ENNReal.oneSubExpNeg
        (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * X ω) ∂P) atTop (𝓝 (4 * P {ω | X ω = ∞})) := by
      simpa only [Function.comp_def] using
        (ENNReal.continuous_const_mul (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).tendsto _ |>.comp hlimX
    exact le_of_tendsto_of_tendsto hlimY hlim4 (Filter.Eventually.of_forall hstep1)
  have hleXY : P {ω | X ω = ∞} ≤ 4 * P {ω | Y ω = ∞} := by
    have hlim4 : Tendsto (fun n : ℕ => 4 * ∫⁻ ω, ENNReal.oneSubExpNeg
        (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * Y ω) ∂P) atTop (𝓝 (4 * P {ω | Y ω = ∞})) := by
      simpa only [Function.comp_def] using
        (ENNReal.continuous_const_mul (by norm_num : (4 : ℝ≥0∞) ≠ ∞)).tendsto _ |>.comp hlimY
    exact le_of_tendsto_of_tendsto hlimX hlim4 (Filter.Eventually.of_forall hstep2)
  have hXae : (∀ᵐ ω ∂P, X ω < ∞) ↔ P {ω | X ω = ∞} = 0 := by
    have hset : {ω | ¬ X ω < ∞} = {ω | X ω = ∞} := by
      ext ω
      simp
    rw [ae_iff, hset]
  have hYae : (∀ᵐ ω ∂P, Y ω < ∞) ↔ P {ω | Y ω = ∞} = 0 := by
    have hset : {ω | ¬ Y ω < ∞} = {ω | Y ω = ∞} := by
      ext ω
      simp
    rw [ae_iff, hset]
  rw [hXae, hYae]
  constructor
  · intro h0
    exact le_antisymm (hleYX.trans (by rw [h0, mul_zero])) bot_le
  · intro h0
    exact le_antisymm (hleXY.trans (by rw [h0, mul_zero])) bot_le

end Kallenberg.Internal.PointProcesses
