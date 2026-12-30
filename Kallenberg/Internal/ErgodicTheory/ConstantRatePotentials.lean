/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: potentials with constant rate; the kernel of formula (15)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConservativeFeller`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

section PotentialMeasurability

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}
  {X : ℝ≥0 → Ω → S} {P : Kernel S Ω}

/-- For measurable `h`, the accumulated rate `(t, ω) ↦ ∫⁻ s ∈ [0, t], h (X_s ω)` is measurable on
`ℝ≥0 × Ω`. -/
theorem measurable_ratePotential_weight
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun p : ℝ≥0 × Ω ↦ ∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal := by
  let g : (ℝ≥0 × Ω) × ℝ≥0 → ℝ≥0∞ := fun q ↦ h (X q.2 q.1.2)
  have hm : Measurable fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦ (q.2, q.1.2) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hg : Measurable g := hh.comp (hX.comp hm)
  have hset : MeasurableSet {q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ≤ q.1.1} :=
    measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hfun : (fun p : ℝ≥0 × Ω ↦ ∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal) =
      fun p ↦ ∫⁻ s, ({q : (ℝ≥0 × Ω) × ℝ≥0 | q.2 ≤ q.1.1}).indicator g (p, s) ∂lebesgueNNReal := by
    funext p
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun s => ?_
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_ofPred_eq, g]
  rw [hfun]
  exact (hg.indicator hset).lintegral_prod_right'

/-- For measurable `h` and `f`, the integrand `(t, ω) ↦ exp (-A_t ω) f (X_t ω)` of the potential
`U_h f` is measurable. -/
theorem measurable_ratePotential_integrand
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h f : S → ℝ≥0∞} (hh : Measurable h) (hf : Measurable f) :
    Measurable fun p : ℝ≥0 × Ω ↦
      EReal.exp (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X p.1 p.2) := by
  have hA := measurable_ratePotential_weight hX hh
  have hExp : Measurable (EReal.exp : EReal → ℝ≥0∞) := by
    apply EReal.measurable_of_measurable_real
    have h : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp x) :=
      ENNReal.measurable_ofReal.comp Real.measurable_exp
    convert h using 1
    ext x
    exact EReal.exp_coe x
  have harg : Measurable fun p : ℝ≥0 × Ω ↦ -((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal) := by
    have hcoe : Measurable fun p : ℝ≥0 × Ω => ((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal) :=
      hA.coe_ereal_ennreal
    exact measurable_neg.comp hcoe
  have hfX : Measurable fun p : ℝ≥0 × Ω ↦ f (X p.1 p.2) := hf.comp hX
  exact (hExp.comp harg).mul hfX

/-- For measurable `h` and `f`, the potential `U_h f` is measurable in the starting state `x`. -/
theorem measurable_ratePotential
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h f : S → ℝ≥0∞} (hh : Measurable h) (hf : Measurable f) :
    Measurable fun x ↦ ratePotential X P h f x := by
  have hD := measurable_ratePotential_integrand hX hh hf
  have hI : Measurable fun ω : Ω =>
      ∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X t ω) ∂lebesgueNNReal := hD.lintegral_prod_left'
  simpa [ratePotential] using hI.lintegral_kernel (κ := P)

/-- The potential `U_h f` is monotone in `f`. -/
theorem ratePotential_mono {h f g : S → ℝ≥0∞} (hfg : ∀ y, f y ≤ g y) (x : S) :
    ratePotential X P h f x ≤ ratePotential X P h g x := by
  refine lintegral_mono fun ω ↦ lintegral_mono fun t ↦ ?_
  exact mul_le_mul_right (hfg (X t ω)) _

/-- The potential `U_h f` is additive in `f`. -/
theorem ratePotential_add
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    {f g : S → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (x : S) :
    ratePotential X P h (f + g) x = ratePotential X P h f x + ratePotential X P h g x := by
  simp only [ratePotential]
  have hDf := measurable_ratePotential_integrand hX hh hf
  have hDg := measurable_ratePotential_integrand hX hh hg
  have hDf_sec (ω : Ω) : Measurable fun t : ℝ≥0 =>
      EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) :=
    hDf.comp (measurable_id.prodMk measurable_const)
  have hInner_f : Measurable fun ω : Ω =>
      ∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X t ω) ∂lebesgueNNReal := hDf.lintegral_prod_left'
  have hInner : ∀ ω : Ω,
      (∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          (f + g) (X t ω) ∂lebesgueNNReal) =
        (∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          f (X t ω) ∂lebesgueNNReal) +
        (∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          g (X t ω) ∂lebesgueNNReal) := by
    intro ω
    have hpt : (fun t : ℝ≥0 =>
        EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          (f + g) (X t ω)) =
        fun t : ℝ≥0 =>
          (EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)) +
          (EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * g (X t ω)) := by
      funext t
      rw [Pi.add_apply, mul_add]
    rw [hpt]
    exact lintegral_add_left (hDf_sec ω) _
  simp_rw [hInner]
  rw [lintegral_add_left hInner_f]

/-- The potential `U_h f` commutes with increasing suprema in `f`. -/
theorem ratePotential_iSup
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    {f : ℕ → S → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) (x : S) :
    ratePotential X P h (fun y ↦ ⨆ n, f n y) x = ⨆ n, ratePotential X P h (f n) x := by
  simp only [ratePotential]
  have hDn : ∀ n, Measurable fun p : ℝ≥0 × Ω ↦
      EReal.exp (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f n (X p.1 p.2) := fun n ↦ measurable_ratePotential_integrand hX hh (hf n)
  have hInner (ω : Ω) : (∫⁻ t : ℝ≥0, EReal.exp
        (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y ↦ ⨆ n, f n y) (X t ω) ∂lebesgueNNReal) =
      ⨆ n, ∫⁻ t : ℝ≥0, EReal.exp
        (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f n (X t ω) ∂lebesgueNNReal := by
    have hpt : (fun t : ℝ≥0 => EReal.exp
        (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y ↦ ⨆ n, f n y) (X t ω)) =
        fun t : ℝ≥0 => ⨆ n, EReal.exp
          (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f n (X t ω) := by
      funext t
      exact ENNReal.mul_iSup _ _
    rw [hpt]
    refine lintegral_iSup (fun n ↦ ?_) (fun m n hmn t ↦ ?_)
    · exact (hDn n).comp (measurable_id.prodMk measurable_const)
    · exact mul_le_mul_right (hmono hmn (X t ω)) _
  simp_rw [hInner]
  rw [lintegral_iSup (fun n => (hDn n).lintegral_prod_left')
    (fun m n hmn ω => lintegral_mono fun t => mul_le_mul_right (hmono hmn (X t ω)) _)]

/-- The potential `U_h f` commutes with multiplication of `f` by a constant. -/
theorem ratePotential_const_mul
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    (c : ℝ≥0∞) {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    ratePotential X P h (fun y ↦ c * f y) x = c * ratePotential X P h f x := by
  simp only [ratePotential]
  have hD := measurable_ratePotential_integrand hX hh hf
  have hD_sec (ω : Ω) : Measurable fun t : ℝ≥0 =>
      EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) :=
    hD.comp (measurable_id.prodMk measurable_const)
  have hInner (ω : Ω) :
      (∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y ↦ c * f y) (X t ω) ∂lebesgueNNReal) =
      c * ∫⁻ t : ℝ≥0, EReal.exp (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X t ω) ∂lebesgueNNReal := by
    have hpt : (fun t : ℝ≥0 => EReal.exp
          (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y ↦ c * f y) (X t ω)) =
        fun t : ℝ≥0 => c * (EReal.exp
          (-((∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)) := by
      funext t
      rw [mul_left_comm]
    rw [hpt]
    exact lintegral_const_mul c (hD_sec ω)
  simp_rw [hInner]
  rw [lintegral_const_mul c hD.lintegral_prod_left']

/-- [kallenberg2021], before Lemma 26.13: for a constant `a ≥ 0`, the potential `U_a` is the
resolvent of the semigroup of the transition kernels `P_x(X_t ∈ ·)`. -/
theorem ratePotential_const [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (a : ℝ≥0) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ratePotential X P (fun _ ↦ a) f = semigroupResolvent (fun t ↦ P.map (X t)) a f := by
  have hXt (t : ℝ≥0) : Measurable (X t) := by
    have hpair : Measurable fun ω : Ω ↦ (t, ω) := measurable_const.prodMk measurable_id
    exact hX.comp hpair
  funext x
  have hInner (ω : Ω) (t : ℝ≥0) :
      (∫⁻ s in Set.Iic t, (fun _ : S ↦ a) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) =
        ((a * t : ℝ≥0) : ℝ≥0∞) := by
    rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ← ENNReal.coe_mul]
  have hexp (t : ℝ≥0) :
      EReal.exp (-((((a * t : ℝ≥0) : ℝ≥0∞) : EReal))) =
        ENNReal.ofReal (Real.exp (-(a * t))) := by
    have h1 : (((a * t : ℝ≥0) : ℝ≥0∞) : EReal) = (((a * t : ℝ≥0) : ℝ) : EReal) := by
      push_cast
      rfl
    rw [h1, ← EReal.coe_neg, EReal.exp_coe]
    norm_num [NNReal.coe_mul]
  have hLHS : ratePotential X P (fun _ ↦ a) f x =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t))) * f (X t ω) ∂lebesgueNNReal ∂P x := by
    rw [ratePotential]
    refine lintegral_congr fun ω ↦ ?_
    refine lintegral_congr fun t ↦ ?_
    rw [hInner ω t, hexp t]
  have hRHS : semigroupResolvent (fun t ↦ P.map (X t)) a f x =
      ∫⁻ t : ℝ≥0, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(a * t))) * f (X t ω) ∂P x ∂lebesgueNNReal := by
    rw [semigroupResolvent]
    refine lintegral_congr fun t ↦ ?_
    rw [ProbabilityTheory.Kernel.transitionOpENNReal,
      ProbabilityTheory.Kernel.map_apply P (hXt t) x,
      lintegral_map hf (hXt t)]
    rw [← lintegral_const_mul (μ := P x) (r := ENNReal.ofReal (Real.exp (-(a * t))))
      (f := fun ω => f (X t ω)) (hf.comp (hXt t))]
  rw [hLHS, hRHS]
  have hG : Measurable fun p : Ω × ℝ≥0 =>
      ENNReal.ofReal (Real.exp (-(a * p.2))) * f (X p.2 p.1) := by
    have h1 : Measurable fun p : Ω × ℝ≥0 => ENNReal.ofReal (Real.exp (-(a * p.2))) := by
      fun_prop
    have h2 : Measurable fun p : Ω × ℝ≥0 => f (X p.2 p.1) := by
      have hm : Measurable fun p : Ω × ℝ≥0 => (p.2, p.1) := measurable_swap
      exact hf.comp (hX.comp hm)
    exact h1.mul h2
  exact lintegral_lintegral_swap (μ := P x) (ν := lebesgueNNReal)
    (f := fun ω t ↦ ENNReal.ofReal (Real.exp (-(a * t))) * f (X t ω)) hG.aemeasurable

/-- The potential `U_0 f` with rate `0` is the expectation of the integral of `f` along the path. -/
theorem ratePotential_zero (f : S → ℝ≥0∞) (x : S) :
    ratePotential X P (fun _ ↦ (0 : ℝ≥0∞)) f x = ∫⁻ ω, ∫⁻ t, f (X t ω) ∂lebesgueNNReal ∂P x := by
  simp [ratePotential]

/-- The density `(t, ω) ↦ exp (-A_t ω) h (X_t ω)` of the occupation kernel of [kallenberg2021],
formula (15) of Chapter 26. -/
private noncomputable def ratePotentialDensity (X : ℝ≥0 → Ω → S) (h : S → ℝ≥0∞)
    (p : ℝ≥0 × Ω) : ℝ≥0∞ :=
  EReal.exp (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * h (X p.1 p.2)

/-- The construction in this project of the measure `Q_x` of [kallenberg2021], formula (15) of
Chapter 26, as the image of the weighted occupation measure on `ℝ≥0 × Ω`. -/
private noncomputable def ratePotentialMeasure (X : ℝ≥0 → Ω → S) (P : Kernel S Ω) (h : S → ℝ≥0∞)
    (x : S) : Measure S :=
  ((lebesgueNNReal.prod (P x)).withDensity (ratePotentialDensity X h)).map
    (fun p : ℝ≥0 × Ω ↦ X p.1 p.2)

/-- The integral of a measurable function `f` against `ratePotentialMeasure X P h x` is
`U_h (h f) (x)`. -/
private theorem lintegral_ratePotentialMeasure [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    ∫⁻ y, f y ∂ratePotentialMeasure X P h x =
      ratePotential X P h (fun y ↦ h y * f y) x := by
  have hD : Measurable (ratePotentialDensity X h) := measurable_ratePotential_integrand hX hh hh
  have hfX : Measurable fun p : ℝ≥0 × Ω ↦ f (X p.1 p.2) := hf.comp hX
  have hEq : ∫⁻ y, f y ∂ratePotentialMeasure X P h x =
      ∫⁻ p : ℝ≥0 × Ω, (ratePotentialDensity X h * fun p : ℝ≥0 × Ω ↦ f (X p.1 p.2)) p
        ∂lebesgueNNReal.prod (P x) := by
    unfold ratePotentialMeasure
    rw [lintegral_map hf hX]
    rw [lintegral_withDensity_eq_lintegral_mul (μ := lebesgueNNReal.prod (P x)) hD hfX]
  have hprod : (fun p : ℝ≥0 × Ω =>
        (ratePotentialDensity X h * fun p : ℝ≥0 × Ω ↦ f (X p.1 p.2)) p) =
      fun p : ℝ≥0 × Ω =>
        EReal.exp (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          (fun y : S ↦ h y * f y) (X p.1 p.2) := by
    funext p
    simp only [Pi.mul_apply, ratePotentialDensity]
    rw [mul_assoc]
  have hHmeas : Measurable fun p : ℝ≥0 × Ω =>
      EReal.exp (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y : S ↦ h y * f y) (X p.1 p.2) :=
    measurable_ratePotential_integrand hX hh (hh.mul hf)
  rw [hEq, hprod]
  rw [lintegral_prod_symm' (μ := lebesgueNNReal) (ν := P x)
    (fun p : ℝ≥0 × Ω => EReal.exp
      (-((∫⁻ s in Set.Iic p.1, h (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        (fun y : S ↦ h y * f y) (X p.1 p.2)) hHmeas]
  rfl

/-- The measure `ratePotentialMeasure X P h x` gives the mass `U_h (B.indicator h) (x)` to a
measurable set `B`, as in [kallenberg2021], formula (15) of Chapter 26. -/
private theorem ratePotentialMeasure_apply [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    (x : S) {B : Set S} (hB : MeasurableSet B) :
    ratePotentialMeasure X P h x B = ratePotential X P h (B.indicator h) x := by
  rw [← lintegral_indicator_one hB]
  change (∫⁻ y : S, (B.indicator (fun _ : S ↦ (1 : ℝ≥0∞))) y
    ∂ratePotentialMeasure X P h x) = _
  rw [lintegral_ratePotentialMeasure (P := P) hX hh
    ((measurable_const : Measurable fun _ : S ↦ (1 : ℝ≥0∞)).indicator hB) x]
  have hfun : (fun y : S ↦ h y * B.indicator (fun _ => (1 : ℝ≥0∞)) y) = B.indicator h := by
    funext y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hy]
  rw [hfun]

/-- The kernel `Q` of [kallenberg2021], formula (15) of Chapter 26,
`Q_x B = U_h (B.indicator h) (x)`. -/
private noncomputable def ratePotentialKernel [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h) : Kernel S S :=
  ⟨ratePotentialMeasure X P h, by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hEq : (fun x : S ↦ ratePotentialMeasure X P h x B) =
        fun x : S ↦ ratePotential X P h (B.indicator h) x := by
      funext x
      exact ratePotentialMeasure_apply (P := P) hX hh x hB
    rw [hEq]
    exact measurable_ratePotential (P := P) hX hh (hh.indicator hB)⟩

/-- The kernel `ratePotentialKernel` satisfies the defining property of [kallenberg2021], formula
(15) of Chapter 26. -/
private theorem isRatePotentialKernel_ratePotentialKernel [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h) :
    IsRatePotentialKernel X P h (ratePotentialKernel (X := X) (P := P) hX hh) := by
  intro x B hB
  exact ratePotentialMeasure_apply (P := P) hX hh x hB

/-- Any kernel satisfying the defining property of [kallenberg2021], formula (15) of Chapter 26 is
`ratePotentialKernel`. -/
private theorem eq_ratePotentialKernel [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    {Q : Kernel S S} (hQ : IsRatePotentialKernel X P h Q) :
    Q = ratePotentialKernel (X := X) (P := P) hX hh := by
  refine ProbabilityTheory.Kernel.ext fun x => Measure.ext fun B hB => ?_
  rw [hQ x (B := B) hB]
  change ratePotential X P h (B.indicator h) x = ratePotentialMeasure X P h x B
  rw [ratePotentialMeasure_apply (P := P) hX hh x hB]

/-- For any kernel `Q` satisfying the defining property of [kallenberg2021], formula (15) of Chapter
26, `Q f = U_h (h f)`. -/
private theorem transitionOpENNReal_eq_ratePotential [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h)
    {Q : Kernel S S} (hQ : IsRatePotentialKernel X P h Q)
    {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    Q.transitionOpENNReal f x = ratePotential X P h (fun y ↦ h y * f y) x := by
  rw [eq_ratePotentialKernel (P := P) hX hh hQ, ProbabilityTheory.Kernel.transitionOpENNReal]
  exact lintegral_ratePotentialMeasure (P := P) hX hh hf x

/-- [kallenberg2021], formula (15) of Chapter 26: the kernel `Q_x B = U_h (h 1_B)(x)` exists and is
unique, and `Q f = U_h (h f)` for all measurable `f ≥ 0`. -/
theorem existsUnique_isRatePotentialKernel [IsMarkovKernel P]
    (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞} (hh : Measurable h) :
    (∃! Q : Kernel S S, IsRatePotentialKernel X P h Q) ∧
      ∀ Q : Kernel S S, IsRatePotentialKernel X P h Q → ∀ f : S → ℝ≥0∞, Measurable f → ∀ x,
        Q.transitionOpENNReal f x = ratePotential X P h (fun y ↦ h y * f y) x := by
  refine ⟨⟨ratePotentialKernel (X := X) (P := P) hX hh, isRatePotentialKernel_ratePotentialKernel (P := P) hX hh, ?_⟩, ?_⟩
  · intro Q hQ
    exact eq_ratePotentialKernel (P := P) hX hh hQ
  · intro Q hQ f hf x
    exact transitionOpENNReal_eq_ratePotential (P := P) hX hh hQ hf x

end PotentialMeasurability

end Kallenberg.Internal.ErgodicTheory
