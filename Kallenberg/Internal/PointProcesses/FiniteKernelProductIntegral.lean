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
public import Kallenberg.Internal.PointProcesses.PoissonReductionMarginal

/-! A finite kernel on the space of measures and product-integral identities for independent Poisson
processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Kernels on the space of measures and product integrals -/

/-- The measurable set of measures finite on a fixed sequence of measurable sets. -/
def finiteOnSets {S : Type*} [MeasurableSpace S] (s : ℕ → Set S) : Set (Measure S) :=
  {x | ∀ n, x (s n) < ∞}

/-- The set of measures finite on a sequence of measurable sets is measurable. -/
private lemma measurableSet_finiteOnSets {S : Type*} [MeasurableSpace S] (s : ℕ → Set S)
    (hs : ∀ n, MeasurableSet (s n)) : MeasurableSet (finiteOnSets s) := by
  simp only [finiteOnSets, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n =>
    measurableSet_lt (Measure.measurable_coe (hs n)) measurable_const

/-- A kernel from the space of measures to the underlying space, equal to the measure itself on
measures finite on a fixed exhaustion and zero elsewhere. -/
noncomputable def finiteKernelOnMeasure {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] : Kernel (Measure S) S := by
  classical
  exact Kernel.piecewise
    (show MeasurableSet (finiteOnSets (spanningSets μ)) from by
      simp only [finiteOnSets, Set.ofPred_forall]
      exact MeasurableSet.iInter fun n =>
        measurableSet_lt (Measure.measurable_coe (measurableSet_spanningSets μ n)) measurable_const)
    ⟨id, measurable_id⟩ 0

/-- On the good measure set, `finiteKernelOnMeasure μ` is the identity. -/
lemma finiteKernelOnMeasure_apply {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] {x : Measure S}
    (hx : x ∈ finiteOnSets (spanningSets μ)) :
    finiteKernelOnMeasure μ x = x := by
  simp [finiteKernelOnMeasure, Kernel.piecewise_apply, hx]

private lemma finiteKernelOnMeasure_apply_of_notMem {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] {x : Measure S}
    (hx : x ∉ finiteOnSets (spanningSets μ)) :
    finiteKernelOnMeasure μ x = 0 := by
  simp [finiteKernelOnMeasure, Kernel.piecewise_apply, hx]

private lemma isSFiniteKernel_finiteKernelOnMeasure {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] :
    ProbabilityTheory.IsSFiniteKernel (finiteKernelOnMeasure μ) := by
  refine ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover
    (finiteKernelOnMeasure μ) (disjointed (spanningSets μ))
    (MeasurableSet.disjointed (measurableSet_spanningSets μ)) (disjoint_disjointed _) ?_ ?_
  · rw [iUnion_disjointed, iUnion_spanningSets]
  · intro n x
    by_cases hx : x ∈ finiteOnSets (spanningSets μ)
    · rw [finiteKernelOnMeasure_apply μ hx]
      exact (measure_mono (disjointed_subset _ _)).trans_lt (hx n)
    · rw [finiteKernelOnMeasure_apply_of_notMem μ hx]
      simp

/-- Measures almost surely finite on the fixed spanning exhaustion. -/
lemma ae_mem_finiteOnSets_of_isPoissonProcess {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {η : Ω → Measure S} {ν : Measure S}
    (hν : SigmaFinite ν) (hη : IsPoissonProcess η ν P) :
    ∀ᵐ x ∂(P.map η), x ∈ finiteOnSets (spanningSets ν) := by
  have hgoodP : ∀ᵐ ω ∂P, ∀ n, η ω (spanningSets ν n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact ae_apply_lt_top_of_isPoissonProcess hη (measurableSet_spanningSets ν n)
      (measure_spanningSets_lt_top ν n).ne
  have hmeas : MeasurableSet (finiteOnSets (spanningSets ν)) :=
    measurableSet_finiteOnSets _ (measurableSet_spanningSets ν)
  change ∀ᵐ x ∂(P.map η), ∀ n, x (spanningSets ν n) < ∞
  rw [ae_map_iff hη.measurable.aemeasurable hmeas]
  exact hgoodP

/-- The product integral against the truncated measure-evaluation kernels is measurable. -/
private lemma measurable_lintegral_prod_finiteKernel {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (μ : Measure S) [SigmaFinite μ] (ν : Measure T) [SigmaFinite ν]
    {g : S × T → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : Measure S × Measure T =>
      ∫⁻ z, g z ∂((finiteKernelOnMeasure μ p.1).prod (finiteKernelOnMeasure ν p.2))) := by
  let Kμ := finiteKernelOnMeasure μ
  let Kν := finiteKernelOnMeasure ν
  have hKμ : ProbabilityTheory.IsSFiniteKernel Kμ := isSFiniteKernel_finiteKernelOnMeasure μ
  have hKν : ProbabilityTheory.IsSFiniteKernel Kν := isSFiniteKernel_finiteKernelOnMeasure ν
  let κ1 : Kernel (Measure S × Measure T) S := Kμ.comap Prod.fst measurable_fst
  let κ2 : Kernel (Measure S × Measure T) T := Kν.comap Prod.snd measurable_snd
  have hκ1 : ProbabilityTheory.IsSFiniteKernel κ1 := inferInstance
  have hκ2 : ProbabilityTheory.IsSFiniteKernel κ2 := inferInstance
  have hκ : ProbabilityTheory.IsSFiniteKernel (κ1 ×ₖ κ2) := inferInstance
  have hmeas : Measurable (fun p : Measure S × Measure T =>
      ∫⁻ z, g z ∂(κ1 ×ₖ κ2) p) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ1 ×ₖ κ2) (hg.comp measurable_snd)
  simpa only [Kernel.prod_apply, Kernel.comap_apply, κ1, κ2, Kμ, Kν] using hmeas

/-- For fixed first coordinate, the integral against the truncated measure-evaluation kernel in the
second coordinate is measurable. -/
private lemma measurable_lintegral_snd_finiteKernel {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (ν : Measure T) [SigmaFinite ν]
    {g : S × T → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : S × Measure T =>
      ∫⁻ t, g (p.1, t) ∂finiteKernelOnMeasure ν p.2) := by
  let Kν := finiteKernelOnMeasure ν
  have hKν : ProbabilityTheory.IsSFiniteKernel Kν := isSFiniteKernel_finiteKernelOnMeasure ν
  let κ : Kernel (S × Measure T) T := Kν.comap Prod.snd measurable_snd
  have hκ : ProbabilityTheory.IsSFiniteKernel κ := inferInstance
  have hf : Measurable (fun q : (S × Measure T) × T => g (q.1.1, q.2)) := by
    exact hg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hmeas : Measurable (fun p : S × Measure T => ∫⁻ t, g (p.1, t) ∂κ p) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) hf
  simpa only [κ, Kernel.comap_apply, Kν] using hmeas

/-- Conditional Poisson formula for the product of two independent Poisson processes: the
`1 - exp (-·)` expectation of the product integral equals the expectation over the second process
of `1 - exp (-·)` of the `μ`-integral of `1 - exp (-·)` of the row integrals. -/
lemma lintegral_oneSubExpNeg_prod_poisson
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {g : S × T → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, g z ∂(ξ ω).prod (η ω)) ∂P
      = ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂η ω) ∂μ) ∂P := by
  classical
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let _ : SigmaFinite ν := hη.sigmaFinite
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let Aξ : Measure (Measure S) := P.map ξ
  let Aη : Measure (Measure T) := P.map η
  let Gμ : Set (Measure S) := finiteOnSets (spanningSets μ)
  let Gν : Set (Measure T) := finiteOnSets (spanningSets ν)
  have hGμ : MeasurableSet Gμ := measurableSet_finiteOnSets _ (measurableSet_spanningSets μ)
  have hGν : MeasurableSet Gν := measurableSet_finiteOnSets _ (measurableSet_spanningSets ν)
  have hξ_good : ∀ᵐ x ∂Aξ, x ∈ Gμ :=
    ae_mem_finiteOnSets_of_isPoissonProcess (ν := μ) hξ.sigmaFinite hξ
  have hη_good : ∀ᵐ y ∂Aη, y ∈ Gν :=
    ae_mem_finiteOnSets_of_isPoissonProcess (ν := ν) hη.sigmaFinite hη
  let F : Measure S × Measure T → ℝ≥0∞ := fun p =>
    ENNReal.oneSubExpNeg (∫⁻ z, g z ∂(p.1.prod p.2))
  have hGprod : ∀ᵐ p ∂(Aξ.prod Aη), p ∈ Gμ ×ˢ Gν := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (hGμ.prod hGν)]
    filter_upwards [hξ_good] with x hx
    filter_upwards [hη_good] with y hy
    exact ⟨hx, hy⟩
  have hF_ae : AEMeasurable F (Aξ.prod Aη) := by
    let Kμ := finiteKernelOnMeasure μ
    let Kν := finiteKernelOnMeasure ν
    have hproxy_meas : Measurable (fun p : Measure S × Measure T =>
        ENNReal.oneSubExpNeg
          (∫⁻ z, g z ∂((finiteKernelOnMeasure μ p.1).prod (finiteKernelOnMeasure ν p.2)))) :=
      measurable_oneSubExpNeg.comp (measurable_lintegral_prod_finiteKernel μ ν hg)
    refine hproxy_meas.aemeasurable.congr ?_
    filter_upwards [hGprod] with p hp
    have h1 : Kμ p.1 = p.1 := finiteKernelOnMeasure_apply μ hp.1
    have h2 : Kν p.2 = p.2 := finiteKernelOnMeasure_apply ν hp.2
    simp only [F, Kμ, Kν, h1, h2]
  have hpair : Measurable (fun ω : Ω => (ξ ω, η ω)) :=
    hξ.measurable.prodMk hη.measurable
  have hjoint : P.map (fun ω : Ω => (ξ ω, η ω)) = Aξ.prod Aη :=
    hind.map_prod_eq_prod_map_map hξ.measurable.aemeasurable hη.measurable.aemeasurable
  have hF_ae_map : AEMeasurable F (Measure.map (fun ω : Ω => (ξ ω, η ω)) P) := by
    rw [hjoint]
    exact hF_ae
  have hLHS : ∫⁻ ω, F (ξ ω, η ω) ∂P = ∫⁻ p, F p ∂(Aξ.prod Aη) := by
    calc
      ∫⁻ ω, F (ξ ω, η ω) ∂P
        = ∫⁻ p, F p ∂(P.map (fun ω => (ξ ω, η ω))) :=
          (lintegral_map' hF_ae_map hpair.aemeasurable).symm
      _ = ∫⁻ p, F p ∂(Aξ.prod Aη) := by rw [hjoint]
  have hinner : ∀ y ∈ Gν, ∫⁻ x, F (x, y) ∂Aξ =
      ENNReal.oneSubExpNeg
        (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂y) ∂μ) := by
    intro y hy
    have hy_sf : SigmaFinite y :=
      ⟨⟨⟨spanningSets ν, fun _ => Set.mem_univ _, hy, iUnion_spanningSets ν⟩⟩⟩
    have hHmeas : Measurable (fun s : S => ∫⁻ t, g (s, t) ∂y) :=
      Measurable.lintegral_prod_right' (ν := y) (f := g) hg
    have hFxy : ∀ x : Measure S, F (x, y) =
        ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂x) := by
      intro x
      simp only [F]
      rw [lintegral_prod g hg.aemeasurable]
    have h1 : ∫⁻ x, F (x, y) ∂Aξ =
        ∫⁻ x, ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂x) ∂Aξ :=
      lintegral_congr_ae (Filter.Eventually.of_forall fun x => hFxy x)
    have hfunmeas : Measurable (fun x : Measure S =>
        ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂x)) :=
      measurable_oneSubExpNeg.comp (Measure.measurable_lintegral hHmeas)
    have h2 : ∫⁻ x, ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂x) ∂Aξ =
        ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂ξ ω) ∂P := by
      have hmap := lintegral_map' (μ := P) (f := fun x : Measure S =>
        ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂x))
        (g := ξ) hfunmeas.aemeasurable hξ.measurable.aemeasurable
      simpa only [Aξ] using hmap
    have h3 : ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, (∫⁻ t, g (s, t) ∂y) ∂ξ ω) ∂P =
        ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂y) ∂μ) :=
      lintegral_oneSubExpNeg_poisson hξ hHmeas
    exact h1.trans (h2.trans h3)
  have hJmeas : AEMeasurable (fun y : Measure T =>
      ENNReal.oneSubExpNeg
        (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂y) ∂μ)) Aη := by
    let Kν := finiteKernelOnMeasure ν
    have hHproxy : Measurable (fun p : S × Measure T =>
        ENNReal.oneSubExpNeg (∫⁻ t, g (p.1, t) ∂Kν p.2)) :=
      measurable_oneSubExpNeg.comp (measurable_lintegral_snd_finiteKernel ν hg)
    have hJproxy_meas : Measurable (fun y : Measure T =>
        ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂Kν y) ∂μ)) := by
      have hIntMeas : Measurable (fun y : Measure T =>
          ∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂Kν y) ∂μ) :=
        Measurable.lintegral_prod_left' (μ := μ) hHproxy
      exact measurable_oneSubExpNeg.comp hIntMeas
    refine hJproxy_meas.aemeasurable.congr ?_
    filter_upwards [hη_good] with y hy
    have hy_eq : Kν y = y := finiteKernelOnMeasure_apply ν hy
    simp only [Kν, hy_eq]
  calc
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, g z ∂(ξ ω).prod (η ω)) ∂P
      = ∫⁻ p, F p ∂(Aξ.prod Aη) := hLHS
    _ = ∫⁻ y, ∫⁻ x, F (x, y) ∂Aξ ∂Aη :=
        lintegral_prod_symm F hF_ae
    _ = ∫⁻ y, ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂y) ∂μ) ∂Aη := by
        refine lintegral_congr_ae ?_
        filter_upwards [hη_good] with y hy
        exact hinner y hy
    _ = ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂η ω) ∂μ) ∂P := by
        have hmap := lintegral_map' (μ := P) (f := fun y : Measure T =>
          ENNReal.oneSubExpNeg
            (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g (s, t) ∂y) ∂μ))
          (g := η) hJmeas hη.measurable.aemeasurable
        simpa only [Aη] using hmap

/-- Subadditivity of `ψ x = 1 - exp (-x)`. -/
lemma oneSubExpNeg_add_le (a b : ℝ≥0∞) :
    ENNReal.oneSubExpNeg (a + b) ≤ ENNReal.oneSubExpNeg a + ENNReal.oneSubExpNeg b := by
  by_cases ha : a = ∞
  · simp [ha, ENNReal.oneSubExpNeg]
  by_cases hb : b = ∞
  · simp [hb, ENNReal.oneSubExpNeg]
  have hab : a + b ≠ ∞ := ENNReal.add_ne_top.2 ⟨ha, hb⟩
  have ha_sub : 0 ≤ 1 - Real.exp (-a.toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ENNReal.toReal_nonneg (a := a))))
  have hb_sub : 0 ≤ 1 - Real.exp (-b.toReal) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ENNReal.toReal_nonneg (a := b))))
  rw [oneSubExpNeg_eq_ofReal_toReal hab, oneSubExpNeg_eq_ofReal_toReal ha,
    oneSubExpNeg_eq_ofReal_toReal hb]
  rw [← ENNReal.ofReal_add ha_sub hb_sub]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_add ha hb, neg_add, Real.exp_add]
  set x := Real.exp (-a.toReal)
  set y := Real.exp (-b.toReal)
  have hxpos : 0 < x := Real.exp_pos _
  have hypos : 0 < y := Real.exp_pos _
  have hxle : x ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [ENNReal.toReal_nonneg (a := a)]
  have hyle : y ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [ENNReal.toReal_nonneg (a := b)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxle) (sub_nonneg.mpr hyle)]

/-- For a natural multiple, `ψ (n x) ≤ n ψ x`. -/
lemma oneSubExpNeg_nsmul_le (n : ℕ) (x : ℝ≥0∞) :
    ENNReal.oneSubExpNeg ((n : ℝ≥0∞) * x) ≤ (n : ℝ≥0∞) * ENNReal.oneSubExpNeg x := by
  induction n with
  | zero => simp [oneSubExpNeg_zero]
  | succ n ih =>
    have hsplit : ((n + 1 : ℕ) : ℝ≥0∞) * x = (n : ℝ≥0∞) * x + x := by
      push_cast; rw [add_mul, one_mul]
    rw [hsplit]
    calc
      ENNReal.oneSubExpNeg ((n : ℝ≥0∞) * x + x)
        ≤ ENNReal.oneSubExpNeg ((n : ℝ≥0∞) * x) + ENNReal.oneSubExpNeg x :=
          oneSubExpNeg_add_le _ _
      _ ≤ (n : ℝ≥0∞) * ENNReal.oneSubExpNeg x + ENNReal.oneSubExpNeg x :=
          add_le_add ih le_rfl
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.oneSubExpNeg x := by
          push_cast; rw [add_mul, one_mul]

/-- If a nonnegative measurable function has finite intensity integral, then its integral against
the Poisson process is almost surely finite. -/
lemma ae_lintegral_poisson_lt_top {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {η : Ω → Measure S} {ν : Measure S} (hη : IsPoissonProcess η ν P)
    {h : S → ℝ≥0∞} (hh : Measurable h) (hfin : ∫⁻ s, h s ∂ν < ∞) :
    ∀ᵐ ω ∂P, ∫⁻ s, h s ∂η ω < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hη
  have hE := lintegral_lintegral_of_isPoissonProcess hη hh
  have hmeas : AEMeasurable (fun ω => ∫⁻ s, h s ∂η ω) P :=
    (Measure.measurable_lintegral hh).comp hη.measurable |>.aemeasurable
  exact ae_lt_top' hmeas (by rw [hE]; exact hfin.ne)

/-- Joint measurability of row integrals against `η`, modulo the null set where `η` is not finite
on the chosen exhaustion. -/
lemma measurable_joint_row_finiteKernel {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {ν : Measure T} [SigmaFinite ν]
    {η : Ω → Measure T} (hηm : Measurable η) {g : S × T → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun p : Ω × S =>
      ∫⁻ t, g (p.2, t) ∂finiteKernelOnMeasure ν (η p.1)) := by
  let Kν := finiteKernelOnMeasure ν
  have hKν : ProbabilityTheory.IsSFiniteKernel Kν := isSFiniteKernel_finiteKernelOnMeasure ν
  let κ : Kernel (Ω × S) T := Kν.comap (fun p : Ω × S => η p.1) (hηm.comp measurable_fst)
  have hκ : ProbabilityTheory.IsSFiniteKernel κ := inferInstance
  have hf : Measurable (fun q : (Ω × S) × T => g (q.1.2, q.2)) := by
    exact hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  simpa only [κ, Kernel.comap_apply, Kν] using
    (Measurable.lintegral_kernel_prod_right' (κ := κ) hf)

/-- Fubini for finiteness: if a jointly measurable nonnegative function is finite almost
everywhere in the second variable for almost every first variable, then for almost every row the
set of points where it is infinite has measure zero. -/
private lemma ae_measure_eq_zero_of_ae_ae_lt_top {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {μ : Measure S} [SigmaFinite μ] [IsProbabilityMeasure P]
    {H : Ω × S → ℝ≥0∞} (hH : Measurable H)
    (hfin : ∀ᵐ s ∂μ, ∀ᵐ ω ∂P, H (ω, s) < ∞) :
    ∀ᵐ ω ∂P, μ {s | H (ω, s) = ∞} = 0 := by
  let E : Set (Ω × S) := {p | H p = ∞}
  let E' : Set (S × Ω) := {p | H (p.2, p.1) = ∞}
  have hE' : MeasurableSet E' :=
    (hH.comp measurable_swap) (measurableSet_singleton ∞)
  have hE : MeasurableSet E := hH (measurableSet_singleton ∞)
  have hE'_zero : (μ.prod P) E' = 0 := by
    rw [Measure.prod_apply hE']
    have hzero : (fun s => P {ω | H (ω, s) = ∞}) =ᵐ[μ] 0 := by
      filter_upwards [hfin] with s hs
      rw [ae_iff] at hs
      simpa [E'] using hs
    calc
      ∫⁻ s, P (Prod.mk s ⁻¹' E') ∂μ = ∫⁻ _ : S, (0 : ℝ≥0∞) ∂μ :=
        lintegral_congr_ae hzero
      _ = 0 := by simp
  have hE_zero : (P.prod μ) E = 0 := by
    have hE_eq : E = Prod.swap ⁻¹' E' := by
      ext p
      simp [E, E']
    rw [hE_eq, ← Measure.map_apply measurable_swap hE']
    have hmap : Measure.map Prod.swap (P.prod μ) = μ.prod P := Measure.prod_swap
    rw [hmap]
    exact hE'_zero
  have hrow := (Measure.measure_prod_null (μ := P) (ν := μ) hE).1 hE_zero
  filter_upwards [hrow] with ω hω
  simpa [E] using hω

/-- If a set `A` has finite intensity and the row integrals of `g` are almost surely finite on `A`,
then the `ψ` expectation of the contribution of the rows in `A` tends to zero. -/
lemma tendsto_lintegral_oneSubExpNeg_rows
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → Measure T}
    {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {g : S × T → ℝ≥0∞} (hg : Measurable g) {A : Set S} (hA : MeasurableSet A) (hAfin : μ A < ∞)
    (hHfin : ∀ᵐ s ∂μ, s ∈ A → ∀ᵐ ω ∂P, ∫⁻ t, g (s, t) ∂η ω < ∞) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∫⁻ z, (A ×ˢ Set.univ).indicator g z ∂(ξ ω).prod (η ω)) ∂P)
      atTop (𝓝 0) := by
  classical
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let _ : SigmaFinite ν := hη.sigmaFinite
  let tfun : ℕ → ℝ≥0∞ := fun n => (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
  let Hfun : Ω → S → ℝ≥0∞ := fun ω s => ∫⁻ t, g (s, t) ∂η ω
  let Kν := finiteKernelOnMeasure ν
  let H' : Ω × S → ℝ≥0∞ := fun p => ∫⁻ t, g (p.2, t) ∂Kν (η p.1)
  have hH'meas : Measurable H' := measurable_joint_row_finiteKernel hη.measurable hg
  have hη_goodP : ∀ᵐ ω ∂P, η ω ∈ finiteOnSets (spanningSets ν) := by
    change ∀ᵐ ω ∂P, ∀ n, η ω (spanningSets ν n) < ∞
    rw [ae_all_iff]
    intro n
    exact ae_apply_lt_top_of_isPoissonProcess hη (measurableSet_spanningSets ν n)
      (measure_spanningSets_lt_top ν n).ne
  let H'' : Ω × S → ℝ≥0∞ := fun p => if p.2 ∈ A then H' p else 0
  have hH''meas : Measurable H'' :=
    Measurable.ite (hA.preimage measurable_snd) hH'meas measurable_const
  have hH''fin : ∀ᵐ s ∂μ, ∀ᵐ ω ∂P, H'' (ω, s) < ∞ := by
    filter_upwards [hHfin] with s hs
    by_cases hsA : s ∈ A
    · filter_upwards [hs hsA, hη_goodP] with ω hωfin hωgood
      have hK : Kν (η ω) = η ω := finiteKernelOnMeasure_apply ν hωgood
      simp only [H'', hsA, ite_true, H', hK]
      exact hωfin
    · filter_upwards with ω
      simp [H'', hsA]
  have hH''zero : ∀ᵐ ω ∂P, μ {s | H'' (ω, s) = ∞} = 0 :=
    ae_measure_eq_zero_of_ae_ae_lt_top hH''meas hH''fin
  have hH_ae_zero : ∀ᵐ ω ∂P, μ {s | s ∈ A ∧ Hfun ω s = ∞} = 0 := by
    filter_upwards [hH''zero, hη_goodP] with ω hωzero hωgood
    have hK : Kν (η ω) = η ω := finiteKernelOnMeasure_apply ν hωgood
    have hset : {s | H'' (ω, s) = ∞} = {s | s ∈ A ∧ Hfun ω s = ∞} := by
      ext s
      by_cases hsA : s ∈ A
      · simp [H'', H', Hfun, hK, hsA]
      · simp [H'', hsA]
    rwa [hset] at hωzero
  let Yn' : ℕ → Ω → ℝ≥0∞ := fun n ω => ∫⁻ s,
    (A.indicator (fun s => ENNReal.oneSubExpNeg (tfun n * H' (ω, s)))) s ∂μ
  have hYn'_meas : ∀ n, Measurable (Yn' n) := by
    intro n
    have h1 : Measurable (fun p : Ω × S => ENNReal.oneSubExpNeg (tfun n * H' p)) :=
      measurable_oneSubExpNeg.comp (measurable_const.mul hH'meas)
    have hf : Measurable (fun p : Ω × S =>
        (A.indicator (fun s => ENNReal.oneSubExpNeg (tfun n * H' p))) p.2) := by
      simpa only [Set.indicator_apply] using
        Measurable.ite (hA.preimage measurable_snd) h1 measurable_const
    exact Measurable.lintegral_prod_right' (ν := μ) hf
  have hYn'_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => Yn' n ω) atTop (𝓝 0) := by
    filter_upwards [hH_ae_zero, hη_goodP, ae_sigmaFinite_of_isPoissonProcess hη]
      with ω hωzero hωgood hωsf
    let _ : SigmaFinite (η ω) := hωsf
    have hH_det_meas : Measurable (fun s : S => Hfun ω s) :=
      Measurable.lintegral_prod_right' (ν := η ω) (f := g) hg
    have hK : Kν (η ω) = η ω := finiteKernelOnMeasure_apply ν hωgood
    have hbound_fin : ∫⁻ s, A.indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ ≠ ∞ := by
      rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
      simpa using hAfin.ne
    have hdom := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n s => (A.indicator (fun s => ENNReal.oneSubExpNeg (tfun n * Hfun ω s))) s)
      (f := fun _ => (0 : ℝ≥0∞))
      (bound := A.indicator (fun _ => (1 : ℝ≥0∞)))
      (fun n => (measurable_oneSubExpNeg.comp (measurable_const.mul hH_det_meas)).indicator hA)
      (fun n => Filter.Eventually.of_forall fun s => by
        by_cases hsA : s ∈ A
        · simp only [Set.indicator_of_mem hsA]
          exact oneSubExpNeg_le_one _
        · simp only [Set.indicator_of_notMem hsA, le_refl])
      hbound_fin
      (by
        have hfinite_ae : ∀ᵐ s ∂μ, ¬ (s ∈ A ∧ Hfun ω s = ∞) := by
          rw [ae_iff]
          simpa using hωzero
        filter_upwards [hfinite_ae] with s hs
        by_cases hsA : s ∈ A
        · have hne : Hfun ω s ≠ ∞ := fun htop => hs ⟨hsA, htop⟩
          have hlimψ := tendsto_oneSubExpNeg_inv_mul (Hfun ω s)
          have hlim0 : Tendsto (fun n => ENNReal.oneSubExpNeg (tfun n * Hfun ω s))
              atTop (𝓝 0) := by simpa [tfun, hne] using hlimψ
          simpa [Set.indicator_of_mem hsA] using hlim0
        · simp only [Set.indicator_of_notMem hsA]
          exact tendsto_const_nhds)
    have hdom' : Tendsto (fun n => ∫⁻ s,
        (A.indicator (fun s => ENNReal.oneSubExpNeg (tfun n * Hfun ω s))) s ∂μ)
        atTop (𝓝 0) := by
      simpa using hdom
    simpa only [Yn', hK, H', tfun] using hdom'
  have hψYn'_tendsto : Tendsto (fun n => ∫⁻ ω, ENNReal.oneSubExpNeg (Yn' n ω) ∂P)
      atTop (𝓝 0) := by
    have hbound_fin : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
    have hdom := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun n ω => ENNReal.oneSubExpNeg (Yn' n ω))
      (f := fun _ => (0 : ℝ≥0∞)) (bound := fun _ => (1 : ℝ≥0∞))
      (fun n => (measurable_oneSubExpNeg.comp (hYn'_meas n)).aemeasurable)
      (fun _ => Filter.Eventually.of_forall fun _ => oneSubExpNeg_le_one _)
      hbound_fin
      (by
        filter_upwards [hYn'_tendsto] with ω hω
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
          (show (fun _ : ℕ => (0 : ℝ≥0∞)) ≤
              fun n => ENNReal.oneSubExpNeg (Yn' n ω) from fun _ => bot_le)
          (fun n => oneSubExpNeg_le_self _))
    simpa using hdom
  refine hψYn'_tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
  let g1n : S × T → ℝ≥0∞ := fun z => tfun n * (A ×ˢ Set.univ).indicator g z
  have hg1n : Measurable g1n := measurable_const.mul (hg.indicator (hA.prod MeasurableSet.univ))
  have hcond := lintegral_oneSubExpNeg_prod_poisson hξ hη hind hg1n
  have hleft_eq : ∀ ω, ∫⁻ z, g1n z ∂(ξ ω).prod (η ω) =
      tfun n * ∫⁻ z, (A ×ˢ Set.univ).indicator g z ∂(ξ ω).prod (η ω) := by
    intro ω
    exact lintegral_const_mul (tfun n) (hg.indicator (hA.prod MeasurableSet.univ))
  have hright_ae : (fun ω => (∫⁻ s, ENNReal.oneSubExpNeg
      (∫⁻ t, g1n (s, t) ∂η ω) ∂μ)) =ᵐ[P] fun ω => Yn' n ω := by
    filter_upwards [hη_goodP] with ω hωgood
    have hK : Kν (η ω) = η ω := finiteKernelOnMeasure_apply ν hωgood
    have hrow : ∀ s, ∫⁻ t, g1n (s, t) ∂η ω =
        tfun n * (if s ∈ A then Hfun ω s else 0) := by
      intro s
      have hsec : Measurable (fun t : T => (A ×ˢ Set.univ).indicator g (s, t)) :=
        (hg.indicator (hA.prod MeasurableSet.univ)).comp
          (measurable_const.prodMk measurable_id)
      have hstep : ∫⁻ t, g1n (s, t) ∂η ω =
          tfun n * ∫⁻ t, (A ×ˢ Set.univ).indicator g (s, t) ∂η ω := by
        simp only [g1n]
        exact lintegral_const_mul (tfun n) hsec
      rw [hstep]
      congr 1
      by_cases hsA : s ∈ A
      · have hfun : (fun t : T => (A ×ˢ Set.univ).indicator g (s, t)) =
            fun t => g (s, t) := by
          funext t
          simp [Set.mem_prod, hsA]
        rw [hfun]
        simp [Hfun, hsA]
      · have hfun : (fun t : T => (A ×ˢ Set.univ).indicator g (s, t)) =
            fun _ => (0 : ℝ≥0∞) := by
          funext t
          simp [Set.mem_prod, hsA]
        rw [hfun]
        simp [hsA]
    have hψrow : ∀ s, ENNReal.oneSubExpNeg (∫⁻ t, g1n (s, t) ∂η ω) =
        (A.indicator (fun s => ENNReal.oneSubExpNeg (tfun n * Hfun ω s))) s := by
      intro s
      rw [hrow s]
      by_cases hsA : s ∈ A
      · simp [hsA]
      · simp [hsA, oneSubExpNeg_zero]
    simp_rw [hψrow]
    simp only [Yn', H', hK, Hfun]
  calc
    ∫⁻ ω, ENNReal.oneSubExpNeg (Yn' n ω) ∂P
      = ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ s, ENNReal.oneSubExpNeg (∫⁻ t, g1n (s, t) ∂η ω) ∂μ) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hright_ae] with ω hω
        rw [← hω]
    _ = ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, g1n z ∂(ξ ω).prod (η ω)) ∂P := hcond.symm
    _ = ∫⁻ ω, ENNReal.oneSubExpNeg
          ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∫⁻ z,
            (A ×ˢ Set.univ).indicator g z ∂(ξ ω).prod (η ω)) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [hleft_eq ω]

end Kallenberg.Internal.PointProcesses
