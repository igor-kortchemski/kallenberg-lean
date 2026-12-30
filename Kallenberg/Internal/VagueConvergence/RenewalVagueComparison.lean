/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VagueTestFunctionChecks
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.VagueTightness
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results

Comparison with the vague convergence in distribution of the renewal chapter.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueConvergenceInLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

/-! ### Elementary integral and measurability facts -/

/-- For a measurable nonnegative function `f`, the Bochner integral of `f` against any measure is
the real part of the lower Lebesgue integral. -/
private lemma integral_coe_nnreal_eq_toReal_lintegral {S : Type*} [MeasurableSpace S] {f : S → ℝ≥0}
    (hf : Measurable f) (μ : Measure S) :
    ∫ x, (f x : ℝ) ∂μ = (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => NNReal.coe_nonneg (f x))
    ((NNReal.continuous_coe.measurable.comp hf).aestronglyMeasurable)]
  congr 1
  exact lintegral_congr fun x => ENNReal.ofReal_coe_nnreal

/-- The Bochner integral of a continuous nonnegative function with compact support against a random
measure is almost everywhere measurable. -/
private lemma aemeasurable_integral_coe_nnreal_of_isVagueTestFunction {S Ω : Type*}
    [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] [Bornology S] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : S → ℝ≥0} (hf : IsVagueTestFunction f) {ξ : Ω → Measure S}
    (hξ : AEMeasurable ξ P) :
    AEMeasurable (fun ω => ∫ x, (f x : ℝ) ∂ξ ω) P := by
  have hlin : AEMeasurable (fun ω => ∫⁻ x, (f x : ℝ≥0∞) ∂ξ ω) P :=
    (Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal).comp_aemeasurable hξ
  have htoReal : AEMeasurable (fun ω => (∫⁻ x, (f x : ℝ≥0∞) ∂ξ ω).toReal) P :=
    ENNReal.measurable_toReal.comp_aemeasurable hlin
  refine htoReal.congr ?_
  filter_upwards with ω
  exact (integral_coe_nnreal_eq_toReal_lintegral hf.continuous.measurable (ξ ω)).symm

/-- The indicator of a bounded measurable set is dominated pointwise by a test function equal to `1`
on the set. -/
private lemma measure_le_lintegral_of_testFunction_eq_one {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [Bornology S] {B : Set S} {f : S → ℝ≥0} (hB : MeasurableSet B)
    (hf_one : ∀ s ∈ B, f s = 1) (μ : Measure S) :
    μ B ≤ ∫⁻ s, (f s : ℝ≥0∞) ∂μ := by
  calc μ B = ∫⁻ s, B.indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ := (lintegral_indicator_one hB).symm
    _ ≤ ∫⁻ s, (f s : ℝ≥0∞) ∂μ := by
      refine lintegral_mono fun s => ?_
      by_cases hs : s ∈ B
      · rw [Set.indicator_of_mem hs]
        change (1 : ℝ≥0∞) ≤ (f s : ℝ≥0∞)
        rw [hf_one s hs]
        exact le_rfl
      · rw [Set.indicator_of_notMem hs]
        exact zero_le

/-! ### Bounded continuous functions built from exponentials -/

/-- The bounded continuous function `x ↦ exp(-t max(x, 0))` on the real line. -/
private noncomputable def expNegMulMax (t : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.exp (-((t : ℝ) * max x 0)), by fun_prop⟩ 1
    (by
      intro x y
      have hx0 : 0 ≤ Real.exp (-((t : ℝ) * max x 0)) := (Real.exp_pos _).le
      have hx1 : Real.exp (-((t : ℝ) * max x 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg t) (le_max_right x 0))
      have hy0 : 0 ≤ Real.exp (-((t : ℝ) * max y 0)) := (Real.exp_pos _).le
      have hy1 : Real.exp (-((t : ℝ) * max y 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg t) (le_max_right y 0))
      rw [Real.dist_eq]
      change |Real.exp (-((t : ℝ) * max x 0)) - Real.exp (-((t : ℝ) * max y 0))| ≤ (1 : ℝ)
      rw [abs_le]
      constructor <;> linarith)

private lemma expNegMulMax_apply (t : ℝ≥0) (x : ℝ) :
    expNegMulMax t x = Real.exp (-((t : ℝ) * max x 0)) := rfl

/-- The bounded continuous function `x ↦ 1 - exp(-t max(x, 0))` on the real line. -/
private noncomputable def oneSubExpNegMulMax (t : ℝ≥0) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => 1 - Real.exp (-((t : ℝ) * max x 0)), by fun_prop⟩ 1
    (by
      intro x y
      have hx0 : 0 ≤ Real.exp (-((t : ℝ) * max x 0)) := (Real.exp_pos _).le
      have hx1 : Real.exp (-((t : ℝ) * max x 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg t) (le_max_right x 0))
      have hy0 : 0 ≤ Real.exp (-((t : ℝ) * max y 0)) := (Real.exp_pos _).le
      have hy1 : Real.exp (-((t : ℝ) * max y 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg t) (le_max_right y 0))
      rw [Real.dist_eq]
      change |(1 - Real.exp (-((t : ℝ) * max x 0))) -
        (1 - Real.exp (-((t : ℝ) * max y 0)))| ≤ (1 : ℝ)
      rw [abs_le]
      constructor <;> linarith)

private lemma oneSubExpNegMulMax_apply (t : ℝ≥0) (x : ℝ) :
    oneSubExpNegMulMax t x = 1 - Real.exp (-((t : ℝ) * max x 0)) := rfl

private lemma oneSubExpNegMulMax_nonneg (t : ℝ≥0) (x : ℝ) : 0 ≤ oneSubExpNegMulMax t x := by
  rw [oneSubExpNegMulMax_apply]
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (NNReal.coe_nonneg t) (le_max_right x 0))))

private lemma oneSubExpNegMulMax_le_one (t : ℝ≥0) (x : ℝ) : oneSubExpNegMulMax t x ≤ 1 := by
  rw [oneSubExpNegMulMax_apply]
  linarith [(Real.exp_pos (-((t : ℝ) * max x 0))).le]

/-! ### Test functions from nonnegative continuous functions -/

/-- If the bounded sets are the relatively compact ones, the nonnegative part of a continuous
nonnegative function with compact support is a test function. -/
private lemma isVagueTestFunction_toNNReal_of_hasCompactSupport {S : Type*} [TopologicalSpace S]
    [Bornology S] (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {f : S → ℝ} (hf_cont : Continuous f) (hf_nonneg : ∀ s, 0 ≤ f s) (hf_supp : HasCompactSupport f) :
    IsVagueTestFunction (fun s => Real.toNNReal (f s)) := by
  refine (isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mpr
    ⟨continuous_real_toNNReal.comp hf_cont, ?_⟩
  have hsupp_eq : Function.support (fun s => Real.toNNReal (f s)) = Function.support f := by
    ext s
    simp only [Function.mem_support]
    constructor
    · intro hsf hf0
      exact hsf (by simp [hf0])
    · intro hfs
      have hpos : 0 < f s := lt_of_le_of_ne (hf_nonneg s) (Ne.symm hfs)
      exact (Real.toNNReal_pos.mpr hpos).ne'
  simpa [HasCompactSupport, tsupport, hsupp_eq] using hf_supp

/-! ### From vague convergence in law to integrals -/

/-- If `ξ_i → ζ` for the vague topology in law, then for a continuous nonnegative function `f`
with compact support, the integrals `∫ f dξ_i` converge in distribution to `∫ f dζ`. -/
private theorem tendsto_integral_comp_of_tendstoInLawVague {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {ι : Type*} {l : Filter ι} {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {ξ : ι → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ i, IsRandomMeasure (ξ i) P₀) (hζ : IsRandomMeasure ζ P')
    (h : TendstoInLawVague ξ l ζ (fun _ ↦ P₀) P')
    {f : S → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nonneg : ∀ s, 0 ≤ f s) (F : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (∫ x, f x ∂ξ i ω) ∂P₀) l
      (𝓝 (∫ ω, F (∫ x, f x ∂ζ ω) ∂P')) := by
  let fnn : S → ℝ≥0 := fun s => Real.toNNReal (f s)
  have hfnn : IsVagueTestFunction fnn :=
    isVagueTestFunction_toNNReal_of_hasCompactSupport hb hf_cont hf_nonneg hf_supp
  let L : BoundedlyFiniteMeasure S → ℝ := fun μ =>
    (∫⁻ s, (fnn s : ℝ≥0∞) ∂(μ : Measure S)).toReal
  have hL_cont : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun μ => ?_
    have hI_cont : ContinuousAt (fun ν : BoundedlyFiniteMeasure S =>
        ∫⁻ s, (fnn s : ℝ≥0∞) ∂(ν : Measure S)) μ :=
      (continuous_lintegral_of_isVagueTestFunction hfnn).continuousAt
    have hfin : (∫⁻ s, (fnn s : ℝ≥0∞) ∂(μ : Measure S)) ≠ ∞ :=
      (lintegral_lt_top_of_isVagueTestFunction hfnn μ.2).ne
    refine ContinuousAt.comp (g := ENNReal.toReal)
      (f := fun ν : BoundedlyFiniteMeasure S =>
        ∫⁻ s, (fnn s : ℝ≥0∞) ∂(ν : Measure S)) ?_ hI_cont
    exact ENNReal.continuousAt_toReal hfin
  let G : BoundedlyFiniteMeasure S →ᵇ ℝ := F.compContinuous ⟨L, hL_cont⟩
  have hG := h G
  have hL_eq : ∀ μ : BoundedlyFiniteMeasure S, L μ = ∫ x, f x ∂(μ : Measure S) := by
    intro μ
    have h1 : L μ = ∫ x, (fnn x : ℝ) ∂(μ : Measure S) :=
      (integral_coe_nnreal_eq_toReal_lintegral hfnn.continuous.measurable (μ : Measure S)).symm
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun s => Real.coe_toNNReal (f s) (hf_nonneg s))
  have hleft : ∀ i, ∫ ω, G ((ξ i ω).boundedlyFiniteVersion) ∂P₀ =
      ∫ ω, F (∫ x, f x ∂ξ i ω) ∂P₀ := by
    intro i
    refine integral_congr_ae ?_
    filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure (hξ i)] with ω hω
    change F (L ((ξ i ω).boundedlyFiniteVersion)) = F (∫ x, f x ∂ξ i ω)
    rw [hL_eq, hω]
  have hright : ∫ ω, G ((ζ ω).boundedlyFiniteVersion) ∂P' =
      ∫ ω, F (∫ x, f x ∂ζ ω) ∂P' := by
    refine integral_congr_ae ?_
    filter_upwards [ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hζ] with ω hω
    change F (L ((ζ ω).boundedlyFiniteVersion)) = F (∫ x, f x ∂ζ ω)
    rw [hL_eq, hω]
  simp_rw [hleft] at hG
  rw [hright] at hG
  exact hG

/-! ### The scalar compactness hypothesis from vague convergence in distribution -/

/-- If `ξ_n → ζ` for vague convergence in distribution, then for every test function `f` and every
`ε > 0` there is `t > 0` such that the limsup of `E (1 - e^{-t ξ_n f})` is `< ε`. -/
private theorem exists_limsup_oneSubExpNeg_lt_of_tendstoVaguelyInDistribution {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    (hξ : ∀ n, IsRandomMeasure (ξ n) P₀) (hζ : IsRandomMeasure ζ P')
    (h : TendstoVaguelyInDistribution ξ atTop ζ P₀ P')
    {f : S → ℝ≥0} (hf : IsVagueTestFunction f) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧
      limsup (fun n => ∫⁻ ω, ENNReal.oneSubExpNeg
        (ENNReal.ofReal t * ∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P₀) atTop < ENNReal.ofReal ε := by
  let f_real : S → ℝ := fun s => (f s : ℝ)
  have hf_real_cont : Continuous f_real := NNReal.continuous_coe.comp hf.continuous
  have hf_real_supp : HasCompactSupport f_real := by
    have hcomp : HasCompactSupport f :=
      ((isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mp hf).2
    simpa [f_real, Function.comp_def] using
      hcomp.comp_left (g := fun a : ℝ≥0 => (a : ℝ)) NNReal.coe_zero
  have hf_real_nonneg : ∀ s, 0 ≤ f_real s := fun s => NNReal.coe_nonneg (f s)
  let Y : ℕ → Ω₀ → ℝ := fun n ω => ∫ x, f_real x ∂ξ n ω
  let Yinf : Ω' → ℝ := fun ω => ∫ x, f_real x ∂ζ ω
  have hdist : TendstoInDistribution Y atTop Yinf (fun _ => P₀) P' :=
    h f_real hf_real_cont hf_real_supp hf_real_nonneg
  have hY_aem : ∀ n, AEMeasurable (Y n) P₀ := fun n =>
    aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hf (hξ n).measurable.aemeasurable
  have hYinf_aem : AEMeasurable Yinf P' :=
    aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hf hζ.measurable.aemeasurable
  let a : ℝ → ℝ := fun t =>
    ∫ ω, (1 - Real.exp (-(t * max (Yinf ω) 0))) ∂P'
  have hlim_a : Tendsto (fun n : ℕ => a (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hF_aes : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
        1 - Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0))) P' := by
      intro n
      have hcont : Continuous (fun x : ℝ =>
          1 - Real.exp (-((1 / ((n : ℝ) + 1)) * max x 0))) := by fun_prop
      exact hcont.comp_aestronglyMeasurable hYinf_aem.aestronglyMeasurable
    have hbound : ∀ n : ℕ, ∀ᵐ ω ∂P',
        ‖1 - Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0))‖ ≤ (1 : ℝ) := by
      intro n
      filter_upwards with ω
      have htpos : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      have hx0 : 0 ≤ Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0)) :=
        (Real.exp_pos _).le
      have hx1 : Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg htpos (le_max_right _ 0))
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have hlim_pt : ∀ᵐ ω ∂P', Tendsto (fun n : ℕ =>
        1 - Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0)))
        atTop (𝓝 (0 : ℝ)) := by
      filter_upwards with ω
      have hcont : Continuous (fun x : ℝ => 1 - Real.exp (-x)) := by fun_prop
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * max (Yinf ω) 0)
          atTop (𝓝 0) := by
        simpa using htend.mul_const (max (Yinf ω) 0)
      have h2 := (hcont.tendsto 0).comp h1
      simpa [Function.comp_def] using h2
    have hconv := tendsto_integral_of_dominated_convergence (μ := P')
      (F := fun n ω => 1 - Real.exp (-((1 / ((n : ℝ) + 1)) * max (Yinf ω) 0)))
      (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
      hF_aes (integrable_const (1 : ℝ)) hbound hlim_pt
    simpa [a] using hconv
  have hev : ∀ᶠ n : ℕ in atTop, a (1 / ((n : ℝ) + 1)) < ε :=
    hlim_a.eventually (isOpen_Iio.mem_nhds (by simpa using hε))
  obtain ⟨n, hn⟩ := hev.exists
  let t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by
    dsimp [t]
    positivity
  let ψ : ℝ →ᵇ ℝ := oneSubExpNegMulMax (Real.toNNReal t)
  have hψconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY_aem hYinf_aem).mp
    hdist ψ
  let U : ℕ → ℝ≥0∞ := fun k =>
    ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * ∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω) ∂P₀
  have hU_eq : ∀ k, U k = ENNReal.ofReal (∫ ω, ψ (Y k ω) ∂P₀) := by
    intro k
    have hpt : ∀ᵐ ω ∂P₀, ENNReal.oneSubExpNeg
        (ENNReal.ofReal t * ∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω) = ENNReal.ofReal (ψ (Y k ω)) := by
      filter_upwards [(hξ k).ae_isBoundedlyFinite] with ω hω
      have hXfin : (∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω) < ∞ :=
        lintegral_lt_top_of_isVagueTestFunction hf hω
      have hXne : (∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω) ≠ ∞ := hXfin.ne
      have hY_eq : Y k ω = (∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω).toReal :=
        integral_coe_nnreal_eq_toReal_lintegral hf.continuous.measurable (ξ k ω)
      have hYnn : 0 ≤ Y k ω := integral_nonneg fun s => NNReal.coe_nonneg (f s)
      have hX_ofReal : (∫⁻ s, (f s : ℝ≥0∞) ∂ξ k ω) = ENNReal.ofReal (Y k ω) := by
        rw [hY_eq, ENNReal.ofReal_toReal hXne]
      rw [hX_ofReal, ← ENNReal.ofReal_mul ht.le,
        Kallenberg.Internal.PointProcesses.oneSubExpNeg_ofReal (mul_nonneg ht.le hYnn)]
      congr 1
      rw [oneSubExpNegMulMax_apply]
      have hmax : max (Y k ω) 0 = Y k ω := max_eq_left hYnn
      rw [hmax, Real.coe_toNNReal t ht.le]
    have hψ_aes : AEStronglyMeasurable (fun ω => ψ (Y k ω)) P₀ :=
      ψ.continuous.comp_aestronglyMeasurable (hY_aem k).aestronglyMeasurable
    have hψ_int : Integrable (fun ω => ψ (Y k ω)) P₀ := by
      refine Integrable.of_bound hψ_aes 1 (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (oneSubExpNegMulMax_nonneg (Real.toNNReal t) _)]
      exact oneSubExpNegMulMax_le_one (Real.toNNReal t) _
    calc U k = ∫⁻ ω, ENNReal.ofReal (ψ (Y k ω)) ∂P₀ := lintegral_congr_ae hpt
      _ = ENNReal.ofReal (∫ ω, ψ (Y k ω) ∂P₀) :=
          (ofReal_integral_eq_lintegral_ofReal hψ_int
            (Eventually.of_forall fun ω => oneSubExpNegMulMax_nonneg (Real.toNNReal t) _)).symm
  have hU_lim : Tendsto U atTop
      (𝓝 (ENNReal.ofReal (∫ ω, ψ (Yinf ω) ∂P'))) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto (∫ ω, ψ (Yinf ω) ∂P')).comp hψconv
    simp_rw [Function.comp_def] at h1
    simpa only [← hU_eq] using h1
  have hlimsup_eq : limsup U atTop = ENNReal.ofReal (∫ ω, ψ (Yinf ω) ∂P') :=
    hU_lim.limsup_eq
  have hψ_lt : ∫ ω, ψ (Yinf ω) ∂P' < ε := by
    have hEq : ∫ ω, ψ (Yinf ω) ∂P' = a t := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change ψ (Yinf ω) = (fun ω => 1 - Real.exp (-(t * max (Yinf ω) 0))) ω
      dsimp only
      dsimp [ψ]
      rw [oneSubExpNegMulMax_apply, Real.coe_toNNReal t ht.le]
    rw [hEq]
    exact hn
  refine ⟨t, ht, ?_⟩
  rw [hlimsup_eq]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hψ_lt

/-! ### Vague tightness from vague convergence in distribution -/

/-- On a metric space where bounded sets are the relatively compact ones, vague convergence in
distribution of a sequence implies vague tightness. -/
private theorem isVaguelyTight_of_tendstoVaguelyInDistribution {S : Type*}
    [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    (hξ : ∀ n, IsRandomMeasure (ξ n) P₀) (hζ : IsRandomMeasure ζ P')
    (h : TendstoVaguelyInDistribution ξ atTop ζ P₀ P') :
    IsVaguelyTight ξ (fun _ => P₀) := by
  rw [isVaguelyTight_iff_tendsto_measure_and_iInf_lintegral hξ]
  constructor
  · intro B hBmeas hBbdd
    have hex_f : ∃ f : S → ℝ≥0, IsVagueTestFunction f ∧ (∀ s ∈ B, f s = 1) ∧
        (∀ s, f s ≤ 1) := by
      rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
      · refine ⟨fun _ => (0 : ℝ≥0), ?_, ?_, ?_⟩
        · exact ⟨continuous_const, ⟨0, fun _ => le_rfl⟩, by simp⟩
        · intro s hs
          exact (hS.false s).elim
        · intro s
          exact zero_le
      · obtain ⟨r, hr⟩ := hBbdd.subset_closedBall x₀
        let N : ℕ := ⌈r⌉₊
        have hBsub : B ⊆ Metric.closedBall x₀ (N : ℝ) := by
          refine hr.trans (Metric.closedBall_subset_closedBall ?_)
          exact Nat.le_ceil r
        refine ⟨radialCutoff x₀ N, isVagueTestFunction_radialCutoff x₀ N, ?_,
          radialCutoff_le_one x₀ N⟩
        intro s hs
        exact radialCutoff_eq_one (hBsub hs)
    obtain ⟨f, hf, hf_one, _hf_le⟩ := hex_f
    let X : ℕ → Ω₀ → ℝ≥0∞ := fun n ω => ∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω
    have hXmeas : ∀ n, Measurable (X n) := fun n =>
      (Measure.measurable_lintegral hf.continuous.measurable.coe_nnreal_ennreal).comp
        (hξ n).measurable
    have hXfin : ∀ n, ∀ᵐ ω ∂P₀, X n ω ≠ ∞ := by
      intro n
      filter_upwards [(hξ n).ae_isBoundedlyFinite] with ω hω
      exact (lintegral_lt_top_of_isVagueTestFunction hf hω).ne
    have hX_bound : ∀ n ω, ξ n ω B ≤ X n ω := fun n ω =>
      measure_le_lintegral_of_testFunction_eq_one hBmeas hf_one (ξ n ω)
    have hscalar : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
        limsup (fun n => ∫⁻ ω, ENNReal.oneSubExpNeg (ENNReal.ofReal t * X n ω) ∂P₀)
          atTop < ENNReal.ofReal ε :=
      fun ε hε =>
        exists_limsup_oneSubExpNeg_lt_of_tendstoVaguelyInDistribution hb hξ hζ h hf ε hε
    have hR := exists_forall_measure_gt_le_of_limsup_oneSubExpNeg
      (P := fun _ : ℕ => P₀) (X := X) hXmeas hXfin hscalar
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases htop : ε = ∞
    · subst htop
      refine ⟨0, fun r _ => ?_⟩
      refine iSup_le fun n => ?_
      calc P₀ {ω | (r : ℝ≥0∞) < ξ n ω B}
          ≤ P₀ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
        _ ≤ (∞ : ℝ≥0∞) := le_top
    · have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨R, hRtop, hRle⟩ := hR (ε.toReal / 2) (by positivity)
      let rR : ℝ≥0 := R.toNNReal
      have hrR : (rR : ℝ≥0∞) = R := ENNReal.coe_toNNReal hRtop
      refine ⟨rR, fun r hr => ?_⟩
      have hsup : ⨆ n, P₀ {ω | (r : ℝ≥0∞) < ξ n ω B} ≤
          ENNReal.ofReal (ε.toReal / 2) := by
        refine iSup_le fun n => ?_
        have hsub : {ω | (r : ℝ≥0∞) < ξ n ω B} ⊆ {ω | R < X n ω} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          have hRle_r : R ≤ (r : ℝ≥0∞) := by
            rw [← hrR]
            exact ENNReal.coe_le_coe.mpr hr
          exact lt_of_le_of_lt hRle_r (lt_of_lt_of_le hω (hX_bound n ω))
        exact (measure_mono hsub).trans (hRle n)
      refine hsup.trans ?_
      calc ENNReal.ofReal (ε.toReal / 2) ≤ ENNReal.ofReal ε.toReal :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ε := ENNReal.ofReal_toReal htop
  · intro B _hBmeas hBbdd
    apply le_antisymm ?_ (zero_le)
    refine iInf₂_le_of_le (closure B) ((hb B).mp hBbdd) ?_
    have hdiff : B \ closure B = ∅ := Set.sdiff_eq_empty.mpr subset_closure
    simp [hdiff]

/-! ### Laplace convergence for test functions -/

/-- If `ξ_n → ζ` for vague convergence in distribution, the Laplace functionals at any test
function converge. -/
private theorem tendsto_integral_expNeg_lintegral_of_tendstoVaguelyInDistribution {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    (hξ : ∀ n, IsRandomMeasure (ξ n) P₀) (hζ : IsRandomMeasure ζ P')
    (h : TendstoVaguelyInDistribution ξ atTop ζ P₀ P')
    {f : S → ℝ≥0} (hf : IsVagueTestFunction f) :
    Tendsto (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P₀) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P')) := by
  let f_real : S → ℝ := fun s => (f s : ℝ)
  have hf_real_cont : Continuous f_real := NNReal.continuous_coe.comp hf.continuous
  have hf_real_supp : HasCompactSupport f_real := by
    have hcomp : HasCompactSupport f :=
      ((isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mp hf).2
    simpa [f_real, Function.comp_def] using
      hcomp.comp_left (g := fun a : ℝ≥0 => (a : ℝ)) NNReal.coe_zero
  have hf_real_nonneg : ∀ s, 0 ≤ f_real s := fun s => NNReal.coe_nonneg (f s)
  let Y : ℕ → Ω₀ → ℝ := fun n ω => ∫ x, f_real x ∂ξ n ω
  let Yinf : Ω' → ℝ := fun ω => ∫ x, f_real x ∂ζ ω
  have hdist : TendstoInDistribution Y atTop Yinf (fun _ => P₀) P' :=
    h f_real hf_real_cont hf_real_supp hf_real_nonneg
  have hY_aem : ∀ n, AEMeasurable (Y n) P₀ := fun n =>
    aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hf (hξ n).measurable.aemeasurable
  have hYinf_aem : AEMeasurable Yinf P' :=
    aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hf hζ.measurable.aemeasurable
  let ψ : ℝ →ᵇ ℝ := expNegMulMax 1
  have hψconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY_aem hYinf_aem).mp
    hdist ψ
  have hleft : ∀ n, ∫ ω, ψ (Y n ω) ∂P₀ =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P₀ := by
    intro n
    refine integral_congr_ae ?_
    filter_upwards [(hξ n).ae_isBoundedlyFinite] with ω hω
    have hXfin : (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) < ∞ :=
      lintegral_lt_top_of_isVagueTestFunction hf hω
    have hXne : (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ≠ ∞ := hXfin.ne
    have hY_eq : Y n ω = (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω).toReal :=
      integral_coe_nnreal_eq_toReal_lintegral hf.continuous.measurable (ξ n ω)
    rw [hY_eq]
    simp [ψ, expNegMulMax_apply, ENNReal.expNeg, hXne]
  have hright : ∫ ω, ψ (Yinf ω) ∂P' =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P' := by
    refine integral_congr_ae ?_
    filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
    have hXfin : (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) < ∞ :=
      lintegral_lt_top_of_isVagueTestFunction hf hω
    have hXne : (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ≠ ∞ := hXfin.ne
    have hY_eq : Yinf ω = (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω).toReal :=
      integral_coe_nnreal_eq_toReal_lintegral hf.continuous.measurable (ζ ω)
    rw [hY_eq]
    simp [ψ, expNegMulMax_apply, ENNReal.expNeg, hXne]
  simp_rw [hleft] at hψconv
  rw [hright] at hψconv
  exact hψconv

/-! ### The sequence case of the equivalence -/

/-- Vague convergence in distribution implies convergence in law for the vague topology along the
filter `atTop` on sequences. -/
private theorem tendstoInLawVague_atTop_of_tendstoVaguelyInDistribution {S : Type*}
    [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    (hξ : ∀ n, IsRandomMeasure (ξ n) P₀) (hζ : IsRandomMeasure ζ P')
    (h : TendstoVaguelyInDistribution ξ atTop ζ P₀ P') :
    TendstoInLawVague ξ atTop ζ (fun _ => P₀) P' := by
  let locCptMetrizable : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) :=
    metrizableSpace_boundedlyFiniteMeasure
  let locCptSecondCountable : SecondCountableTopology (BoundedlyFiniteMeasure S) :=
    secondCountableTopology_boundedlyFiniteMeasure
  let locCptBorel : BorelSpace (BoundedlyFiniteMeasure S) :=
    borelSpace_boundedlyFiniteMeasure
  have htight : IsVaguelyTight ξ (fun _ : ℕ => P₀) :=
    isVaguelyTight_of_tendstoVaguelyInDistribution hb hξ hζ h
  have hlap : ∀ f : S → ℝ≥0, IsVagueTestFunction f → (∀ s, f s ≤ 1) →
      Tendsto (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P₀) atTop
        (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P')) := by
    intro f hf _hf_le
    exact tendsto_integral_expNeg_lintegral_of_tendstoVaguelyInDistribution hb hξ hζ h hf
  exact tendstoInLawVague_of_laplace_of_tight hξ hζ 1 zero_lt_one htight hlap

/-! ### Comparison with `TendstoVaguelyInDistribution` -/

/-- Comparison with `TendstoVaguelyInDistribution`, which was introduced for renewal theory: on a
locally compact space, where the bounded sets are the relatively compact ones, and for random
measures on one probability space, the two notions agree along every countably generated filter
(sequences, and `t → ∞` in `ℝ` as in `[kallenberg2021]`, Theorem 12.21). -/
theorem tendstoInLawVague_iff_tendstoVaguelyInDistribution {S : Type*} [t : TopologicalSpace S]
    [hlc : LocallyCompactSpace S] [hsc : SecondCountableTopology S] [ht2 : T2Space S]
    [hms : MeasurableSpace S] [hborel : BorelSpace S] [b : Bornology S]
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B)) {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ξ : ι → Ω₀ → Measure S} {ζ : Ω' → Measure S}
    (hξ : ∀ i, IsRandomMeasure (ξ i) P₀) (hζ : IsRandomMeasure ζ P') :
    TendstoInLawVague ξ l ζ (fun _ ↦ P₀) P' ↔ TendstoVaguelyInDistribution ξ l ζ P₀ P' := by
  obtain ⟨m, htop, hborn, hcomp⟩ := exists_metricSpace_of_locallyCompact S hb
  have hmt : m.toUniformSpace.toTopologicalSpace = t := htop
  have hmb : m.toBornology = b := hborn
  let : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
  let : Bornology S := m.toBornology
  let : MetricSpace S := m
  have locCptComplete : CompleteSpace S := hcomp
  have locCptLocCpt : LocallyCompactSpace S := by
    change @LocallyCompactSpace S m.toUniformSpace.toTopologicalSpace
    rw [hmt]
    exact hlc
  have locCptSecondCountable : SecondCountableTopology S := by
    change @SecondCountableTopology S m.toUniformSpace.toTopologicalSpace
    rw [hmt]
    exact hsc
  have locCptT2 : T2Space S := by
    change @T2Space S m.toUniformSpace.toTopologicalSpace
    rw [hmt]
    exact ht2
  have locCptBorel : BorelSpace S := by
    change @BorelSpace S m.toUniformSpace.toTopologicalSpace hms
    rw [hmt]
    exact hborel
  rw [← hmt, ← hmb]
  rw [← hmt, ← hmb] at hb
  rw [← hmb] at hξ hζ
  constructor
  · intro h f hf_cont hf_supp hf_nonneg
    let fnn : S → ℝ≥0 := fun s => Real.toNNReal (f s)
    have hfnn : IsVagueTestFunction fnn :=
      isVagueTestFunction_toNNReal_of_hasCompactSupport hb hf_cont hf_nonneg hf_supp
    have hX_aem : ∀ i, AEMeasurable (fun ω => ∫ x, f x ∂ξ i ω) P₀ := by
      intro i
      have h1 : AEMeasurable (fun ω => ∫ x, (fnn x : ℝ) ∂ξ i ω) P₀ :=
        aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hfnn
          (hξ i).measurable.aemeasurable
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      exact Real.coe_toNNReal (f s) (hf_nonneg s)
    have hZ_aem : AEMeasurable (fun ω => ∫ x, f x ∂ζ ω) P' := by
      have h1 : AEMeasurable (fun ω => ∫ x, (fnn x : ℝ) ∂ζ ω) P' :=
        aemeasurable_integral_coe_nnreal_of_isVagueTestFunction hfnn
          hζ.measurable.aemeasurable
      refine h1.congr (Eventually.of_forall fun ω => ?_)
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      exact Real.coe_toNNReal (f s) (hf_nonneg s)
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_aem hZ_aem]
    intro F
    exact tendsto_integral_comp_of_tendstoInLawVague hb hξ hζ h hf_cont hf_supp hf_nonneg F
  · intro h
    refine fun F => ?_
    rw [Filter.tendsto_iff_seq_tendsto]
    intro x hx
    have hseq : TendstoVaguelyInDistribution (fun n => ξ (x n)) atTop ζ P₀ P' := by
      intro f hf_cont hf_supp hf_nonneg
      have hf := h f hf_cont hf_supp hf_nonneg
      exact ⟨fun n => hf.forall_aemeasurable (x n), hf.aemeasurable_limit, hf.tendsto.comp hx⟩
    have hseq_law : TendstoInLawVague (fun n => ξ (x n)) atTop ζ (fun _ => P₀) P' :=
      tendstoInLawVague_atTop_of_tendstoVaguelyInDistribution hb (fun n => hξ (x n)) hζ hseq
    simpa [Function.comp_def] using hseq_law F

end Kallenberg.Internal.VagueConvergence
