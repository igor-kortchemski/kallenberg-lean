/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.Internal.StochasticGeometry.AdaptedTests
import Kallenberg.Internal.BrownianCalculus.DensityMartingales
import Kallenberg.Internal.BrownianCalculus.ContinuousVersions
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.Internal.Feller.DynkinFormula

/-! # Auxiliary results: From the uniform derivative to all local tests

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianGenerators`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.DynkinConverse

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- The integral of a bounded continuous function along an adapted, almost surely continuous
`OnePoint S`-valued process is strongly adapted, for a complete filtration. -/
private lemma stronglyAdapted_integral_Ioc_onePoint {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)]
    (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → OnePoint S} (hYad : Adapted 𝓕 Y)
    (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) {G : OnePoint S → ℝ} (hG : Continuous G) :
    StronglyAdapted 𝓕 fun t ω ↦ ∫ r in Set.Ioc 0 t, G (Y r ω) ∂lebesgueNNReal := by
  have hGYad : Adapted 𝓕 (fun t ω ↦ G (Y t ω)) := fun t =>
    hG.measurable.comp (hYad t)
  have hGYc : ∀ᵐ ω ∂P, Continuous fun t ↦ G (Y t ω) :=
    hYc.mono fun ω hω ↦ hG.comp hω
  obtain ⟨V', hV'prog, hV'c, hV'Y⟩ :=
    Kallenberg.Internal.BrownianCalculus.exists_continuous_version_of_adapted_continuous h𝓕 hGYad hGYc
  have hV'int : StronglyAdapted 𝓕 fun t ω ↦ ∫ r in Set.Ioc 0 t, V' r ω ∂lebesgueNNReal := fun t =>
    Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hV'prog t
  have hYY' : Indistinguishable P (fun t ω ↦ ∫ r in Set.Ioc 0 t, V' r ω ∂lebesgueNNReal)
      (fun t ω ↦ ∫ r in Set.Ioc 0 t, G (Y r ω) ∂lebesgueNNReal) := by
    filter_upwards [hV'Y] with ω hω t
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    exact (hω r).symm
  exact Kallenberg.Internal.StochasticCalculus.stronglyAdapted_of_indistinguishable h𝓕 hV'int hYY'

/-- The left Riemann sums of a continuous function on an interval converge to its integral. -/
private lemma tendsto_riemann_sum (φ : ℝ → ℝ) (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ ((b - a) / ((n + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (n + 1), φ (a + (k : ℝ) * ((b - a) / ((n + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ x in a..b, φ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / (2 * (b - a + 1)) := by positivity
  have huc : UniformContinuousOn φ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / (2 * (b - a + 1))) hε'
  obtain ⟨M, hM⟩ := exists_nat_gt ((b - a) / δ)
  let N0 : ℕ := max M 1 + 1
  have hN0pos : 0 < N0 := by omega
  have hN0gt : (b - a) / δ < (N0 : ℝ) := by
    have hMle : (M : ℝ) ≤ (N0 : ℝ) := by
      exact_mod_cast (le_max_left M 1).trans (Nat.le_succ _)
    exact hM.trans_le hMle
  have hN0 : (b - a) / (N0 : ℝ) < δ := by
    rw [div_lt_iff₀ (by exact_mod_cast hN0pos)]
    have := (div_lt_iff₀ hδpos).mp hN0gt
    simpa [mul_comm] using this
  refine ⟨N0, fun n hn ↦ ?_⟩
  have hnpos : 0 < n + 1 := Nat.succ_pos n
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with hNdef
  set h : ℝ := (b - a) / N with hhdef
  have hh0 : 0 ≤ h := div_nonneg (by linarith) (le_of_lt hNpos)
  have hhδ : h < δ := by
    have hle : ((n + 1 : ℕ) : ℝ) ≥ (N0 : ℝ) := by
      exact_mod_cast (by omega : N0 ≤ n + 1)
    have hterm : h ≤ (b - a) / (N0 : ℝ) := by
      rw [hhdef]
      exact div_le_div_of_nonneg_left (by linarith) (by exact_mod_cast hN0pos) hle
    exact hterm.trans_lt hN0
  have hNh : N * h = b - a := by
    rw [hhdef]
    field_simp [ne_of_gt hNpos]
  let ak : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
  have hak0 : ak 0 = a := by simp [ak]
  have hakN : ak (n + 1) = b := by
    simp only [ak, N] at hNh ⊢
    norm_num at hNh ⊢
    linarith
  have haksub : ∀ k : ℕ, ak (k + 1) - ak k = h := by
    intro k
    simp only [ak]
    push_cast
    ring
  have hakmono : ∀ k : ℕ, ak k ≤ ak (k + 1) := by
    intro k
    have := haksub k
    linarith
  have hakmem : ∀ k ≤ n + 1, ak k ∈ Set.Icc a b := by
    intro k hk
    constructor
    · have : (0 : ℝ) ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh0
      simp only [ak]
      linarith
    · have hk' : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hk
      have hmul : (k : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right hk' hh0
      simp only [ak]
      linarith
  have hInt : ∀ k < n + 1, IntervalIntegrable φ volume (ak k) (ak (k + 1)) := fun k _ =>
    hφ.intervalIntegrable _ _
  have hsum_int : ∑ k ∈ Finset.range (n + 1), ∫ x in ak k..ak (k + 1), φ x =
      ∫ x in a..b, φ x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := ak) (n := n + 1) (f := φ)
      (μ := volume) hInt
    simpa only [hak0, hakN] using h
  have hdiff : h * ∑ k ∈ Finset.range (n + 1), φ (ak k) - ∫ x in a..b, φ x =
      ∑ k ∈ Finset.range (n + 1), (h * φ (ak k) - ∫ x in ak k..ak (k + 1), φ x) := by
    rw [← hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ k < n + 1,
      |h * φ (ak k) - ∫ x in ak k..ak (k + 1), φ x| ≤ (ε / (2 * (b - a + 1))) * h := by
    intro k hk
    have hle : ak k ≤ ak (k + 1) := hakmono k
    have hsub : ak (k + 1) - ak k = h := haksub k
    have hIntsub : IntervalIntegrable (fun x ↦ φ x - φ (ak k)) volume (ak k) (ak (k + 1)) :=
      (hφ.sub continuous_const).intervalIntegrable _ _
    have hrewrite : h * φ (ak k) - ∫ x in ak k..ak (k + 1), φ x =
        -(∫ x in ak k..ak (k + 1), (φ x - φ (ak k))) := by
      have h1 : IntervalIntegrable φ volume (ak k) (ak (k + 1)) := hφ.intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun _ : ℝ => φ (ak k)) volume (ak k) (ak (k + 1)) :=
        continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h1 h2]
      simp only [intervalIntegral.integral_const, smul_eq_mul, hsub]
      ring
    rw [hrewrite, abs_neg, ← Real.norm_eq_abs]
    have hbound : ‖∫ x in ak k..ak (k + 1), (φ x - φ (ak k))‖ ≤
        (ε / (2 * (b - a + 1))) * |ak (k + 1) - ak k| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro x hx
      have hxIoc : x ∈ Set.Ioc (ak k) (ak (k + 1)) := by
        simpa only [Set.uIoc_of_le hle] using hx
      have hxk1 : ak k ≤ x := hxIoc.1.le
      have hxk2 : x ≤ ak (k + 1) := hxIoc.2
      have hxIcc : x ∈ Set.Icc a b := by
        refine ⟨(hakmem k ((le_of_lt hk))).1.trans hxk1, hxk2.trans (hakmem (k + 1) (Nat.succ_le_of_lt hk)).2⟩
      have hxdist : dist x (ak k) < δ := by
        have hx1 : 0 ≤ x - ak k := by linarith
        have hx2 : x - ak k ≤ h := by
          have := haksub k
          linarith
        rw [Real.dist_eq, abs_of_nonneg hx1]
        exact hx2.trans_lt hhδ
      have hd := hδ x hxIcc (ak k) (hakmem k ((le_of_lt hk))) hxdist
      simpa [Real.norm_eq_abs, Real.dist_eq] using hd.le
    calc ‖∫ x in ak k..ak (k + 1), (φ x - φ (ak k))‖
        ≤ (ε / (2 * (b - a + 1))) * |ak (k + 1) - ak k| := hbound
      _ = (ε / (2 * (b - a + 1))) * h := by rw [hsub, abs_of_nonneg hh0]
  have htotal : |h * ∑ k ∈ Finset.range (n + 1), φ (ak k) - ∫ x in a..b, φ x| < ε := by
    calc |h * ∑ k ∈ Finset.range (n + 1), φ (ak k) - ∫ x in a..b, φ x|
        = |∑ k ∈ Finset.range (n + 1), (h * φ (ak k) - ∫ x in ak k..ak (k + 1), φ x)| := by
          rw [hdiff]
      _ ≤ ∑ k ∈ Finset.range (n + 1), |h * φ (ak k) - ∫ x in ak k..ak (k + 1), φ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (ε / (2 * (b - a + 1))) * h :=
          Finset.sum_le_sum fun k hk ↦ hterm_bound k (Finset.mem_range.mp hk)
      _ = ((n + 1 : ℕ) : ℝ) * ((ε / (2 * (b - a + 1))) * h) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (ε / (2 * (b - a + 1))) * (N * h) := by
          rw [hNdef]
          ring
      _ = (ε / (2 * (b - a + 1))) * (b - a) := by rw [hNh]
      _ < ε := by
          have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
          have hle : (ε / (2 * (b - a + 1))) * (b - a) ≤
              (ε / (2 * (b - a + 1))) * (b - a + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hε'.le
          have heq : (ε / (2 * (b - a + 1))) * (b - a + 1) = ε / 2 := by
            field_simp [show (2 * (b - a + 1)) ≠ 0 by positivity]
          linarith
  simpa only [Real.dist_eq, ak] using htotal

/-- The left Riemann sums of a continuous function on a `ℝ≥0`-interval converge to its integral
against `lebesgueNNReal`. -/
private lemma tendsto_riemann_sum_NNReal (ψ : ℝ≥0 → ℝ) (hψ : Continuous ψ) {s t : ℝ≥0} (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ ((t - s) / ((n + 1 : ℕ) : ℝ≥0) : ℝ) *
      ∑ k ∈ Finset.range (n + 1),
        ψ (s + (k : ℝ≥0) * ((t - s) / ((n + 1 : ℕ) : ℝ≥0))))
      atTop (𝓝 (∫ r in Set.Ioc s t, ψ r ∂lebesgueNNReal)) := by
  let φ : ℝ → ℝ := fun x ↦ ψ x.toNNReal
  have hφ : Continuous φ := hψ.comp continuous_real_toNNReal
  have hreal := tendsto_riemann_sum φ hφ (NNReal.coe_le_coe.mpr hst)
  have hfun : (fun n : ℕ ↦ ((t - s) / ((n + 1 : ℕ) : ℝ≥0) : ℝ) *
      ∑ k ∈ Finset.range (n + 1),
        ψ (s + (k : ℝ≥0) * ((t - s) / ((n + 1 : ℕ) : ℝ≥0)))) =
      (fun n : ℕ ↦ (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          φ ((s : ℝ) + (k : ℝ) * (((t : ℝ) - (s : ℝ)) / ((n + 1 : ℕ) : ℝ)))) := by
    funext n
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [Nat.cast_add, Nat.cast_one]
    have hcast : ((s : ℝ) + (k : ℝ) * (((t : ℝ) - (s : ℝ)) / ((↑n : ℝ) + 1))) =
        (((s + (k : ℝ≥0) * ((t - s) / ((↑n : ℝ≥0) + 1))) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_sub hst]
      push_cast
      ring
    rw [hcast, Real.toNNReal_coe]
  rw [hfun]
  have hlim : ∫ x in (s : ℝ)..(t : ℝ), φ x = ∫ r in Set.Ioc s t, ψ r ∂lebesgueNNReal :=
    (Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq hst).symm
  rwa [hlim] at hreal

/-- The martingale identity for compactly supported smooth test functions. -/
private lemma compact_martingale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) {κ : Kernel (OnePoint S) (FellerPath S)}
    (hk : IsDiffusionFamily κ)
    (hg : HasSmoothGenerator I κ (DenseJets.op D a c))
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hd : IsDiffusion κ 𝓕 P (fun t ω ↦ (X t ω : OnePoint S)))
    (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    Martingale (fun t ω ↦ f (X t ω) -
      ∫ r in Set.Ioc 0 t, DenseJets.op D a c f (X r ω) ∂lebesgueNNReal) 𝓕 P ∧
      ∀ᵐ ω ∂P, Continuous fun t ↦ f (X t ω) -
        ∫ r in Set.Ioc 0 t, DenseJets.op D a c f (X r ω) ∂lebesgueNNReal := by
  classical
  let Y : ℝ≥0 → Ω → OnePoint S := fun t ω => (X t ω : OnePoint S)
  let F : OnePoint S → ℝ := fun y => y.elim 0 (f : S → ℝ)
  let g : S → ℝ := DenseJets.op D a c f
  let G : OnePoint S → ℝ := fun y => y.elim 0 g
  have hFY : ∀ t ω, F (Y t ω) = f (X t ω) := by
    intro t ω
    simp [F, Y]
  have hGY : ∀ t ω, G (Y t ω) = g (X t ω) := by
    intro t ω
    simp [G, Y]
  have hFcont : Continuous F :=
    CompactOperator.continuous_elim f.contMDiff.continuous hf
  have hGcontS : Continuous g := (CompactOperator.calculus D a c hc f).1.continuous
  have hGcp : HasCompactSupport g := CompactOperator.hasCompactSupport_op D a c hc f hf
  have hGcont : Continuous G := CompactOperator.continuous_elim hGcontS hGcp
  have hFmeas : Measurable F := hFcont.measurable
  have hGmeas : Measurable G := hGcont.measurable
  have hFbdd : ∃ C, ∀ y, |F y| ≤ C := by
    let Fc : C(OnePoint S, ℝ) := ⟨F, hFcont⟩
    exact ⟨‖Fc‖, fun y => by
      simpa [Fc, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm Fc y⟩
  have hGbdd : ∃ C, ∀ y, |G y| ≤ C := by
    let Gc : C(OnePoint S, ℝ) := ⟨G, hGcont⟩
    exact ⟨‖Gc‖, fun y => by
      simpa [Gc, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm Gc y⟩
  have hYad : Adapted 𝓕 Y := hd.adapted
  have hXad : Adapted 𝓕 X := IsManifoldSemimartingale_adapted hX
  have hFXad : Adapted 𝓕 (fun t ω => f (X t ω)) := fun t =>
    f.contMDiff.continuous.measurable.comp (hXad t)
  have hYc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := hd.continuous
  have dynkinConverseMarkovKernel : IsMarkovKernel κ := hk.isMarkovKernel
  let μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S) := fun t => κ.map fun y : FellerPath S => y.1 t
  have htrans : HasTransitionKernels Y 𝓕 (fun s t => μ (t - s)) P := by
    simpa [μ] using Kallenberg.Internal.StochasticGeometry.DeterministicMarkov.transitions hd
  -- Conditional expectation of a future value of `F (Y ·)` given the past.
  have hcond (r h : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 r] A) :
      ∫ ω in A, F (Y (r + h) ω) ∂P =
        ∫ ω in A, ∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (X r ω) ∂P := by
    have hFbdd' := hFbdd
    obtain ⟨C, hC⟩ := hFbdd'
    have hFint : Integrable (fun ω => F (Y (r + h) ω)) P := by
      refine Integrable.of_bound ?_ C (ae_of_all _ fun ω => ?_)
      · exact (hFmeas.comp ((hd.adapted (r + h)).mono (𝓕.le (r + h)) le_rfl)).aestronglyMeasurable
      · simpa [Real.norm_eq_abs] using hC (Y (r + h) ω)
    have hst : r ≤ r + h := le_add_of_nonneg_right h.coe_nonneg
    have hce := Kallenberg.Internal.Feller.condExp_comp_ae_eq (s := r) (t := r + h) htrans hst hFmeas hFbdd
    have hce' : P[fun ω => F (Y (r + h) ω) | 𝓕 r] =ᵐ[P]
        fun ω => ∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (X r ω) := by
      have hce0 : P[fun ω => F (Y (r + h) ω) | 𝓕 r] =ᵐ[P]
          fun ω => ∫ y : OnePoint S, F y ∂(μ (r + h - r)) (Y r ω) := by
        simpa only [Function.comp_def] using hce
      filter_upwards [hce0] with ω hω
      rw [hω, add_tsub_cancel_left]
      rw [Kernel.map_apply κ (Kallenberg.Internal.Feller.measurable_fellerPath_eval h) (Y r ω)]
      rw [integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval h).aemeasurable hFmeas.aestronglyMeasurable]
    calc
      ∫ ω in A, F (Y (r + h) ω) ∂P
          = ∫ ω in A, P[fun ω => F (Y (r + h) ω) | 𝓕 r] ω ∂P :=
              (setIntegral_condExp (s := A) (𝓕.le r) hFint hA).symm
      _ = ∫ ω in A, ∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (X r ω) ∂P := by
              refine setIntegral_congr_ae (𝓕.le r A hA) (hce'.mono fun ω hω _ => hω)
  -- The uniform generator estimate for small positive times.
  have hgen_bound : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ≥0, 0 < h → (h : ℝ) < δ →
      ∀ x : S, |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) -
        (h : ℝ) * g x| ≤ ε * (h : ℝ) := by
    intro ε hε
    have hg_unif : TendstoUniformly
        (fun (t : ℝ≥0) (x : S) => (∫ y : FellerPath S, (y.1 t).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (t : ℝ))
        g (𝓝[>] (0 : ℝ≥0)) := hg f hf
    rw [Metric.tendstoUniformly_iff] at hg_unif
    have hev := hg_unif ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hprop⟩ := hev
    refine ⟨δ, hδ, fun h hhpos hhδ x => ?_⟩
    have hdist : dist (g x) ((∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ)) < ε := by
      refine hprop ?_ hhpos x
      have hval : dist (h : ℝ≥0) (0 : ℝ≥0) = (h : ℝ) := by
        change dist (h : ℝ) (0 : ℝ) = (h : ℝ)
        rw [Real.dist_eq]
        norm_num
      rwa [hval]
    have hA : |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ) - g x| < ε := by
      rw [Real.dist_eq] at hdist
      simpa [abs_sub_comm] using hdist
    have hhposR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hhpos
    have hmul := mul_lt_mul_of_pos_right hA hhposR
    have hEq : ((∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ) - g x) *
        (h : ℝ) =
        (∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) - (h : ℝ) * g x := by
      field_simp [ne_of_gt hhposR]
    have hleft : |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ) - g x| *
        (h : ℝ) =
        |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) - (h : ℝ) * g x| := by
      rw [show |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ) - g x| * (h : ℝ) =
          |(∫ y : FellerPath S, (y.1 h).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) - f x) / (h : ℝ) - g x| * |(h : ℝ)| by
            rw [abs_of_pos hhposR]]
      rw [← abs_mul, hEq]
    rw [hleft] at hmul
    exact hmul.le
  -- A continuous version of the scalar process `G (Y ·)`.
  have hGYad : Adapted 𝓕 (fun t ω => G (Y t ω)) := fun t => hGmeas.comp (hd.adapted t)
  have hGYc : ∀ᵐ ω ∂P, Continuous fun t => G (Y t ω) :=
    hd.continuous.mono fun ω hω => hGcont.comp hω
  obtain ⟨W, hWprog, hWc, hWY⟩ :=
    Kallenberg.Internal.BrownianCalculus.exists_continuous_version_of_adapted_continuous h𝓕 hGYad hGYc
  have hWmeas (r : ℝ≥0) : Measurable (fun ω => W r ω) :=
    ((hWprog.stronglyAdapted r).mono (𝓕.le r)).measurable
  have hGbdd' := hGbdd
  obtain ⟨CG, hCG⟩ := hGbdd'
  have hWbdd : ∀ᵐ ω ∂P, ∀ r : ℝ≥0, |W r ω| ≤ CG := by
    filter_upwards [hWY] with ω hω r
    rw [← hω r]
    exact hCG (Y r ω)
  have hYint_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun r => g (X r ω)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hYc] with ω hω
    intro t
    have hcont : Continuous fun r => g (X r ω) := by
      have heq : (fun r => g (X r ω)) = fun r => G (Y r ω) := funext fun r => (hGY r ω).symm
      rw [heq]
      exact hGcont.comp hω
    have hbdd : ∀ r ∈ Set.Ioc 0 t, ‖g (X r ω)‖ ≤ CG := by
      intro r _
      have : g (X r ω) = G (Y r ω) := (hGY r ω).symm
      rw [this, Real.norm_eq_abs]
      exact hCG (Y r ω)
    have hfin : lebesgueNNReal (Set.Ioc 0 t) ≠ ⊤ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin) (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioc) CG
      (ae_restrict_of_forall_mem measurableSet_Ioc hbdd)
  -- Continuity of `r ↦ ∫_A W_r`, for a fixed measurable set `A`.
  have hFAcont (A : Set Ω) : Continuous fun r : ℝ≥0 => ∫ ω in A, W r ω ∂P := by
    rw [continuous_iff_continuousAt]
    intro r0
    have dynkinConverseRestrictFinite : IsFiniteMeasure (P.restrict A) :=
      isFiniteMeasure_restrict.2 (measure_ne_top P A)
    refine tendsto_integral_filter_of_dominated_convergence (μ := P.restrict A)
      (fun _ : Ω => CG) ?_ ?_ (integrable_const CG) ?_
    · exact Eventually.of_forall fun r => (hWmeas r).aestronglyMeasurable
    · exact Eventually.of_forall fun r => by
        filter_upwards [ae_restrict_of_ae hWbdd] with ω hω
        have : ‖W r ω‖ ≤ CG := by simpa [Real.norm_eq_abs] using hω r
        exact this
    · filter_upwards [ae_restrict_of_ae (ae_of_all P fun ω => (hWc ω).continuousAt (x := r0))] with ω hω
      exact hω
  -- Fubini for the scalar integral.
  have hFAfubini (s t : ℝ≥0) (A : Set Ω) :
      ∫ ω in A, ∫ r in Set.Ioc s t, W r ω ∂lebesgueNNReal ∂P =
        ∫ r in Set.Ioc s t, ∫ ω in A, W r ω ∂P ∂lebesgueNNReal := by
    have dynkinConverseRestrictFinite : IsFiniteMeasure (P.restrict A) :=
      isFiniteMeasure_restrict.2 (measure_ne_top P A)
    have dynkinConverseLebFinite : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc s t)) :=
      isFiniteMeasure_restrict.2 (by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp : lebesgueNNReal (Set.Ioc s t) ≠ ⊤)
    have hjoint : Measurable (Function.uncurry (fun (ω : Ω) (r : ℝ≥0) => W r ω)) := by
      have hcont_r : ∀ ω : Ω, Continuous fun r : ℝ≥0 => W r ω := fun ω => hWc ω
      have hmeas_r : ∀ r : ℝ≥0, Measurable (fun ω : Ω => W r ω) := hWmeas
      have hrev : Measurable (Function.uncurry (fun (r : ℝ≥0) (ω : Ω) => W r ω)) :=
        measurable_uncurry_of_continuous_of_measurable (u := fun (r : ℝ≥0) (ω : Ω) => W r ω)
          hcont_r hmeas_r
      exact hrev.comp measurable_swap
    have hbound_ae : ∀ᵐ p ∂((P.restrict A).prod (lebesgueNNReal.restrict (Set.Ioc s t))),
        ‖W p.2 p.1‖ ≤ CG := by
      have hmeas_prop : MeasurableSet {p : Ω × ℝ≥0 | ‖W p.2 p.1‖ ≤ CG} :=
        measurableSet_le (f := fun p : Ω × ℝ≥0 => ‖W p.2 p.1‖) (g := fun _ => CG)
          hjoint.norm measurable_const
      rw [Measure.ae_prod_iff_ae_ae hmeas_prop]
      filter_upwards [ae_restrict_of_ae hWbdd] with ω hω
      exact ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using hω r
    have hint : Integrable (Function.uncurry (fun (ω : Ω) (r : ℝ≥0) => W r ω))
        ((P.restrict A).prod (lebesgueNNReal.restrict (Set.Ioc s t))) :=
      Integrable.of_bound hjoint.aestronglyMeasurable CG hbound_ae
    exact integral_integral_swap hint

  -- Helpers on a measurable set `A`.
  have hFintOn (A : Set Ω) (hAmeas : MeasurableSet A) (r : ℝ≥0) :
      IntegrableOn (fun ω => F (Y r ω)) A P := by
    obtain ⟨C, hC⟩ := hFbdd
    have dynkinConverseRestrictFinite : IsFiniteMeasure (P.restrict A) :=
      isFiniteMeasure_restrict.2 (measure_ne_top P A)
    exact Integrable.of_bound
      ((hFmeas.comp ((hd.adapted r).mono (𝓕.le r) le_rfl)).aestronglyMeasurable)
      C (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC (Y r ω))
  have hGintOn (A : Set Ω) (hAmeas : MeasurableSet A) (r : ℝ≥0) :
      IntegrableOn (fun ω => G (Y r ω)) A P := by
    obtain ⟨C, hC⟩ := hGbdd
    have dynkinConverseRestrictFinite : IsFiniteMeasure (P.restrict A) :=
      isFiniteMeasure_restrict.2 (measure_ne_top P A)
    exact Integrable.of_bound
      ((hGmeas.comp ((hd.adapted r).mono (𝓕.le r) le_rfl)).aestronglyMeasurable)
      C (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hC (Y r ω))
  have hFXintOn (A : Set Ω) (hAmeas : MeasurableSet A) (r : ℝ≥0) :
      IntegrableOn (fun ω => f (X r ω)) A P := by
    have h := hFintOn A hAmeas r
    refine h.congr ?_
    filter_upwards [ae_restrict_mem hAmeas] with ω _
    exact hFY r ω
  have hGXintOn (A : Set Ω) (hAmeas : MeasurableSet A) (r : ℝ≥0) :
      IntegrableOn (fun ω => g (X r ω)) A P := by
    have h := hGintOn A hAmeas r
    refine h.congr ?_
    filter_upwards [ae_restrict_mem hAmeas] with ω _
    exact hGY r ω
  have hFA_eq (A : Set Ω) (hAmeas : MeasurableSet A) (r : ℝ≥0) :
      (∫ ω in A, W r ω ∂P) = ∫ ω in A, g (X r ω) ∂P := by
    have h1 : (∫ ω in A, W r ω ∂P) = ∫ ω in A, G (Y r ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (hWY.mono fun ω hω => (hω r).symm)] with ω hω
      exact hω
    have h2 : (∫ ω in A, G (Y r ω) ∂P) = ∫ ω in A, g (X r ω) ∂P := by
      refine setIntegral_congr_fun hAmeas fun ω _ => ?_
      exact hGY r ω
    rw [h1, h2]
  -- The set-integral martingale identity for compact test functions.
  have hset_eq (s t : ℝ≥0) (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
      ∫ ω in A, (f (X t ω) - f (X s ω)) ∂P =
        ∫ ω in A, ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal ∂P := by
    have hAmeas : MeasurableSet A := 𝓕.le s A hA
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    let F_A : ℝ≥0 → ℝ := fun r => ∫ ω in A, W r ω ∂P
    have hFA_cont : Continuous F_A := hFAcont A
    have hFA_eq' (r : ℝ≥0) : F_A r = ∫ ω in A, g (X r ω) ∂P := hFA_eq A hAmeas r
    let LHS : ℝ := ∫ ω in A, (f (X t ω) - f (X s ω)) ∂P
    let RHS : ℝ := ∫ ω in A, ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal ∂P
    have hRHS_eq : RHS = ∫ r in Set.Ioc s t, F_A r ∂lebesgueNNReal := by
      have hWg : (∫ ω in A, ∫ r in Set.Ioc s t, W r ω ∂lebesgueNNReal ∂P) =
          ∫ ω in A, ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal ∂P := by
        refine setIntegral_congr_ae hAmeas ?_
        filter_upwards [hWY] with ω hω _
        refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        exact (hω r).symm.trans (hGY r ω)
      calc RHS = ∫ ω in A, ∫ r in Set.Ioc s t, W r ω ∂lebesgueNNReal ∂P := hWg.symm
        _ = ∫ r in Set.Ioc s t, F_A r ∂lebesgueNNReal := hFAfubini s t A
    have hbound_eps : ∀ ε : ℝ, 0 < ε → |LHS - RHS| ≤ ε * ((t : ℝ) - (s : ℝ)) := by
      intro ε hε
      obtain ⟨δ, hδpos, hgen⟩ := hgen_bound ε hε
      have hev_small : ∀ᶠ n : ℕ in atTop,
          (((t - s) / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) < δ := by
        obtain ⟨M, hM⟩ := exists_nat_gt (((t : ℝ) - (s : ℝ)) / δ)
        refine eventually_atTop.2 ⟨M, fun n hn => ?_⟩
        have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hgt : ((t : ℝ) - (s : ℝ)) / δ < ((n + 1 : ℕ) : ℝ) := by
          have hle : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : M ≤ n + 1)
          exact hM.trans_le hle
        norm_num [NNReal.coe_sub hst]
        have hgt' : ((t : ℝ) - (s : ℝ)) / δ < ((n : ℝ) + 1) := by
          simpa [Nat.cast_add, Nat.cast_one] using hgt
        have hNpos' : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
        rw [div_lt_iff₀ hNpos']
        have := (div_lt_iff₀ hδpos).mp hgt'
        simpa [mul_comm] using this
      have hevent_bound : ∀ᶠ n : ℕ in atTop,
          |LHS - (((t - s) / ((n + 1 : ℕ) : ℝ≥0) : ℝ) *
            ∑ k ∈ Finset.range (n + 1),
              F_A (s + (k : ℝ≥0) * ((t - s) / ((n + 1 : ℕ) : ℝ≥0))))|
            ≤ ε * ((t : ℝ) - (s : ℝ)) := by
        filter_upwards [hev_small] with n hsmall
        let N : ℕ := n + 1
        let hNN : ℝ≥0 := (t - s) / (N : ℝ≥0)
        let hR : ℝ := ((t : ℝ) - (s : ℝ)) / (N : ℝ)
        let r : ℕ → ℝ≥0 := fun k => s + (k : ℝ≥0) * hNN
        have hNpos : 0 < N := Nat.succ_pos n
        have hNposNN : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast hNpos
        have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        have hhpos : 0 < hNN := by
          simp only [hNN]
          exact div_pos (tsub_pos_of_lt hst_lt) hNposNN
        have hhh : (hNN : ℝ) < δ := by
          simpa [N, hNN] using hsmall
        have hhR : (hNN : ℝ) = hR := by
          simp only [hNN, hR, N]
          norm_num [NNReal.coe_sub hst]
        have hmulNN : (N : ℝ≥0) * hNN = t - s := by
          simp only [hNN]
          exact mul_div_cancel₀ (t - s) (ne_of_gt hNposNN)
        have hr0 : r 0 = s := by simp [r]
        have hrN : r N = t := by
          simp only [r]
          rw [hmulNN, add_tsub_cancel_of_le hst]
        have hrstep : ∀ k : ℕ, r (k + 1) = r k + hNN := by
          intro k
          simp only [r]
          push_cast
          ring
        have htele_point (ω : Ω) :
            f (X t ω) - f (X s ω) =
              ∑ k ∈ Finset.range N, (f (X (r (k + 1)) ω) - f (X (r k) ω)) := by
          rw [← hrN, ← hr0]
          exact (Finset.sum_range_sub (fun k => f (X (r k) ω)) N).symm
        have htele : LHS =
            ∑ k ∈ Finset.range N, ∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P := by
          calc LHS = ∫ ω in A, ∑ k ∈ Finset.range N, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P := by
                refine setIntegral_congr_fun hAmeas fun ω _ => ?_
                exact htele_point ω
            _ = ∑ k ∈ Finset.range N, ∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P := by
                rw [integral_finsetSum]
                intro k _
                exact ((hFXintOn A hAmeas (r (k + 1))).sub (hFXintOn A hAmeas (r k)))
        have hterm_bound (k : ℕ) (hk : k < N) :
            |∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
              (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P| ≤ ε * (hNN : ℝ) := by
          have hsle : s ≤ r k := by
            simp only [r]
            exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hhpos.le)
          have hA_k : MeasurableSet[𝓕 (r k)] A := (𝓕.mono hsle) A hA
          let H : Ω → ℝ := fun ω => ∫ y : FellerPath S, (y.1 hNN).elim 0 (f : S → ℝ) ∂κ (X (r k) ω)
          have hcond_k : ∫ ω in A, F (Y (r (k + 1)) ω) ∂P = ∫ ω in A, H ω ∂P := by
            have h := hcond (r k) hNN hA_k
            rw [← hrstep k] at h
            exact h
          -- Measurability and boundedness of `H`.
          have hHmeas : Measurable H := by
            have hF0 : Measurable fun y : FellerPath S => (y.1 hNN).elim 0 (f : S → ℝ) :=
              hFcont.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval hNN)
            have hker : StronglyMeasurable fun x : OnePoint S =>
                ∫ y : FellerPath S, (y.1 hNN).elim 0 (f : S → ℝ) ∂κ x :=
              StronglyMeasurable.integral_kernel (κ := κ) hF0.stronglyMeasurable
            have hker' : Measurable fun x : S =>
                ∫ y : FellerPath S, (y.1 hNN).elim 0 (f : S → ℝ) ∂κ (x : OnePoint S) :=
              hker.measurable.comp OnePoint.continuous_coe.measurable
            exact hker'.comp ((hXad (r k)).mono (𝓕.le (r k)) le_rfl)
          obtain ⟨CF, hCF⟩ := hFbdd
          obtain ⟨CG, hCG⟩ := hGbdd
          have hHbound : ∀ ω, |H ω| ≤ ε * (hNN : ℝ) + |CF| + (hNN : ℝ) * |CG| := by
            intro ω
            have hp := hgen hNN hhpos hhh (X (r k) ω)
            have h1 : |f (X (r k) ω)| ≤ CF := by
              have : f (X (r k) ω) = F (Y (r k) ω) := (hFY (r k) ω).symm
              rw [this]
              exact hCF (Y (r k) ω)
            have h2 : |g (X (r k) ω)| ≤ CG := by
              have : g (X (r k) ω) = G (Y (r k) ω) := (hGY (r k) ω).symm
              rw [this]
              exact hCG (Y (r k) ω)
            let a : ℝ := H ω - f (X (r k) ω) - (hNN : ℝ) * g (X (r k) ω)
            let b : ℝ := f (X (r k) ω)
            let c : ℝ := (hNN : ℝ) * g (X (r k) ω)
            have htri : |a + b + c| ≤ |a| + |b| + |c| := by
              have h1' := abs_add_le (a + b) c
              have h2' := abs_add_le a b
              linarith
            have ha : |a| ≤ ε * (hNN : ℝ) := hp
            have hhposR : (0 : ℝ) < (hNN : ℝ) := by exact_mod_cast hhpos
            have hc : |c| ≤ (hNN : ℝ) * CG := by
              rw [show c = (hNN : ℝ) * g (X (r k) ω) from rfl, abs_mul, abs_of_pos hhposR]
              exact mul_le_mul_of_nonneg_left h2 hhpos.le
            calc |H ω| = |a + b + c| := by
                  simp only [a, b, c]
                  ring_nf
              _ ≤ |a| + |b| + |c| := htri
              _ ≤ ε * (hNN : ℝ) + CF + (hNN : ℝ) * CG := by linarith
              _ ≤ ε * (hNN : ℝ) + |CF| + (hNN : ℝ) * |CG| := by
                    have hCFle : CF ≤ |CF| := le_abs_self CF
                    have hCGle : CG ≤ |CG| := le_abs_self CG
                    have hmul : (hNN : ℝ) * CG ≤ (hNN : ℝ) * |CG| :=
                      mul_le_mul_of_nonneg_left hCGle hhpos.le
                    linarith
          have hHint : IntegrableOn H A P := by
            have dynkinConverseRestrictFinite : IsFiniteMeasure (P.restrict A) :=
              isFiniteMeasure_restrict.2 (measure_ne_top P A)
            refine Integrable.of_bound hHmeas.aestronglyMeasurable
              (ε * (hNN : ℝ) + |CF| + (hNN : ℝ) * |CG|) (ae_of_all _ fun ω => ?_)
            simpa [Real.norm_eq_abs] using hHbound ω
          have hF1 : ∫ ω in A, f (X (r (k + 1)) ω) ∂P =
              ∫ ω in A, F (Y (r (k + 1)) ω) ∂P := by
            refine setIntegral_congr_fun hAmeas fun ω _ => ?_
            exact hFY (r (k + 1)) ω
          have hF0 : ∫ ω in A, f (X (r k) ω) ∂P =
              ∫ ω in A, F (Y (r k) ω) ∂P := by
            refine setIntegral_congr_fun hAmeas fun ω _ => ?_
            exact hFY (r k) ω
          have hFX1 : IntegrableOn (fun ω => f (X (r (k + 1)) ω)) A P := hFXintOn A hAmeas _
          have hFX0 : IntegrableOn (fun ω => f (X (r k) ω)) A P := hFXintOn A hAmeas _
          have hHint' : IntegrableOn H A P := hHint
          have hFX0' : IntegrableOn (fun ω => f (X (r k) ω)) A P := hFX0
          have hGX0 : IntegrableOn (fun ω => g (X (r k) ω)) A P := hGXintOn A hAmeas _
          have hdiff_eq :
              ∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
                (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P =
              ∫ ω in A, ((H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)) ∂P := by
            have h1 : ∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P =
                ∫ ω in A, f (X (r (k + 1)) ω) ∂P - ∫ ω in A, f (X (r k) ω) ∂P :=
              integral_sub hFX1 hFX0
            have h4 : ∫ ω in A, ((H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)) ∂P =
                ∫ ω in A, (H ω - f (X (r k) ω)) ∂P -
                  ∫ ω in A, (hNN : ℝ) * g (X (r k) ω) ∂P :=
              integral_sub (hHint.sub hFX0) (hGX0.const_mul (hNN : ℝ))
            have h2 : ∫ ω in A, (H ω - f (X (r k) ω)) ∂P =
                ∫ ω in A, H ω ∂P - ∫ ω in A, f (X (r k) ω) ∂P :=
              integral_sub hHint hFX0
            have h3 : (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P =
                ∫ ω in A, (hNN : ℝ) * g (X (r k) ω) ∂P := (integral_const_mul _ _).symm
            calc
              ∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
                  (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P
                  = (∫ ω in A, f (X (r (k + 1)) ω) ∂P - ∫ ω in A, f (X (r k) ω) ∂P) -
                      (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P := by rw [h1]
              _ = (∫ ω in A, F (Y (r (k + 1)) ω) ∂P - ∫ ω in A, F (Y (r k) ω) ∂P) -
                      (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P := by rw [hF1, hF0]
              _ = (∫ ω in A, H ω ∂P - ∫ ω in A, F (Y (r k) ω) ∂P) -
                      (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P := by rw [hcond_k]
              _ = (∫ ω in A, H ω ∂P - ∫ ω in A, f (X (r k) ω) ∂P) -
                      (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P := by rw [← hF0]
              _ = (∫ ω in A, H ω ∂P - ∫ ω in A, f (X (r k) ω) ∂P) -
                      ∫ ω in A, (hNN : ℝ) * g (X (r k) ω) ∂P := by rw [h3]
              _ = ∫ ω in A, (H ω - f (X (r k) ω)) ∂P -
                      ∫ ω in A, (hNN : ℝ) * g (X (r k) ω) ∂P := by rw [h2]
              _ = ∫ ω in A, ((H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)) ∂P := by
                    rw [h4]
          rw [hdiff_eq]
          have hC : ∀ ω ∈ A, ‖(H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)‖
              ≤ ε * (hNN : ℝ) := by
            intro ω _
            have hp := hgen hNN hhpos hhh (X (r k) ω)
            simpa [Real.norm_eq_abs, H] using hp
          have hnorm := norm_setIntegral_le_of_norm_le_const (μ := P) (s := A)
            (f := fun ω => (H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω))
            (measure_lt_top P A) hC
          have hPle : P.real A ≤ 1 := by
            calc P.real A ≤ P.real Set.univ := measureReal_mono (Set.subset_univ A)
              _ = 1 := by simp [Measure.real]
          calc |∫ ω in A, ((H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)) ∂P|
              = ‖∫ ω in A, ((H ω - f (X (r k) ω)) - (hNN : ℝ) * g (X (r k) ω)) ∂P‖ := by
                  rw [Real.norm_eq_abs]
            _ ≤ (ε * (hNN : ℝ)) * P.real A := hnorm
            _ ≤ (ε * (hNN : ℝ)) * 1 := by
                  exact mul_le_mul_of_nonneg_left hPle (mul_nonneg hε.le hhpos.le)
            _ = ε * (hNN : ℝ) := by rw [mul_one]
        have hdiff_sum : LHS - (hNN : ℝ) * ∑ k ∈ Finset.range N, F_A (r k) =
            ∑ k ∈ Finset.range N, (∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
              (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P) := by
          have hsumFA : ∑ k ∈ Finset.range N, F_A (r k) =
              ∑ k ∈ Finset.range N, ∫ ω in A, g (X (r k) ω) ∂P :=
            Finset.sum_congr rfl fun k _ => hFA_eq' (r k)
          rw [hsumFA, htele, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hboundN : |LHS - (hNN : ℝ) * ∑ k ∈ Finset.range N, F_A (r k)| ≤
            ε * ((t : ℝ) - (s : ℝ)) := by
          rw [hdiff_sum]
          calc |∑ k ∈ Finset.range N, (∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
                (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P)|
              ≤ ∑ k ∈ Finset.range N, |∫ ω in A, (f (X (r (k + 1)) ω) - f (X (r k) ω)) ∂P -
                  (hNN : ℝ) * ∫ ω in A, g (X (r k) ω) ∂P| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range N, ε * (hNN : ℝ) :=
                  Finset.sum_le_sum fun k hk => hterm_bound k (Finset.mem_range.mp hk)
            _ = (N : ℝ) * (ε * (hNN : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ = ε * ((N : ℝ) * (hNN : ℝ)) := by ring
            _ = ε * ((t : ℝ) - (s : ℝ)) := by
                  congr 1
                  rw [hhR]
                  simp only [hR]
                  field_simp [show (N : ℝ) ≠ 0 by exact_mod_cast ne_of_gt hNpos]
        simpa [N, hNN, r, NNReal.coe_sub hst] using hboundN
      have hFA_lim := tendsto_riemann_sum_NNReal F_A hFA_cont hst
      have hlim_abs : Tendsto (fun n : ℕ =>
          |LHS - (((t - s) / ((n + 1 : ℕ) : ℝ≥0) : ℝ) *
            ∑ k ∈ Finset.range (n + 1),
              F_A (s + (k : ℝ≥0) * ((t - s) / ((n + 1 : ℕ) : ℝ≥0))))|)
          atTop (𝓝 |LHS - RHS|) := by
        have hconst : Tendsto (fun _ : ℕ => LHS) atTop (𝓝 LHS) := tendsto_const_nhds
        have hsub := hconst.sub hFA_lim
        have habs := hsub.abs
        rwa [← hRHS_eq] at habs
      exact le_of_tendsto hlim_abs hevent_bound
    have habs_zero : |LHS - RHS| = 0 := by
      apply le_antisymm _ (abs_nonneg _)
      by_contra hnot
      have hpos : 0 < |LHS - RHS| := lt_of_not_ge hnot
      have hts : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
      let ε : ℝ := |LHS - RHS| / (2 * (((t : ℝ) - (s : ℝ)) + 1))
      have hε : 0 < ε := by
        dsimp only [ε]
        exact div_pos hpos (by positivity)
      have hle := hbound_eps ε hε
      have hlt : ε * ((t : ℝ) - (s : ℝ)) < |LHS - RHS| := by
        calc ε * ((t : ℝ) - (s : ℝ)) ≤ ε * (((t : ℝ) - (s : ℝ)) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) hε.le
          _ = |LHS - RHS| / 2 := by
              dsimp only [ε]
              field_simp [show 2 * (((t : ℝ) - (s : ℝ)) + 1) ≠ 0 by positivity]
          _ < |LHS - RHS| := half_lt_self hpos
      linarith
    change LHS = RHS
    exact sub_eq_zero.mp (abs_eq_zero.mp habs_zero)
  -- Martingale property and pathwise continuity.
  let M : ℝ≥0 → Ω → ℝ := fun t ω => f (X t ω) -
    ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal
  have hIntGX_ad : StronglyAdapted 𝓕 fun t ω =>
      ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal := by
    have h := stronglyAdapted_integral_Ioc_onePoint h𝓕 hYad hYc hGcont
    have hfun : (fun t ω => ∫ r in Set.Ioc 0 t, G (Y r ω) ∂lebesgueNNReal) =
        fun t ω => ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal := by
      funext t ω
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      exact hGY r ω
    rw [hfun] at h
    exact h
  have hM_strong : StronglyAdapted 𝓕 M := hFXad.stronglyAdapted.sub hIntGX_ad
  have hM_int (t : ℝ≥0) : Integrable (M t) P := by
    obtain ⟨CF, hCF⟩ := hFbdd
    obtain ⟨CG, hCG⟩ := hGbdd
    have hmen : M t = fun ω => f (X t ω) - ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal := rfl
    have hbdd : ∀ ω, ‖M t ω‖ ≤ |CF| + (t : ℝ) * |CG| := by
      intro ω
      have h1 : |f (X t ω)| ≤ CF := by
        have : f (X t ω) = F (Y t ω) := (hFY t ω).symm
        rw [this]
        exact hCF (Y t ω)
      have hfin : lebesgueNNReal (Set.Ioc 0 t) ≠ ⊤ := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      have hreal : lebesgueNNReal.real (Set.Ioc 0 t) = (t : ℝ) := by
        rw [Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      have hbddg : ∀ r ∈ Set.Ioc 0 t, ‖g (X r ω)‖ ≤ CG := by
        intro r _
        have : g (X r ω) = G (Y r ω) := (hGY r ω).symm
        rw [this, Real.norm_eq_abs]
        exact hCG (Y r ω)
      have h2 : ‖∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal‖ ≤ CG * (t : ℝ) := by
        have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
          (f := fun r => g (X r ω)) (lt_top_iff_ne_top.mpr hfin) hbddg
        rwa [hreal] at h
      calc ‖M t ω‖ = ‖f (X t ω) - ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal‖ := rfl
        _ ≤ ‖f (X t ω)‖ + ‖∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal‖ := norm_sub_le _ _
        _ ≤ |CF| + CG * (t : ℝ) := by
              rw [Real.norm_eq_abs]
              exact add_le_add (le_trans h1 (le_abs_self CF)) h2
        _ ≤ |CF| + (t : ℝ) * |CG| := by
              have hCGle : CG ≤ |CG| := le_abs_self CG
              have ht0 : 0 ≤ (t : ℝ) := t.coe_nonneg
              have : CG * (t : ℝ) ≤ |CG| * (t : ℝ) := mul_le_mul_of_nonneg_right hCGle ht0
              linarith [this]
    exact Integrable.of_bound
      ((hM_strong t).mono (𝓕.le t)).aestronglyMeasurable (|CF| + (t : ℝ) * |CG|)
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hbdd ω)
  have hM_cont : ∀ᵐ ω ∂P, Continuous fun t => M t ω := by
    filter_upwards [hX.continuous, hYint_ae] with ω hXc hYint
    have hfXc : Continuous fun t => f (X t ω) := f.contMDiff.continuous.comp hXc
    have hIc : Continuous fun t => ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal :=
      Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc hYint
    exact hfXc.sub hIc
  have hM_mart : Martingale M 𝓕 P := by
    rw [Kallenberg.Internal.BrownianCalculus.martingale_iff_setIntegral_eq hM_strong hM_int]
    intro s t hst A hA
    have hAmeas : MeasurableSet A := 𝓕.le s A hA
    have hMsub_ae : (fun ω => M t ω - M s ω) =ᵐ[P]
        fun ω => (f (X t ω) - f (X s ω)) -
          ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal := by
      filter_upwards [hYint_ae] with ω hω
      have hint_t : IntegrableOn (fun r => g (X r ω)) (Set.Ioc 0 t) lebesgueNNReal := hω t
      have hint_s : IntegrableOn (fun r => g (X r ω)) (Set.Ioc 0 s) lebesgueNNReal :=
        IntegrableOn.mono_set hint_t (Set.Ioc_subset_Ioc_right hst)
      have hint_st : IntegrableOn (fun r => g (X r ω)) (Set.Ioc s t) lebesgueNNReal :=
        IntegrableOn.mono_set hint_t (s := Set.Ioc s t) (by
          intro r hr
          exact ⟨lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩)
      have hset : Set.Ioc 0 s ∪ Set.Ioc s t = Set.Ioc 0 t := by
        ext r
        simp only [Set.mem_union, Set.mem_Ioc]
        constructor
        · rintro (⟨h0, hrs⟩ | ⟨hrs0, hrs1⟩)
          · exact ⟨h0, hrs.trans hst⟩
          · exact ⟨lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ s) hrs0, hrs1⟩
        · rintro ⟨h0, hle⟩
          by_cases hrs : r ≤ s
          · exact Or.inl ⟨h0, hrs⟩
          · exact Or.inr ⟨lt_of_not_ge hrs, hle⟩
      have hunion : ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal =
          ∫ r in Set.Ioc 0 s, g (X r ω) ∂lebesgueNNReal +
            ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal := by
        rw [← hset]
        exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (a := (0 : ℝ≥0)) (b := s) (c := s) (d := t) le_rfl) measurableSet_Ioc hint_s hint_st
      simp only [M]
      rw [hunion]
      ring
    have hMsub_int : IntegrableOn (fun ω => M t ω - M s ω) A P :=
      (hM_int t).integrableOn.sub (hM_int s).integrableOn
    have hFXdiff_int : IntegrableOn (fun ω => f (X t ω) - f (X s ω)) A P :=
      (hFXintOn A hAmeas t).sub (hFXintOn A hAmeas s)
    have hI_int : IntegrableOn (fun ω => ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal) A P := by
      have htemp := hFXdiff_int.sub hMsub_int
      refine htemp.congr ?_
      filter_upwards [ae_restrict_of_ae hMsub_ae] with ω hω
      show (f (X t ω) - f (X s ω)) - (M t ω - M s ω) =
        ∫ r in Set.Ioc s t, g (X r ω) ∂lebesgueNNReal
      rw [hω]
      ring
    have hdiff_int : ∫ ω in A, M t ω ∂P - ∫ ω in A, M s ω ∂P =
        ∫ ω in A, (M t ω - M s ω) ∂P :=
      (integral_sub (hM_int t).integrableOn (hM_int s).integrableOn).symm
    symm
    refine sub_eq_zero.mp ?_
    rw [hdiff_int, setIntegral_congr_ae hAmeas (hMsub_ae.mono fun ω hω _ => hω)]
    rw [integral_sub hFXdiff_int hI_int, hset_eq s t hst hA, sub_self]
  exact ⟨hM_mart, hM_cont⟩

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.19 (iii) implies (i): if the law of a semimartingale `X` in a
smooth manifold is a diffusion with smooth generator `DenseJets.op D a c` on compactly supported
tests, then `f(X) - ∫ DenseJets.op D a c f(X_t) dt` is a continuous local martingale for every
smooth function `f`. -/
theorem local_test (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) {κ : Kernel (OnePoint S) (FellerPath S)}
    (hk : IsDiffusionFamily κ)
    (hg : HasSmoothGenerator I κ (DenseJets.op D a c))
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hd : IsDiffusion κ 𝓕 P (fun t ω ↦ (X t ω : OnePoint S)))
    (f : C^∞⟮I, S; ℝ⟯) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ f (X t ω) -
      ∫ r in Set.Ioc 0 t, DenseJets.op D a c f (X r ω) ∂lebesgueNNReal := by
  classical
  have dynkinConverseLocallyCompact : LocallyCompactSpace S :=
    Manifold.locallyCompact_of_finiteDimensional I
  have hXad : Adapted 𝓕 X := IsManifoldSemimartingale_adapted hX
  have hXc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := hX.continuous
  have hFXad : Adapted 𝓕 (fun t ω => f (X t ω)) := fun t =>
    f.contMDiff.continuous.measurable.comp (hXad t)
  let g : S → ℝ := DenseJets.op D a c f
  have hg_cont : Continuous g := (CompactOperator.calculus D a c hc f).1.continuous
  have hg_ad : Adapted 𝓕 (fun t ω => g (X t ω)) := fun t =>
    hg_cont.measurable.comp (hXad t)
  have hg_cont_ae : ∀ᵐ ω ∂P, Continuous fun t => g (X t ω) :=
    hXc.mono fun ω hω => hg_cont.comp hω
  obtain ⟨V, hVprog, hVc, hVg⟩ :=
    Kallenberg.Internal.BrownianCalculus.exists_continuous_version_of_adapted_continuous h𝓕 hg_ad hg_cont_ae
  have hIntG_ad : StronglyAdapted 𝓕 fun t ω =>
      ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal := by
    have hVint : StronglyAdapted 𝓕 fun t ω =>
        ∫ r in Set.Ioc 0 t, V r ω ∂lebesgueNNReal := fun t =>
      Kallenberg.Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hVprog t
    have hInd : Indistinguishable P (fun t ω => ∫ r in Set.Ioc 0 t, V r ω ∂lebesgueNNReal)
        (fun t ω => ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal) := by
      filter_upwards [hVg] with ω hω t
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      exact (hω r).symm
    exact Kallenberg.Internal.StochasticCalculus.stronglyAdapted_of_indistinguishable h𝓕 hVint hInd
  let M : ℝ≥0 → Ω → ℝ := fun t ω => f (X t ω) -
    ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal
  have hM_strong : StronglyAdapted 𝓕 M := hFXad.stronglyAdapted.sub hIntG_ad
  obtain ⟨K, τ, hKmono, hKcomp_sub, hτ, hcontain⟩ :=
    CompactStops.exhaust hXad hXc (U := Set.univ) isOpen_univ
      (ae_of_all P fun ω t => Set.mem_univ _)
  have hKcomp : ∀ n, IsCompact (K n) := fun n => (hKcomp_sub n).1
  -- The original scalar integral is almost surely finite on every compact interval.
  have hYint_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun r => g (X r ω)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hcontain, hτ.tendsto_top, hXc] with ω hcontω htop hXcω
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · have htpos : 0 < t := lt_of_le_of_ne t.coe_nonneg (Ne.symm ht0)
      have hev := htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))
      obtain ⟨n, hn⟩ := hev.exists
      have hn' : (t : WithTop ℝ≥0) < τ n ω := hn
      have hτne : τ n ω ≠ 0 := ne_of_gt (lt_trans (by exact_mod_cast htpos) hn')
      have hXin : ∀ s ∈ Set.Ioc 0 t, X s ω ∈ K n := by
        intro s hs
        have hsle : (s : WithTop ℝ≥0) ≤ τ n ω :=
          (WithTop.coe_le_coe.mpr hs.2).trans (le_of_lt hn')
        have hstop : stoppedProcess X (τ n) s ω = X s ω :=
          stoppedProcess_eq_of_le (u := X) hsle
        rw [← hstop]
        exact hcontω n hτne s
      have hcont : ContinuousOn (fun r => g (X r ω)) (Set.Ioc 0 t) :=
        (hg_cont.comp hXcω).continuousOn
      obtain ⟨C, hC⟩ := (hKcomp n).exists_bound_of_continuousOn hg_cont.continuousOn
      let C' : ℝ := max C 0
      have hC' : ∀ x ∈ K n, ‖g x‖ ≤ C' := fun x hx =>
        le_trans (hC x hx) (le_max_left C 0)
      have hfin : lebesgueNNReal (Set.Ioc 0 t) ≠ ⊤ := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        simp
      exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hfin)
        (hcont.aestronglyMeasurable measurableSet_Ioc) C'
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hC' (X s ω) (hXin s hs))
  -- The stopped compact approximations.
  have hstopped_ind (n : ℕ) (F : C^∞⟮I, S; ℝ⟯) (hFcomp : HasCompactSupport (F : S → ℝ))
      (hFeq : ∀ x ∈ K n, (F : S → ℝ) x = f x)
      (hOpeq : ∀ x ∈ K n, DenseJets.op D a c F x = g x) :
      Indistinguishable P
        (fun t ω => stoppedProcess M (τ n) t ω - M 0 ω)
        (fun t ω => stoppedProcess
          (fun t ω => F (X t ω) - ∫ r in Set.Ioc 0 t, DenseJets.op D a c F (X r ω) ∂lebesgueNNReal)
          (τ n) t ω -
          (F (X 0 ω) - ∫ r in Set.Ioc 0 0, DenseJets.op D a c F (X r ω) ∂lebesgueNNReal)) := by
    filter_upwards [hcontain, hXc] with ω hcontω hXcω t
    by_cases hτ0 : τ n ω = 0
    · have hmin0 : min (t : WithTop ℝ≥0) (τ n ω) = 0 := by
        rw [hτ0]
        exact min_eq_right (WithTop.coe_le_coe.mpr (by positivity))
      have hmin : (min (t : WithTop ℝ≥0) (τ n ω)).untopA = 0 := by rw [hmin0]; rfl
      simp only [stoppedProcess, hmin, M]
      ring
    · have hτpos : (0 : WithTop ℝ≥0) < τ n ω := by
        cases h : τ n ω with
        | top => simp
        | coe a =>
            refine WithTop.coe_lt_coe.mpr (pos_iff_ne_zero.mpr fun ha => hτ0 ?_)
            simp [h, ha]
      let m : ℝ≥0 := (min (t : WithTop ℝ≥0) (τ n ω)).untopA
      have hmle : (m : WithTop ℝ≥0) ≤ τ n ω := by
        dsimp only [m]
        cases h : τ n ω with
        | top =>
            rw [Kallenberg.Internal.StochasticCalculus.untopA_min_top]
            exact le_top
        | coe a =>
            rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
            exact WithTop.coe_le_coe.mpr (min_le_right _ _)
      have hXm : X m ω ∈ K n := by
        have hstop : stoppedProcess X (τ n) m ω = X m ω :=
          stoppedProcess_eq_of_le (u := X) hmle
        rw [← hstop]
        exact hcontω n hτ0 m
      have hX0 : X 0 ω ∈ K n := by
        have hstop : stoppedProcess X (τ n) 0 ω = X 0 ω :=
          stoppedProcess_eq_of_le (u := X) hτpos.le
        rw [← hstop]
        exact hcontω n hτ0 0
      have hInteq : ∫ s in Set.Ioc 0 m, g (X s ω) ∂lebesgueNNReal =
          ∫ s in Set.Ioc 0 m, DenseJets.op D a c F (X s ω) ∂lebesgueNNReal := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hsle : (s : WithTop ℝ≥0) ≤ τ n ω := by
          have hsm : s ≤ m := hs.2
          exact (WithTop.coe_le_coe.mpr hsm).trans hmle
        have hXs : X s ω ∈ K n := by
          have hstop : stoppedProcess X (τ n) s ω = X s ω :=
            stoppedProcess_eq_of_le (u := X) hsle
          rw [← hstop]
          exact hcontω n hτ0 s
        exact (hOpeq (X s ω) hXs).symm
      have hMval : M m ω = F (X m ω) -
          ∫ s in Set.Ioc 0 m, DenseJets.op D a c F (X s ω) ∂lebesgueNNReal := by
        simp only [M]
        rw [hFeq (X m ω) hXm, hInteq]
      have hM0 : M 0 ω = F (X 0 ω) -
          ∫ s in Set.Ioc 0 0, DenseJets.op D a c F (X s ω) ∂lebesgueNNReal := by
        simp only [M]
        rw [hFeq (X 0 ω) hX0]
        simp
      have hstopM : stoppedProcess M (τ n) t ω = M m ω := rfl
      have hstopF : stoppedProcess
          (fun t ω => F (X t ω) -
            ∫ r in Set.Ioc 0 t, DenseJets.op D a c F (X r ω) ∂lebesgueNNReal)
          (τ n) t ω =
          F (X m ω) - ∫ s in Set.Ioc 0 m, DenseJets.op D a c F (X s ω) ∂lebesgueNNReal := rfl
      rw [hstopM, hstopF, hMval, hM0]
  -- Each compact approximation is a continuous local martingale after stopping and centering.
  have hstop_mart (n : ℕ) : Martingale (fun t ω => stoppedProcess M (τ n) t ω - M 0 ω) 𝓕 P := by
    obtain ⟨q, hqcp, -, -, hqone⟩ :=
      SmoothCutoff.cutoff I (hKcomp n) isOpen_univ (Set.subset_univ (K n))
    let F : C^∞⟮I, S; ℝ⟯ := q * f
    have hFcomp : HasCompactSupport (F : S → ℝ) := by
      have hm := HasCompactSupport.mul_right (f' := (f : S → ℝ)) hqcp
      simpa [F] using hm
    have hq_at : ∀ x ∈ K n, q x = 1 := fun x hx =>
      (hqone.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have hFeq : ∀ x ∈ K n, (F : S → ℝ) x = f x := fun x hx => by
      simp [F, hq_at x hx]
    have hFevent : ∀ x ∈ K n, (F : S → ℝ) =ᶠ[𝓝 x] (f : S → ℝ) := by
      intro x hx
      filter_upwards [hqone.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [F, hy]
    have hOpeq : ∀ x ∈ K n, DenseJets.op D a c F x = g x := fun x hx =>
      (CompactOperator.calculus D a c hc F).2.2 f x (hFevent x hx)
    have hMn_compact := compact_martingale h𝓕 D a c hc hk hg hX hd F hFcomp
    let M_n : ℝ≥0 → Ω → ℝ := fun t ω => F (X t ω) -
      ∫ r in Set.Ioc 0 t, DenseJets.op D a c F (X r ω) ∂lebesgueNNReal
    have hMn_mart : Martingale M_n 𝓕 P := hMn_compact.1
    have hMn_cont : ∀ᵐ ω ∂P, Continuous fun t => M_n t ω := hMn_compact.2
    have hMn_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => M_n t ω :=
      hMn_cont.mono fun ω hω => hω.isRightContinuous
    have hconst_mart : Martingale (fun t ω => M_n 0 ω) 𝓕 P :=
      martingale_const_fun 𝓕 P (hMn_mart.stronglyAdapted 0) (hMn_mart.integrable 0)
    have hMn_sub : Martingale (fun t ω => M_n t ω - M_n 0 ω) 𝓕 P :=
      hMn_mart.sub hconst_mart
    have hMn_top : Martingale (fun t ω => stoppedProcess M_n (fun _ => ⊤) t ω - M_n 0 ω) 𝓕 P := by
      simpa only [stoppedProcess_const_top] using hMn_sub
    have hMn_stop := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_sub_initial_of_le
      h𝓕 hMn_rc hMn_top (hτ.isStoppingTime n) le_top
    have hMn_stop' : Martingale (fun t ω => stoppedProcess M_n (τ n) t ω - M_n 0 ω) 𝓕 P := by
      simpa only [inf_top_eq] using hMn_stop
    exact Kallenberg.Internal.StochasticCalculus.Martingale.congr_ae h𝓕 hMn_stop'
      fun t => (hstopped_ind n F hFcomp hFeq hOpeq).symm.ae_eq_eval t
  have hLocal : IsLocalMartingale 𝓕 P M := ⟨hM_strong, τ, hτ, hstop_mart⟩
  have hM_cont : ∀ᵐ ω ∂P, Continuous fun t => M t ω := by
    filter_upwards [hXc, hYint_ae] with ω hXcω hYintω
    have hfXc : Continuous fun t => f (X t ω) := f.contMDiff.continuous.comp hXcω
    have hIc : Continuous fun t => ∫ r in Set.Ioc 0 t, g (X r ω) ∂lebesgueNNReal :=
      Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc hYintω
    exact hfXc.sub hIc
  exact ⟨hLocal, hM_cont⟩

end Main

end Kallenberg.Internal.StochasticGeometry.DynkinConverse
