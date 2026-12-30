/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.FunctionalConvergence.ContinuousPathTightness
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleProblemBounds
public import Kallenberg.Internal.StochasticEquations.SolutionDelayedCoefficients
public import Kallenberg.Internal.StochasticEquations.SolutionTightness
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleLimits

/-! # Weak existence for bounded continuous coefficients

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-- If `g t` is continuous for every `t`, the delayed functionals converge to `g` along converging
paths. -/
private lemma tendsto_delayed_apply {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] [T2Space F]
    {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g)
    (hgc : ∀ t, Continuous (g t)) {ε : ℕ → ℝ≥0} (hε : Tendsto ε atTop (𝓝 0))
    {xn : ℕ → C(ℝ≥0, E)} {x : C(ℝ≥0, E)} (hx : Tendsto xn atTop (𝓝 x)) (s : ℝ≥0) :
    Tendsto (fun n => delayed g (ε n) s (xn n)) atTop (𝓝 (g s x)) := by
  have hs : Tendsto (fun n => s - ε n) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub hε
  have hp : Tendsto (fun n => (s - ε n, xn n)) atTop (𝓝 (s, x)) :=
    hs.prodMk_nhds hx
  have hstop : Tendsto (fun n => stoppedPath (s - ε n) (xn n)) atTop
      (𝓝 (stoppedPath s x)) := continuous_stoppedPath.continuousAt.tendsto.comp hp
  have hlim : Tendsto (fun n => g s (stoppedPath (s - ε n) (xn n))) atTop
      (𝓝 (g s (stoppedPath s x))) := (hgc s).continuousAt.tendsto.comp hstop
  have heq : g s (stoppedPath s x) = g s x := by
    apply eq_of_isProgressiveFunctional hg
    intro u hu
    simp [stoppedPath_apply, min_eq_left hu]
  simpa only [delayed, heq] using hlim

/-- [kallenberg2021], Theorem 32.9 (i) (Skorohod): bounded progressive coefficients which are
continuous in the path variable admit a solution of the martingale problem for every initial law. -/
theorem exists_isLocalMartingaleProblemLaw_of_continuous {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (hσc : ∀ t, Continuous (σ t)) (hbc : ∀ t, Continuous (b t))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    ∃ Q, IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q ∧
      Q.map (fun x ↦ x 0) = μ ∧
      ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
        Martingale (martingaleProblemProcess (fun t x ↦ σ t x * (σ t x).transpose) b f)
          (evalFiltration (Fin d → ℝ)) Q := by
  classical
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  have hK'0 : 0 ≤ K' := le_max_right K 0
  have hσK (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i : Fin d) (j : Fin r) :
      |σ t x i j| ≤ K' := ((hK t x).1 i j).trans (le_max_left K 0)
  have hbK (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i : Fin d) : |b t x i| ≤ K' :=
    ((hK t x).2 i).trans (le_max_left K 0)
  let ε : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hεpos (n : ℕ) : 0 < ε n := by
    simp [ε]
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hreal : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa [ε] using hreal
  obtain ⟨Ω, m, P, 𝓕, B, ξ, hP, hbasic, hξ⟩ := exists_isBasicTriple (r := r) μ
  let _ : IsProbabilityMeasure P := hP
  choose X hXsol hXzero using fun n =>
    exists_isSDESolution_delayed hbasic hσ hb ⟨K, hK⟩ (ε n) (hεpos n)
  let a : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun n t x =>
    delayed σ (ε n) t x * (delayed σ (ε n) t x).transpose
  let bε : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun n => delayed b (ε n)
  let a₀ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun t x =>
    σ t x * (σ t x).transpose
  let Qn : ℕ → Measure C(ℝ≥0, Fin d → ℝ) := fun n => P.map (X n)
  have hXmeas (n : ℕ) : Measurable (X n) := measurable_of_adapted_eval (hXsol n).adapted
  have hQn_prob (n : ℕ) : IsProbabilityMeasure (Qn n) :=
    (Measure.isProbabilityMeasure_map_iff (hXmeas n).aemeasurable).2 hP
  let _ : ∀ n, IsProbabilityMeasure (Qn n) := hQn_prob
  have hσprog (n : ℕ) : IsProgressiveFunctional (delayed σ (ε n)) :=
    isProgressiveFunctional_delayed hσ (ε n)
  have hbprog (n : ℕ) : IsProgressiveFunctional (bε n) := isProgressiveFunctional_delayed hb (ε n)
  have haprog (n : ℕ) : IsProgressiveFunctional (a n) :=
    isProgressiveFunctional_mul_transpose (hσprog n)
  have ha₀prog : IsProgressiveFunctional a₀ := isProgressiveFunctional_mul_transpose hσ
  have hprod_bound (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (i j : Fin d) :
      |a₀ t x i j| ≤ (r : ℝ) * K' ^ 2 := by
    simp only [a₀, Matrix.mul_apply, Matrix.transpose_apply]
    calc
      |∑ k, σ t x i k * σ t x j k| ≤ ∑ k, |σ t x i k * σ t x j k| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |σ t x i k| * |σ t x j k| := by simp only [abs_mul]
      _ ≤ ∑ _k : Fin r, K' * K' := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul (hσK t x i k) (hσK t x j k) (abs_nonneg _) hK'0
      _ = (r : ℝ) * K' ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]
  let L : ℝ := max ((r : ℝ) * K' ^ 2) K'
  have hL0 : 0 ≤ L := (le_max_right _ _).trans' hK'0
  have ha₀bound (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
      (∀ i j, |a₀ t x i j| ≤ L) ∧ ∀ i, |b t x i| ≤ L :=
    ⟨fun i j => (hprod_bound t x i j).trans (le_max_left _ _),
      fun i => (hbK t x i).trans (le_max_right _ _)⟩
  have hanbound (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
      (∀ i j, |a n t x i j| ≤ L) ∧ ∀ i, |bε n t x i| ≤ L := by
    exact ⟨fun i j => (hprod_bound t (stoppedPath (t - ε n) x) i j).trans (le_max_left _ _),
      fun i => (hbK t (stoppedPath (t - ε n) x) i).trans (le_max_right _ _)⟩
  have habdd (n : ℕ) : IsBoundedCoefficients (a n) (bε n) := ⟨L, hanbound n⟩
  have ha₀bdd : IsBoundedCoefficients a₀ b := ⟨L, ha₀bound⟩
  have hLaw (n : ℕ) : IsLocalMartingaleProblemLaw (a n) (bε n) (Qn n) :=
    isLocalMartingaleProblemLaw_map
      (isLocalMartingaleProblemSolution_of_isSDESolution (hσprog n) (hbprog n) (hXsol n))
  have hinit (n : ℕ) : P.map (fun ω => X n ω 0) = μ := by
    calc
      P.map (fun ω => X n ω 0) = P.map ξ := Measure.map_congr (hXzero n)
      _ = μ := hξ
  have hQinit (n : ℕ) : (Qn n).map (fun x => x 0) = μ := by
    change (P.map (X n)).map (fun x => x 0) = μ
    rw [Measure.map_map (measurable_eval 0) (hXmeas n)]
    exact hinit n
  have htight : IsTightMeasureSet (Set.range fun n => (P.map (X n))) := by
    apply isTightMeasureSet_solutions (P := fun _ : ℕ => P) (σ := fun n => delayed σ (ε n))
      (b := bε) (𝓕 := fun _ => 𝓕) (B := fun _ => B) (X := X)
      (fun n => hσprog n) (fun n => hbprog n) hK'0
    · intro n t x
      exact ⟨fun i j => hσK t (stoppedPath (t - ε n) x) i j,
        fun i => hbK t (stoppedPath (t - ε n) x) i⟩
    · exact hXsol
    · simpa [hinit] using (isTightMeasureSet_singleton (μ := μ))
  obtain ⟨φ, hφ, Q, hQ, hconv⟩ :=
    (isRelativelyCompactInDistribution_of_isTightMeasureSet
      (P := fun _ : ℕ => P) (ξ := X) (fun n => (hXmeas n).aemeasurable) htight) id
  let _ : IsProbabilityMeasure Q := hQ
  have hconv' : TendstoInDistribution (fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x) atTop
      (fun x : C(ℝ≥0, Fin d → ℝ) => x) (fun n => Qn (φ n)) Q := by
    refine ⟨fun _ => aemeasurable_id, aemeasurable_id, ?_⟩
    have hmapid (ν : Measure C(ℝ≥0, Fin d → ℝ)) : ν.map (fun x => x) = ν := Measure.map_id
    have hmapid' (ν : Measure C(ℝ≥0, Fin d → ℝ)) : ν.map id = ν := Measure.map_id
    simpa only [Qn, hmapid, hmapid', id_eq] using hconv.tendsto
  have hεφ : Tendsto (fun n => ε (φ n)) atTop (𝓝 0) := hε.comp hφ.tendsto_atTop
  have hMlim : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ t : ℝ≥0,
      ∀ (xn : ℕ → C(ℝ≥0, Fin d → ℝ)) (x : C(ℝ≥0, Fin d → ℝ)),
        Tendsto xn atTop (𝓝 x) →
          Tendsto (fun n => martingaleProblemProcess (a (φ n)) (bε (φ n)) f t (xn n)) atTop
            (𝓝 (martingaleProblemProcess a₀ b f t x)) := by
    intro f hf t xn x hx
    apply tendsto_martingaleProblemProcess (fun n => haprog (φ n))
      (fun n => hbprog (φ n)) hL0 (fun n => hanbound (φ n)) hf hx
    intro s
    have hσlim := tendsto_delayed_apply hσ hσc hεφ hx s
    have hcont : Continuous fun M : Matrix (Fin d) (Fin r) ℝ => M * M.transpose :=
      continuous_id.matrix_mul continuous_id.matrix_transpose
    exact ⟨hcont.continuousAt.tendsto.comp hσlim,
      tendsto_delayed_apply hb hbc hεφ hx s⟩
  have hMbound : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
        |martingaleProblemProcess (a (φ n)) (bε (φ n)) f t x| ≤ C * (1 + (t : ℝ)) ∧
          |martingaleProblemProcess a₀ b f t x| ≤ C * (1 + (t : ℝ)) := by
    intro f hf
    have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
    obtain ⟨F, hF⟩ := f.continuous.bounded_above_of_compact_support hf.2
    obtain ⟨D, hD0, hD⟩ := abs_secondOrderOperator_le_of_bound hf2 hf.2 hL0
    refine ⟨2 * max F 0 + D, by positivity, fun n t x => ⟨?_, ?_⟩⟩
    · exact abs_martingaleProblemProcess_le_of_bound (hanbound (φ n)) hF hD0 hD t x
    · exact abs_martingaleProblemProcess_le_of_bound ha₀bound hF hD0 hD t x
  have hmart : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      Martingale (martingaleProblemProcess a₀ b f) (evalFiltration (Fin d → ℝ)) Q := by
    apply martingale_of_tendsto ha₀prog hb (fun n => haprog (φ n)) (fun n => hbprog (φ n))
      hconv' _ hMlim hMbound
    intro n f hf
    exact (isLocalMartingaleProblemLaw_iff_martingale (haprog (φ n)) (hbprog (φ n))
      (habdd (φ n))).1 (hLaw (φ n)) f hf
  refine ⟨Q, (isLocalMartingaleProblemLaw_iff_martingale ha₀prog hb ha₀bdd).2 hmart, ?_, hmart⟩
  have heval : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x 0 := continuous_eval_const 0
  have hzero := hconv'.continuous_comp heval
  have hconst : TendstoInDistribution (fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x 0) atTop
      (fun y : Fin d → ℝ => y) (fun n => Qn (φ n)) μ := by
    refine ⟨fun n => (heval.measurable.comp_aemeasurable aemeasurable_id), aemeasurable_id, ?_⟩
    have hmapid (ν : Measure (Fin d → ℝ)) : ν.map (fun y => y) = ν := Measure.map_id
    simp only [hQinit, hmapid]
    exact tendsto_const_nhds
  have hmap := tendstoInDistribution_unique
    (fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x 0) hzero hconst
  have hmapid : μ.map (fun y => y) = μ := Measure.map_id
  simpa only [Function.comp_def, id_eq, hmapid] using hmap

end Kallenberg.Internal.StochasticEquations
