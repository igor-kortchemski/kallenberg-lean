/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.Characteristics
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `isLevyProcess_of_identDistrib_path`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.CutDiagonal
public import Kallenberg.Internal.LevyProcesses.CutLaw
public import Kallenberg.Internal.LevyProcesses.GaussianRows
public import Kallenberg.Internal.LevyProcesses.PairTransfer
public import Kallenberg.Internal.LevyProcesses.PathBounds
public import Kallenberg.Internal.LevyProcesses.SumLaw
public import Kallenberg.LevyProcesses.LevyItoRepresentation
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Auxiliary results: Glue Gaussian comparisons and add independent components

Uniform coupling, in probability on bounded time intervals, of a sequence of Lévy processes that
converges in distribution at time `1`. The centered small-jump parts are compared with the same
scaled Brownian motions, and the large jumps and the drifts are added on an independent component.

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- A process pulled back by a measure preserving map keeps its law as a random path. -/
private lemma identDistrib_path_comp {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] {P : Measure Ω}
    {Q : Measure Λ} {π : Λ → Ω} {d : ℕ} (hπ : MeasurePreserving π Q P) {U : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hU : ∀ t, Measurable (U t)) :
    IdentDistrib (fun ω t ↦ U t (π ω)) (fun ω t ↦ U t ω) Q P := by
  have hpath : Measurable fun ω t ↦ U t ω := measurable_pi_iff.2 hU
  refine ⟨(hpath.comp hπ.measurable).aemeasurable, hpath.aemeasurable, ?_⟩
  rw [← hπ.map_eq, Measure.map_map hpath hπ.measurable]
  rfl

/-- The centered small-jump parts of the triples `S n` and `T`, cut at radii `r n → 0` such that the
truncated covariances of `S n` converge to the covariance of `T`, can be realized as Lévy processes
on one probability space that are uniformly close in probability on bounded time intervals. -/
private lemma exists_near_small {d : ℕ} (S : ℕ → LevyTriple d) (T : LevyTriple d) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n ∧ r n ≤ 1) (hz : Tendsto r atTop (𝓝 0))
    (hc : Tendsto (fun n ↦ (S n).truncCov (r n)) atTop (𝓝 T.cov)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U V : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ n t, Measurable (U n t)) ∧ (∀ n t, Measurable (V n t)) ∧
        (∀ n, IsLevyProcess (U n) P) ∧ (∀ n, IsLevyProcess (V n) P) ∧
        (∀ n, HasCharacteristics (P.map (U n 1)) (CutLaw.small (S n) (r n))) ∧
        (∀ n, HasCharacteristics (P.map (V n 1)) (CutLaw.small T (r n))) ∧
        (∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ U n t ω) ∧ (∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ V n t ω) ∧
        PathBounds.Near P U V := by
  obtain ⟨σ, hσ⟩ := (Kallenberg.exists_isLevyItoRepresentation T).1
  obtain ⟨Ω₁, _, P₁, U, B, hP₁, hUm, hUL, hUch, hUc, hBm, hBc, hBL, hB1, hUB⟩ :=
    GaussianRows.approx S r hr hz σ (by rw [hσ]; exact hc)
  obtain ⟨Ω₂, _, P₂, V, B', hP₂, hVm, hVL, hVch, hVc, hBm', hBc', hBL', hB1', hVB⟩ :=
    GaussianRows.approx (fun _ ↦ T) r hr hz σ (by rw [hσ]; exact CutLaw.limit T hr hz)
  have hcont : Continuous (Matrix.toEuclideanLin σ) := LinearMap.continuous_of_finiteDimensional _
  have hmap : Measurable fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) ↦ Matrix.toEuclideanLin σ (x t) :=
    measurable_pi_iff.2 fun t ↦ hcont.measurable.comp (measurable_pi_apply t)
  -- the scaled Brownian motions of the two comparisons have the same law
  have hlaw (n : ℕ) : IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin σ (B n t ω))
      (fun ω t ↦ Matrix.toEuclideanLin σ (B' n t ω)) P₁ P₂ :=
    (PairTransfer.law (hBL n) (hBL' n) (measurable_pi_iff.2 (hBm n)).aemeasurable
      (measurable_pi_iff.2 (hBm' n)).aemeasurable ((hB1 n).map_eq.trans (hB1' n).map_eq.symm)).comp hmap
  obtain ⟨Ω, _, P, π, W, hP, hπ, -, hWm, hWc, hWV, hWB⟩ :=
    PairTransfer.exists_near_of_identDistrib (X := fun n t ω ↦ Matrix.toEuclideanLin σ (B n t ω))
      (A := fun n t ω ↦ Matrix.toEuclideanLin σ (B' n t ω)) (Y := V)
      (fun n t ↦ hcont.measurable.comp (hBm n t)) (fun n ω ↦ (hBc n ω).continuous_comp hcont)
      (fun n t ↦ hcont.measurable.comp (hBm' n t)) (fun n ↦ .of_forall fun ω ↦ (hBc' n ω).continuous_comp hcont)
      hVm hVc hlaw hVB
  have hUπ (n : ℕ) := identDistrib_path_comp hπ (hUm n)
  refine ⟨Ω, inferInstance, P, fun n t ω ↦ U n t (π ω), W, hP, fun n t ↦ (hUm n t).comp hπ.measurable, hWm,
    fun n ↦ isLevyProcess_of_identDistrib_path (fun t ↦ (hUm n t).comp hπ.measurable) (hUL n) (hUπ n),
    fun n ↦ isLevyProcess_of_identDistrib_path (hWm n) (hVL n) (hWV n), fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ hπ.quasiMeasurePreserving.ae (hUc n), fun n ↦ .of_forall (hWc n),
    PathBounds.triangle (PathBounds.pull hπ hUB) hWB⟩
  · have h : P.map (fun ω ↦ U n 1 (π ω)) = P₁.map (U n 1) := ((hUπ n).comp (measurable_pi_apply 1)).map_eq
    rw [h]
    exact hUch n
  · have h : P.map (W n 1) = P₂.map (V n 1) := ((hWV n).comp (measurable_pi_apply 1)).map_eq
    rw [h]
    exact hVch n

/-- Let `X, X^0, X^1, …` be Lévy processes in `ℝᵈ`, on any probability spaces, such that
`X^n_1 → X_1` in distribution, where almost surely the paths of `X` are right-continuous with left
limits, and each `X^n` is almost everywhere measurable as a random path. Then, on an extension of
the probability space of `X`, there are processes `W^n` with the laws of the `X^n`, with almost
surely right-continuous paths with left limits, such that `sup_{s ≤ t} |W^n_s - X_s| → 0` in
probability, for every `t`. -/
theorem FullCoupling.exists_tendstoInMeasure_runningSup_of_isLevyProcess {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)}
    {Pn : ∀ n, Measure (Ωn n)} [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXn : ∀ n, IsLevyProcess (Xn n) (Pn n)) (hXnm : ∀ n, AEMeasurable (fun ω t ↦ Xn n t ω) (Pn n))
    (hlim : TendstoInDistribution (fun n ↦ Xn n 1) atTop (X 1) Pn P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 := by
  -- a regular measurable version of `X`
  obtain ⟨Z, hZm, hZc, hZX⟩ := exists_measurable_eq_of_aemeasurable_isCadlag
    (IsLevyProcess.isProbabilityMeasure_and_aemeasurable hX).2 hcadlag
  have hXZ (t : ℝ≥0) : X t =ᵐ[P] Z t := hZX.mono fun ω hω ↦ (hω t).symm
  have hZL : IsLevyProcess Z P := isLevyProcess_of_isVersion hX hXZ
  -- characteristics, cut radii and large jumps
  obtain ⟨T, hT, -⟩ := IsLevyProcess.existsUnique_hasCharacteristics hX
  choose S hS _ using fun n ↦ IsLevyProcess.existsUnique_hasCharacteristics (hXn n)
  have hTZ : HasCharacteristics (P.map (Z 1)) T := by
    rw [← Measure.map_congr (hXZ 1)]
    exact hT
  obtain ⟨r, Λ, _, Q, J, K, hr, hz, hcov, hdrift, hQ, hJm, hKm, hJ, hK, hJK⟩ :=
    CutDiagonal.exists_cut_radii (μ := fun n ↦ ⟨(Pn n).map (Xn n 1), inferInstance⟩) (ν := ⟨P.map (X 1), inferInstance⟩)
      hS hT hlim.tendsto
  obtain ⟨Θ, _, R, U, V, hR, hUm, hVm, hUL, hVL, hUch, hVch, hUc, hVc, hUV⟩ := exists_near_small S T r hr hz hcov
  -- the independent sums
  let Y : ℕ → ℝ≥0 → Θ × Λ → EuclideanSpace ℝ (Fin d) := fun n t p ↦
    U n t p.1 + J n t p.2 + (t : ℝ) • (S n).truncDrift (r n)
  let A : ℕ → ℝ≥0 → Θ × Λ → EuclideanSpace ℝ (Fin d) := fun n t p ↦
    V n t p.1 + K n t p.2 + (t : ℝ) • T.truncDrift (r n)
  have hfst : MeasurePreserving Prod.fst (R.prod Q) R := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd (R.prod Q) Q := measurePreserving_snd
  have hnear : PathBounds.Near (R.prod Q) Y A :=
    PathBounds.add (PathBounds.add (PathBounds.pull hfst hUV) (PathBounds.pull hsnd hJK)) (PathBounds.drift hdrift)
  have hlin (b : EuclideanSpace ℝ (Fin d)) : IsCadlag fun t : ℝ≥0 ↦ (t : ℝ) • b :=
    (NNReal.continuous_coe.smul continuous_const).isCadlag
  have hYm (n : ℕ) (t : ℝ≥0) : Measurable (Y n t) :=
    (((hUm n t).comp measurable_fst).add ((hJm n t).comp measurable_snd)).add_const _
  have hAm (n : ℕ) (t : ℝ≥0) : Measurable (A n t) :=
    (((hVm n t).comp measurable_fst).add ((hKm n t).comp measurable_snd)).add_const _
  have hYc (n : ℕ) : ∀ᵐ p ∂R.prod Q, IsCadlag fun t ↦ Y n t p := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (hUc n), hsnd.quasiMeasurePreserving.ae (hJ n).isCadlag]
      with p h1 h2
    exact (h1.add h2).add (hlin _)
  have hAc (n : ℕ) : ∀ᵐ p ∂R.prod Q, IsCadlag fun t ↦ A n t p := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (hVc n), hsnd.quasiMeasurePreserving.ae (hK n).isCadlag]
      with p h1 h2
    exact (h1.add h2).add (hlin _)
  have hYX (n : ℕ) : IdentDistrib (fun p t ↦ Y n t p) (fun ω t ↦ Xn n t ω) (R.prod Q) (Pn n) :=
    SumLaw.identDistrib_sum (hr n).1 (hr n).2 (hUm n) (hJm n) (hUL n) (hUch n) (hJ n) (hXn n) (hXnm n) (hS n)
  have hAZ (n : ℕ) : IdentDistrib (fun p t ↦ A n t p) (fun ω t ↦ Z t ω) (R.prod Q) P :=
    SumLaw.identDistrib_sum (hr n).1 (hr n).2 (hVm n) (hKm n) (hVL n) (hVch n) (hK n) hZL
      (measurable_pi_iff.2 hZm).aemeasurable hTZ
  -- transfer onto an extension of the space of `X`
  obtain ⟨Ω', m', P', π, W, hP', hπ, hs, -, hWc, hWY, hWZ⟩ :=
    PairTransfer.exists_near_of_identDistrib (X := fun _ ↦ Z) (fun _ ↦ hZm) (fun _ ↦ hZc) hAm hAc hYm hYc (fun n ↦ (hAZ n).symm) hnear
  refine ⟨Ω', m', P', π, W, hP', hπ, hs, fun n ↦ (hWY n).trans (hYX n), fun n ↦ .of_forall (hWc n), fun t ↦ ?_⟩
  refine (hWZ t).congr_left fun n ↦ ?_
  filter_upwards [hπ.quasiMeasurePreserving.ae hZX] with ω hω
  simp only [runningSup, hω]

/-- [kallenberg2021], Theorem 16.14 (Skorohod): let `X, X^0, X^1, …` be Lévy processes in `ℝᵈ`, on
any probability spaces, such that `X^n_1 → X_1` in distribution, where almost surely the paths of
`X` are right-continuous with left limits. Then, on an extension of the probability space of `X`,
there are processes `W^n` with the laws of the `X^n` such that `sup_{s ≤ t} |W^n_s - X_s| → 0` in
probability, for every `t`. The `W^n` can be chosen with paths that are almost surely
right-continuous with left limits. For the law on the product space expressed by `IdentDistrib`,
each `X^n` is assumed almost everywhere measurable as a map into the space of all paths. This
follows, in particular, from almost sure right-continuity of its paths. -/
theorem exists_tendstoInMeasure_runningSup_of_isLevyProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hXn : ∀ n, IsLevyProcess (Xn n) (Pn n)) (hXnm : ∀ n, AEMeasurable (fun ω t ↦ Xn n t ω) (Pn n))
    (hlim : TendstoInDistribution (fun n ↦ Xn n 1) atTop (X 1) Pn P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ n, ∀ᵐ ω ∂P', IsCadlag fun t ↦ W n t ω) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ runningSup (fun s ω ↦ W n s ω - X s (π ω)) t ω) atTop fun _ ↦ 0 :=
  FullCoupling.exists_tendstoInMeasure_runningSup_of_isLevyProcess hX hcadlag hXn hXnm hlim

end Kallenberg.Internal.LevyProcesses
