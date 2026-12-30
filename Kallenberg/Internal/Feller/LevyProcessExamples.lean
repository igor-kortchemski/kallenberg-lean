/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyGeneratorCores
public import Kallenberg.Internal.Feller.LevyGeneratorFormula
public import Kallenberg.Internal.Feller.LevySemigroup
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Auxiliary results: after 17.10: Brownian motion and uniform motion

Lemmas for the proofs of the statements of `Kallenberg.Feller.Levy`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-- A family of random variables that are constant in the sample point is independent. -/
private lemma iIndepFun_of_const {ι Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] (g : ι → β) :
    iIndepFun (fun (i : ι) (_ : Ω) => g i) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _hsets
  by_cases hall : ∀ i ∈ s, g i ∈ sets i
  · have hpre : (⋂ i ∈ s, (fun _ : Ω => g i) ⁻¹' sets i) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      intro i hi
      exact hall i hi
    have hprod : (∏ i ∈ s, P ((fun _ : Ω => g i) ⁻¹' sets i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hset : (fun _ : Ω => g i) ⁻¹' sets i = Set.univ := by
        ext ω
        simp [hall i hi]
      rw [hset, measure_univ]
    rw [hpre, measure_univ, hprod]
  · have hex : ∃ i ∈ s, g i ∉ sets i := by
      by_contra h
      apply hall
      intro i hi
      by_contra hmem
      exact h ⟨i, hi, hmem⟩
    obtain ⟨i0, hi0, hmem⟩ := hex
    have hpre0 : (fun _ : Ω => g i0) ⁻¹' sets i0 = ∅ := by
      ext ω
      simp [hmem]
    have hInter : (⋂ i ∈ s, (fun _ : Ω => g i) ⁻¹' sets i) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have hmemω : ω ∈ (fun _ : Ω => g i0) ⁻¹' sets i0 := Set.mem_iInter₂.mp hω i0 hi0
      rw [hpre0] at hmemω
      exact hmemω
    have hprod : (∏ i ∈ s, P ((fun _ : Ω => g i) ⁻¹' sets i)) = 0 := by
      apply Finset.prod_eq_zero hi0
      rw [hpre0, measure_empty]
    rw [hInter, measure_empty, hprod]

/-- Convergence almost everywhere for a continuous process implies convergence in measure at
every time. -/
private lemma tendstoInMeasure_of_ae_continuous {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hAe : ∀ t, AEMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => X t ω) :
    ∀ t, TendstoInMeasure P X (𝓝 t) (X t) := by
  intro t
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  let F : ℝ≥0 → Ω → ℝ := fun s ω =>
    Set.indicator {ω | ε ≤ dist (X s ω) (X t ω)} (fun _ => (1 : ℝ)) ω
  have hmeas (s : ℝ≥0) : NullMeasurableSet {ω | ε ≤ dist (X s ω) (X t ω)} P := by
    have hd : AEMeasurable (fun ω => dist (X s ω) (X t ω)) P :=
      (hAe s).dist (hAe t)
    exact hd.nullMeasurableSet_preimage measurableSet_Ici
  have hF_eq (s : ℝ≥0) : (∫ ω, F s ω ∂P) =
      P.real {ω | ε ≤ dist (X s ω) (X t ω)} := by
    change (∫ ω, Set.indicator {ω | ε ≤ dist (X s ω) (X t ω)} (fun _ : Ω => (1 : ℝ)) ω ∂P) =
      P.real {ω | ε ≤ dist (X s ω) (X t ω)}
    rw [integral_indicator₀ (f := fun _ : Ω => (1 : ℝ)) (hmeas s), setIntegral_const]
    simp
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) P :=
    Eventually.of_forall fun s =>
      (aemeasurable_const.indicator₀ (hmeas s)).aestronglyMeasurable
  have h_bound : ∀ᶠ s in 𝓝 t, ∀ᵐ ω ∂P, ‖F s ω‖ ≤ (fun _ : Ω => (1 : ℝ)) ω := by
    refine Eventually.of_forall fun s => ae_of_all _ fun ω => ?_
    by_cases h : ε ≤ dist (X s ω) (X t ω)
    · have hF : F s ω = 1 := by simp [F, Set.indicator, h]
      simp [hF]
    · have hF : F s ω = 0 := by simp [F, Set.indicator, h]
      simp [hF]
  have h_lim : ∀ᵐ ω ∂P,
      Tendsto (fun s : ℝ≥0 => F s ω) (𝓝 t) (𝓝 ((fun _ : Ω => (0 : ℝ)) ω)) := by
    filter_upwards [hcont] with ω hω
    have hdist : Tendsto (fun s : ℝ≥0 => dist (X s ω) (X t ω)) (𝓝 t) (𝓝 0) := by
      have hdt := (hω.tendsto t).dist (tendsto_const_nhds (x := X t ω))
      simpa [dist_self] using hdt
    have hev : ∀ᶠ s in 𝓝 t, dist (X s ω) (X t ω) < ε :=
      hdist.eventually (gt_mem_nhds hε)
    exact Tendsto.congr' (by
      filter_upwards [hev] with s hs
      have hnot : ¬ ε ≤ dist (X s ω) (X t ω) := not_le.mpr hs
      simp [F, Set.indicator, hnot]) tendsto_const_nhds
  have h := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := 𝓝 t)
    (F := F) (f := fun _ : Ω => (0 : ℝ)) (bound := fun _ : Ω => (1 : ℝ))
    hF_meas h_bound (integrable_const (1 : ℝ)) h_lim
  simpa [hF_eq, integral_zero] using h

/-- A probability measure has characteristics `T` if it has the same characteristic function as a
measure with characteristics `T`. -/
theorem hasCharacteristics_of_charFun_eq {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {T : LevyTriple d} (hν : HasCharacteristics ν T)
    (hchar : ∀ u, charFun μ u = charFun ν u) : HasCharacteristics μ T := by
  have hνprob : IsProbabilityMeasure ν := by
    obtain ⟨_, _, P₀, _, _, _, hP₀, _, _, _, _, hlaw⟩ := hν
    exact hlaw.isProbabilityMeasure_iff.mp hP₀
  have h : μ = ν := Measure.ext_of_charFun (funext hchar)
  rw [h]
  exact hν

/-- The zero measure is a Lévy measure. -/
private lemma isLevyMeasure_zero {d : ℕ} :
    (0 : Measure (EuclideanSpace ℝ (Fin d))).IsLevyMeasure where
  zero := by simp
  lintegral_lt_top := by simp

/-- The characteristic triple `(1, 0, 0)` of standard Brownian motion. -/
private noncomputable def standardGaussianLevyTriple (d : ℕ) : LevyTriple d where
  cov := 1
  drift := 0
  levy := 0
  posSemidef := Matrix.PosSemidef.one
  isLevyMeasure := isLevyMeasure_zero

/-- The characteristic triple `(0, b, 0)` of uniform motion with velocity `b`. -/
private noncomputable def uniformDriftLevyTriple (d : ℕ)
    (b : EuclideanSpace ℝ (Fin d)) : LevyTriple d where
  cov := 0
  drift := b
  levy := 0
  posSemidef := Matrix.PosSemidef.zero
  isLevyMeasure := isLevyMeasure_zero

/-- A Brownian motion in `ℝᵈ` has increments with law `N(0, h I)`. -/
private lemma hasLaw_sub_of_isBrownianVec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (s h : ℝ≥0) :
    HasLaw (fun ω => B (s + h) ω - B s ω)
      (multivariateGaussian 0 ((h : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hIndep : HasIndepIncrements B P :=
    Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB
  have hZero : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i => (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i
  have hAe (t : ℝ≥0) : AEMeasurable (B t) P :=
    (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t).aemeasurable
  have hXY : (B s) ⟂ᵢ[P] (fun ω => B (s + h) ω - B s ω) :=
    hIndep.indepFun_eval_sub zero_le (le_add_of_nonneg_right zero_le) hZero
  have hChar := hXY.charFun_map_add_eq_mul (hAe s) ((hAe (s + h)).sub (hAe s))
  have hSum : (B s + (B (s + h) - B s)) = B (s + h) := by
    funext ω
    simp
  rw [hSum] at hChar
  have hCharLaw (r : ℝ≥0) : charFun (P.map (B r)) =
      charFun (multivariateGaussian 0 ((r : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    rw [(Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB r).map_eq]
  refine ⟨(hAe (s + h)).sub (hAe s), ?_⟩
  apply Measure.ext_of_charFun
  ext u
  have hEq := congrFun hChar u
  rw [hCharLaw s, hCharLaw (s + h), Pi.mul_apply] at hEq
  rw [Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one s u,
    Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one (s + h) u] at hEq
  have hInc : charFun (P.map (fun ω => B (s + h) ω - B s ω)) u =
      Complex.exp (-((((s + h : ℝ≥0) : ℝ) * ‖u‖ ^ 2 : ℝ) : ℂ) / 2) /
        Complex.exp (-(((s : ℝ) * ‖u‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [eq_div_iff (Complex.exp_ne_zero _), mul_comm]
    exact hEq.symm
  rw [hInc, Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one h u, ← Complex.exp_sub]
  congr 1
  rw [NNReal.coe_add]
  push_cast
  ring

/-- A standard Brownian motion has characteristics `(1, 0, 0)`. -/
private lemma hasCharacteristics_brownian {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) :
    HasCharacteristics (P.map (B 1)) (standardGaussianLevyTriple d) := by
  let T := standardGaussianLevyTriple d
  obtain ⟨ν, hνprob, hνchar⟩ := T.exists_hasCharacteristics
  refine hasCharacteristics_of_charFun_eq (μ := P.map (B 1)) hνchar ?_
  intro u
  have hB1 : HasLaw (B 1)
      (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB 1
  have hcharB : charFun (P.map (B 1)) u =
      Complex.exp (-(((1 : ℝ) * ‖u‖ ^ 2 : ℝ) : ℂ) / 2) := by
    rw [hB1.map_eq]
    exact Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one 1 u
  have hquad : (∑ i : Fin d, ∑ j : Fin d,
      u i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * u j) = ‖u‖ ^ 2 := by
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        u i * (1 : Matrix (Fin d) (Fin d) ℝ) i j * u j) = ∑ i : Fin d, u i * u i := by
      simp [Matrix.one_apply]
    rw [hsum, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcharB, hνchar.charFun_eq u]
  congr 1
  simp [T, standardGaussianLevyTriple, hquad]
  ring

/-- Uniform motion with velocity `b` has characteristics `(0, b, 0)`. -/
private lemma hasCharacteristics_uniform_motion {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (b : EuclideanSpace ℝ (Fin d)) :
    HasCharacteristics (P.map fun _ : Ω => ((1 : ℝ≥0) : ℝ) • b)
      (uniformDriftLevyTriple d b) := by
  let T := uniformDriftLevyTriple d b
  obtain ⟨ν, hνprob, hνchar⟩ := T.exists_hasCharacteristics
  refine hasCharacteristics_of_charFun_eq
    (μ := P.map fun _ : Ω => ((1 : ℝ≥0) : ℝ) • b) hνchar ?_
  intro u
  have hmap : P.map (fun _ : Ω => ((1 : ℝ≥0) : ℝ) • b) = Measure.dirac b := by
    have hfun : (fun _ : Ω => ((1 : ℝ≥0) : ℝ) • b) = fun _ => b := by
      funext ω
      simp
    rw [hfun, Measure.map_const]
    simp
  rw [hmap, charFun_dirac, hνchar.charFun_eq u]
  simp [T, uniformDriftLevyTriple, real_inner_comm]

/-- The Lévy operator of `(1, 0, 0)` is half the Laplacian. -/
private lemma levyOperator_standardGaussian (d : ℕ)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (standardGaussianLevyTriple d).levyOperator f x =
      1 / 2 * Laplacian.laplacian (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  unfold LevyTriple.levyOperator
  rw [show (standardGaussianLevyTriple d).cov = 1 from rfl,
    show (standardGaussianLevyTriple d).drift = 0 from rfl,
    show (standardGaussianLevyTriple d).levy = 0 from rfl]
  have hsum : (∑ i : Fin d, ∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin d) → ℝ) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin d) → ℝ) x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.one_apply]
  rw [hsum, InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := (f : EuclideanSpace ℝ (Fin d) → ℝ)) (v := EuclideanSpace.basisFun (Fin d) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

/-- The Lévy operator of `(0, b, 0)` is differentiation in the direction `b`. -/
private lemma levyOperator_uniformDrift (d : ℕ) (b : EuclideanSpace ℝ (Fin d))
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    (uniformDriftLevyTriple d b).levyOperator f x = inner ℝ b (gradient f x) := by
  unfold LevyTriple.levyOperator
  rw [show (uniformDriftLevyTriple d b).cov = 0 from rfl,
    show (uniformDriftLevyTriple d b).drift = b from rfl,
    show (uniformDriftLevyTriple d b).levy = 0 from rfl]
  simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    integral_zero_measure]
  rw [← inner_gradient_left (𝕜 := ℝ) (f := (f : EuclideanSpace ℝ (Fin d) → ℝ)) (x := x) (y := b),
    real_inner_comm]

/-- A Brownian motion in `ℝᵈ` is a Lévy process. -/
private lemma isLevyProcess_of_isBrownianVec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsLevyProcess B P := by
  have hP : IsProbabilityMeasure P :=
    (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB 0).isProbabilityMeasure
  have hZero : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i => (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i
  have hStat : HasStationaryIncrements B P := by
    intro s t h
    exact (hasLaw_sub_of_isBrownianVec hB s h).identDistrib
      (hasLaw_sub_of_isBrownianVec hB t h)
  have hIndep : HasIndepIncrements B P :=
    Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB
  have hAe : ∀ t, AEMeasurable (B t) P := fun t =>
    (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t).aemeasurable
  have hCont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => B t ω :=
    ((Kallenberg.Internal.Brownian.isBrownianVec_iff (P := P)).mp hB).2.2
  exact ⟨hZero, hStat, hIndep, tendstoInMeasure_of_ae_continuous hAe hCont⟩

/-- Uniform motion with velocity `b` is a Lévy process. -/
private lemma isLevyProcess_uniform_motion {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (b : EuclideanSpace ℝ (Fin d)) :
    IsLevyProcess (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ) • b) P := by
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ => (t : ℝ) • b
  have hzero : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    simp [X]
  have hstat : HasStationaryIncrements X P := by
    intro s t h
    have hconst (r : ℝ≥0) : (fun ω : Ω => X (r + h) ω - X r ω) = fun _ => (h : ℝ) • b := by
      funext ω
      simp only [X]
      rw [NNReal.coe_add, add_smul, add_sub_cancel_left]
    refine ⟨?_, ?_, ?_⟩
    · rw [hconst s]
      exact aemeasurable_const
    · rw [hconst t]
      exact aemeasurable_const
    · rw [hconst s, hconst t]
  have hind : HasIndepIncrements X P := by
    intro n t _ht
    let g : Fin n → EuclideanSpace ℝ (Fin d) := fun i =>
      ((t i.succ : ℝ) - (t i.castSucc : ℝ)) • b
    have hfun : (fun (i : Fin n) (ω : Ω) => X (t i.succ) ω - X (t i.castSucc) ω) =
        fun (i : Fin n) (_ : Ω) => g i := by
      funext i ω
      simp only [X, g]
      rw [sub_smul]
    rw [hfun]
    exact iIndepFun_of_const (P := P) g
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => X t ω :=
    ae_of_all _ fun _ => NNReal.continuous_coe.smul continuous_const
  have hAe : ∀ t, AEMeasurable (X t) P := fun _ => aemeasurable_const
  exact ⟨hzero, hstat, hind, tendstoInMeasure_of_ae_continuous hAe hcont⟩

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}

/-- [kallenberg2021], after Theorem 17.10: a standard Brownian motion `B` in `ℝᵈ` is a Lévy process,
with characteristics `(I, 0, 0)`. The generator of its semigroup is `½ Δ` on the core `C₀^∞`, where
`Δ` is the Laplace operator. -/
theorem generator_brownian {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (hU : ∀ t f x, U t f x = ∫ ω, f (x + B t ω) ∂P) :
    IsLevyProcess B P ∧
      (∃ T : LevyTriple d, T.cov = 1 ∧ T.drift = 0 ∧ T.levy = 0 ∧ HasCharacteristics (P.map (B 1)) T) ∧
      (semigroupGenerator U).HasCore (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) ∧
      ∀ f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)),
        ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x,
          semigroupGenerator U ⟨f, h⟩ x = 1 / 2 * Laplacian.laplacian (f : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  have hP : IsProbabilityMeasure P :=
    (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB 0).isProbabilityMeasure
  have hLevy : IsLevyProcess B P := isLevyProcess_of_isBrownianVec hB
  let T := standardGaussianLevyTriple d
  have hT : HasCharacteristics (P.map (B 1)) T := hasCharacteristics_brownian (d := d) hB
  refine ⟨hLevy, ⟨T, rfl, rfl, rfl, hT⟩, ?_, ?_⟩
  · exact IsLevyProcess_hasCore_smoothSubmodule hLevy hU
  · intro f hf
    obtain ⟨h, hx⟩ := IsLevyProcess_semigroupGenerator_eq_levyOperator hLevy hT hU hf
    refine ⟨h, fun x => ?_⟩
    rw [(hx x).2]
    exact levyOperator_standardGaussian d f x

/-- [kallenberg2021], after Theorem 17.10: the uniform motion `X_t = t b` with velocity `b ∈ ℝᵈ` is
a Lévy process, with characteristics `(0, b, 0)`. The operators `T_t f (x) = f(x + t b)` form a
conservative Feller semigroup, and its generator is `f ↦ ⟨b, ∇f⟩` on the core `C₀^∞`. -/
theorem generator_uniform_motion [IsProbabilityMeasure P] (b : EuclideanSpace ℝ (Fin d)) :
    IsLevyProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) • b) P ∧
      (∃ T : LevyTriple d, T.cov = 0 ∧ T.drift = b ∧ T.levy = 0 ∧
        HasCharacteristics (P.map fun _ ↦ ((1 : ℝ≥0) : ℝ) • b) T) ∧
      ∃ U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ),
        (∀ t f x, U t f x = f (x + (t : ℝ) • b)) ∧ IsFellerSemigroup U ∧ IsConservativeSemigroup U ∧
        (semigroupGenerator U).HasCore (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) ∧
        ∀ f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)),
          ∃ h : f ∈ (semigroupGenerator U).domain, ∀ x, semigroupGenerator U ⟨f, h⟩ x = inner ℝ b (gradient f x) := by
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t _ => (t : ℝ) • b
  have hX : IsLevyProcess X P := isLevyProcess_uniform_motion b
  let T := uniformDriftLevyTriple d b
  have hT : HasCharacteristics (P.map (X 1)) T := hasCharacteristics_uniform_motion b
  obtain ⟨U, hUint, hFeller, hCons⟩ := IsLevyProcess_exists_isFellerSemigroup hX
  refine ⟨hX, ⟨T, rfl, rfl, rfl, ?_⟩, U, ?_, hFeller, hCons, ?_, ?_⟩
  · simpa [X] using hT
  · intro t f x
    rw [hUint t f x]
    simp [X, integral_const, probReal_univ]
  · exact IsLevyProcess_hasCore_smoothSubmodule hX hUint
  · intro f hf
    obtain ⟨h, hx⟩ := IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hUint hf
    refine ⟨h, fun x => ?_⟩
    rw [(hx x).2]
    exact levyOperator_uniformDrift d b f x

end Kallenberg.Internal.Feller
