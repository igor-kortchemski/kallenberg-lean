/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Mathlib.MeasureTheory.Function.Piecewise
public import Kallenberg.Internal.StochasticEquations.SolutionPathSpace

/-! # Progressive functionals; Lemma 32.1; the solution relation written with ordinary integrals

Used for the statements of `Kallenberg.StochasticEquations.StochasticEquations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

/-- Two paths that agree on `[0, t]` cannot be separated by a set measurable for
`evalFiltration E t`. -/
private lemma measurableSet_evalFiltration_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {t : ℝ≥0} {x y : C(ℝ≥0, E)} (h : ∀ s ≤ t, x s = y s)
    {A : Set C(ℝ≥0, E)} (hA : MeasurableSet[evalFiltration E t] A) : x ∈ A ↔ y ∈ A := by
  have hsub : evalFiltration E t ≤
      MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ fun s : Set.Iic t ↦ x s) inferInstance := by
    change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance) ≤ _
    refine iSup₂_le fun s hs ↦ ?_
    have hcoord : Measurable fun y : Set.Iic t → E ↦ y ⟨s, hs⟩ := measurable_pi_apply _
    exact MeasurableSpace.comap_le_comap_of_eq_comp (fun y : Set.Iic t → E ↦ y ⟨s, hs⟩) hcoord rfl
  rcases hsub A hA with ⟨B, _, hBA⟩
  have hr : (fun s : Set.Iic t ↦ x s) = (fun s : Set.Iic t ↦ y s) := funext fun s ↦ h s s.2
  rw [← hBA]
  simp only [Set.mem_preimage, hr]

/-- A simple function that is measurable for `evalFiltration E t` takes the same value at two paths
that agree on `[0, t]`. -/
private lemma simpleFunc_eq_of_agree_eval {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] {t : ℝ≥0} {x y : C(ℝ≥0, E)} (h : ∀ s ≤ t, x s = y s)
    (fs : @SimpleFunc (C(ℝ≥0, E)) (evalFiltration E t) F) : fs x = fs y := by
  by_contra hne
  have hx : x ∈ fs ⁻¹' {fs x} := rfl
  have hy : y ∉ fs ⁻¹' {fs x} := fun h' ↦ hne h'.symm
  have hmeas : MeasurableSet[evalFiltration E t] (fs ⁻¹' {fs x}) :=
    @SimpleFunc.measurableSet_fiber (C(ℝ≥0, E)) F (evalFiltration E t) fs (fs x)
  exact hy ((measurableSet_evalFiltration_iff h hmeas).mp hx)

/-- Check of `IsProgressiveFunctional`: the value `g t x` depends only on the path `x` on `[0, t]`.
-/
theorem eq_of_isProgressiveFunctional {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] [T2Space F] {g : ℝ≥0 → C(ℝ≥0, E) → F}
    (hg : IsProgressiveFunctional g) {t : ℝ≥0} {x y : C(ℝ≥0, E)} (h : ∀ s ≤ t, x s = y s) :
    g t x = g t y := by
  have hsm : StronglyMeasurable[evalFiltration E t] (g t) :=
    IsStronglyProgressive.stronglyAdapted hg t
  obtain ⟨fs, hfs⟩ := hsm
  have hsame : ∀ n, fs n x = fs n y := fun n ↦ simpleFunc_eq_of_agree_eval h (fs n)
  have hx : Tendsto (fun n ↦ fs n x) atTop (𝓝 (g t x)) := hfs x
  have hfs_y : Tendsto (fun n ↦ fs n y) atTop (𝓝 (g t y)) := hfs y
  have hy : Tendsto (fun n ↦ fs n x) atTop (𝓝 (g t y)) := by
    have hfun : (fun n ↦ fs n y) = fun n ↦ fs n x := funext fun n ↦ (hsame n).symm
    rwa [hfun] at hfs_y
  exact tendsto_nhds_unique hx hy

/-- Check of `functionalAlong`: for a random continuous path `X` and a progressive functional `g`,
it is the process `g(t, X)`. -/
theorem functionalAlong_eq {Ω E F : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [T2Space F] {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g)
    (X : Ω → C(ℝ≥0, E)) (t : ℝ≥0) (ω : Ω) :
    functionalAlong g (fun t ω ↦ X ω t) t ω = g t (X ω) := by
  unfold functionalAlong
  apply eq_of_isProgressiveFunctional hg
  intro s hs
  have hcont : Continuous fun r : ℝ≥0 ↦ X ω (min r t) :=
    (X ω).continuous.comp (continuous_id.min continuous_const)
  rw [ContinuousMap.ofPath, dite_eq_left hcont]
  simp only [ContinuousMap.coe_mk, min_eq_left hs]

/-- [kallenberg2021], after Lemma 32.1: in the diffusion case the coefficients are automatically
progressive. Measurability is strong measurability; for values in a space of vectors or matrices the
two notions agree. -/
theorem isProgressiveFunctional_stateFunctional {d : ℕ} {F : Type*} [TopologicalSpace F]
    {g : (Fin d → ℝ) → F} (hg : StronglyMeasurable g) :
    IsProgressiveFunctional (stateFunctional g) := by
  intro t
  exact hg.comp_measurable ((measurable_eval_prod (E := Fin d → ℝ) (t := t)))

/-- The map `(s, ω) ↦ (s, X ω)` into the product of the time interval and the path space, measured
for the path filtration, is measurable. -/
private lemma measurable_prodMk_path {Ω E : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {X : Ω → C(ℝ≥0, E)}
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) {t : ℝ≥0} :
    Measurable[Subtype.instMeasurableSpace.prod (𝓕 t),
      Subtype.instMeasurableSpace.prod (evalFiltration E t)]
      (fun p : Set.Iic t × Ω ↦ (p.1, X p.2)) := by
  refine measurable_fst.prodMk ?_
  rw [measurable_iff_comap_le]
  change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x s) inferInstance).comap
      (fun p : Set.Iic t × Ω ↦ X p.2) ≤ _
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun s hs ↦ ?_
  exact Measurable.comap_le (((hX s).mono (𝓕.mono hs) le_rfl).comp measurable_snd)

/-- [kallenberg2021], Lemma 32.1: let `f` be a progressive function on `ℝ₊ × C(ℝ₊, E)`, for the
filtration induced by the evaluations, and `X` a continuous `𝓕`-adapted process. Then the process
`f(t, X)` is `𝓕`-progressive. No completeness of `𝓕` is needed, since `X` is continuous for every
`ω`. The book has `E = ℝ^d`. -/
theorem isStronglyProgressive_comp_of_isProgressiveFunctional {Ω E F : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    {f : ℝ≥0 → C(ℝ≥0, E) → F} (hf : IsProgressiveFunctional f) {X : Ω → C(ℝ≥0, E)}
    (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsStronglyProgressive 𝓕 fun t ω ↦ f t (X ω) := by
  intro t
  exact (hf t).comp_measurable (measurable_prodMk_path hX)

/-- The square of an entry of `σ` is at most the integrand `∑ |σ_ij|² + ∑ |b_i|` of the
integrability condition of an equation. -/
theorem enorm_sq_entry_le_sum {d r : ℕ}
    (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ))
    (i : Fin d) (j : Fin r) :
    ‖σ s x i j‖ₑ ^ 2 ≤
      ∑ i' : Fin d, ∑ j' : Fin r, ‖σ s x i' j'‖ₑ ^ 2 + ∑ i' : Fin d, ‖b s x i'‖ₑ := by
  have h1 : ‖σ s x i j‖ₑ ^ 2 ≤ ∑ j' : Fin r, ‖σ s x i j'‖ₑ ^ 2 :=
    Finset.single_le_sum_of_canonicallyOrdered
      (f := fun j' : Fin r ↦ ‖σ s x i j'‖ₑ ^ 2) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin r, ‖σ s x i j'‖ₑ ^ 2 ≤
      ∑ i' : Fin d, ∑ j' : Fin r, ‖σ s x i' j'‖ₑ ^ 2 :=
    Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i' : Fin d ↦ ∑ j' : Fin r, ‖σ s x i' j'‖ₑ ^ 2) (Finset.mem_univ i)
  exact (h1.trans h2).trans (le_add_right le_rfl)

/-- Finiteness of the combined square integral of `σ` and `b` implies finiteness of the square
integral of each matrix entry. -/
private lemma lintegral_enorm_sq_entry_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d r : ℕ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hInt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞)
    (i : Fin d) (j : Fin r) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖σ s (X ω) i j‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  filter_upwards [hInt] with ω hω
  intro t
  refine lt_of_le_of_lt (lintegral_mono fun s ↦ ?_) (hω t)
  exact enorm_sq_entry_le_sum σ b s (X ω) i j

/-- The constant time `⊤` is predictable, announced by the constant finite times `n`. -/
private lemma isPredictableTime_top {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) : IsPredictableTime 𝓕 P (fun _ ↦ (⊤ : WithTop ℝ≥0)) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (a : ℝ)
    refine ⟨n, fun k hk ↦ ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (le_of_lt hn).trans (Nat.cast_le.mpr hk)
  refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact isStoppingTime_const 𝓕 (n : ℝ≥0)
  · filter_upwards with ω
    intro m n hmn
    simpa using (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hmn) :
      ((m : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0))
  · filter_upwards with ω
    exact WithTop.tendsto_coe_atTop.comp hnat
  · filter_upwards with ω
    intro _ n
    simpa only using WithTop.coe_lt_top (n : ℝ≥0)

/-- If the chosen covariation of a continuous local martingale agrees with the identity path, the
finiteness of a Lebesgue integral gives the finiteness of the corresponding stochastic integrability
condition. -/
private lemma ae_increasingIntegral_lt_top_of_lintegral_lt_top {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (hComp : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hCov : IsCovariation 𝓕 P M M fun t _ ↦ (t : ℝ)) {V : ℝ≥0 → Ω → ℝ}
    (hInt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω < ∞ := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation hComp hM hM).1
  have hind : Indistinguishable P (covariation 𝓕 P M M) fun t _ ↦ (t : ℝ) :=
    isCovariation_unique hComp hM hM hchosen hCov
  filter_upwards [hind, hInt] with ω hω hIntω
  intro t
  have hpath : (fun s ↦ covariation 𝓕 P M M s ω) = fun s : ℝ≥0 ↦ (s : ℝ) := by
    funext s
    exact hω s
  rw [increasingIntegral, hpath, Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal]
  exact hIntω t

/-- For a Brownian coordinate, a progressive matrix entry is a martingale integrand as soon as the
combined square integral of the coefficients is finite. -/
private lemma isMartingaleIntegrand_entry {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hRC : 𝓕.IsRightContinuous) (hComp : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t) (hσ : IsProgressiveFunctional σ)
    (hX : Adapted 𝓕 fun t ω ↦ X ω t)
    (hInt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞)
    (i : Fin d) (j : Fin r) :
    IsMartingaleIntegrand 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) := by
  have : 𝓕.IsRightContinuous := hRC
  constructor
  · have hprog : IsStronglyProgressive 𝓕 fun t ω ↦ σ t (X ω) :=
      isStronglyProgressive_comp_of_isProgressiveFunctional hσ hX
    exact isStronglyProgressive_entry hprog i j
  · have hbrown := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hComp hB
    have hcoord : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ B ω t j) := by
      simpa using hbrown.1 j
    have hCov : IsCovariation 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ B ω t j) fun t _ ↦ (t : ℝ) := by
      simpa using hbrown.2 j j
    have hInt_entry := lintegral_enorm_sq_entry_lt_top hInt i j
    exact ae_increasingIntegral_lt_top_of_lintegral_lt_top hComp hcoord hCov hInt_entry

/-- For progressive coefficients, `S` is an image of `X` for `(σ, b)` on `[0, ⊤)` iff the
coefficient integrals are finite and `S` is given by the stochastic and ordinary integrals. -/
private lemma isSDEImageBefore_top_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hComp : 𝓕.IsCompleteFor P) (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    {X S : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsSDEImageBefore σ b 𝓕 P (fun t ω ↦ B ω t) (fun _ ↦ ⊤) (fun t ω ↦ X ω t)
        (fun t ω ↦ S ω t) ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t,
          (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞) ∧
      ∃ J : Fin d → Fin r → ℝ≥0 → Ω → ℝ,
        (∀ i j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) (J i j)) ∧
          ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
            S ω t i = X ω 0 i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal := by
  constructor
  · intro hImage
    have hInt : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t,
          (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞ := by
      filter_upwards [hImage.lintegral_lt_top] with ω hω
      intro t
      have hωt := hω t (WithTop.coe_lt_top t)
      have hfun : (fun s : ℝ≥0 ↦
          ∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ)
          = fun s : ℝ≥0 ↦
            ∑ i, ∑ j, ‖functionalAlong σ (fun t ω ↦ X ω t) s ω i j‖ₑ ^ 2 +
              ∑ i, ‖functionalAlong b (fun t ω ↦ X ω t) s ω i‖ₑ := by
        funext s
        simp only [functionalAlong_eq hσ X s ω, functionalAlong_eq hb X s ω]
      rw [hfun]
      exact hωt
    rcases hImage.exists_integral with ⟨J, hJsem, hEq⟩
    refine ⟨hInt, J, ?_, ?_⟩
    · intro i j
      let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ B ω t j
      let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ σ t (X ω) i j
      let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦
        functionalAlong σ (fun t ω ↦ X ω t) t ω i j
      have hVeq : V = V' := by
        funext t ω
        exact congrArg (fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j)
          (functionalAlong_eq hσ X t ω).symm
      have hSemBefore : IsSemimartingaleIntegralBefore 𝓕 P (fun _ ↦ ⊤) M V' (J i j) :=
        hJsem i j
      have hSemAfter' : IsSemimartingaleIntegral 𝓕 P M V' (J i j) :=
        (Kallenberg.before_top_iff hComp M (J i j) V' M).2.2.mp hSemBefore
      have hSemAfter : IsSemimartingaleIntegral 𝓕 P M V (J i j) := by
        rwa [← hVeq] at hSemAfter'
      have hMI : IsMartingaleIntegrand 𝓕 P M V :=
        isMartingaleIntegrand_entry inferInstance hComp hB hσ hX hInt i j
      have hMclm : IsContinuousLocalMartingale 𝓕 P M := by
        simpa [M] using
          (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hComp hB).1 j
      exact ((Kallenberg.isSemimartingaleIntegral_special_cases hComp
        (V := V) (Y := J i j)).1 M hMclm hMI).mp hSemAfter
    · filter_upwards [hEq] with ω hω
      intro t i
      have h := hω t (WithTop.coe_lt_top t) i
      have hfun : (fun s : ℝ≥0 ↦ functionalAlong b (fun t ω ↦ X ω t) s ω i)
          = fun s : ℝ≥0 ↦ b s (X ω) i := by
        funext s
        rw [functionalAlong_eq hb X s ω]
      rw [hfun] at h
      simpa using h
  · rintro ⟨hInt, J, hJ, hEq⟩
    refine ⟨hσ, hb, ?_, ?_⟩
    · filter_upwards [hInt] with ω hω
      intro t _
      have hfun : (fun s : ℝ≥0 ↦
          ∑ i, ∑ j, ‖functionalAlong σ (fun t ω ↦ X ω t) s ω i j‖ₑ ^ 2 +
            ∑ i, ‖functionalAlong b (fun t ω ↦ X ω t) s ω i‖ₑ)
          = fun s : ℝ≥0 ↦
            ∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ := by
        funext s
        simp only [functionalAlong_eq hσ X s ω, functionalAlong_eq hb X s ω]
      rw [hfun]
      exact hω t
    · refine ⟨J, ?_, ?_⟩
      · intro i j
        let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ B ω t j
        let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ σ t (X ω) i j
        let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦
          functionalAlong σ (fun t ω ↦ X ω t) t ω i j
        have hVeq : V = V' := by
          funext t ω
          exact congrArg (fun M : Matrix (Fin d) (Fin r) ℝ ↦ M i j)
            (functionalAlong_eq hσ X t ω).symm
        have hJstoch : IsStochasticIntegral 𝓕 P M V (J i j) := hJ i j
        have hMI : IsMartingaleIntegrand 𝓕 P M V := hJstoch.integrand
        have hMclm : IsContinuousLocalMartingale 𝓕 P M := hJstoch.integrator
        have hSem : IsSemimartingaleIntegral 𝓕 P M V (J i j) :=
          ((Kallenberg.isSemimartingaleIntegral_special_cases hComp
            (V := V) (Y := J i j)).1 M hMclm hMI).mpr hJstoch
        have hSem' : IsSemimartingaleIntegral 𝓕 P M V' (J i j) := by
          rwa [hVeq] at hSem
        exact (Kallenberg.before_top_iff hComp M (J i j) V' M).2.2.mpr hSem'
      · filter_upwards [hEq] with ω hω
        intro t _ i
        have h := hω t i
        have hfun : (fun s : ℝ≥0 ↦ functionalAlong b (fun t ω ↦ X ω t) s ω i)
            = fun s : ℝ≥0 ↦ b s (X ω) i := by
          funext s
          rw [functionalAlong_eq hb X s ω]
        rw [hfun]
        simpa using h

/-- Check of `IsSDEImage`: for progressive coefficients, `S` is an image of `X` for `(σ, b)` iff the
coefficient integrals are finite and `S` is given by the stochastic and ordinary integrals. A
right-continuous complete filtration, a Brownian motion `B` and an adapted continuous path `X` are
assumed. -/
theorem isSDEImage_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (hComp : 𝓕.IsCompleteFor P)
    (hB : IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B ω t)
    {X S : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω ↦ X ω t) :
    IsSDEImage σ b 𝓕 P B X S ↔
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t,
          (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞) ∧
      ∃ J : Fin d → Fin r → ℝ≥0 → Ω → ℝ,
        (∀ i j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) (J i j)) ∧
          ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
            S ω t i = X ω 0 i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal := by
  unfold IsSDEImage
  exact isSDEImageBefore_top_iff hσ hb hComp hB hX

/-- Check of `IsSDESolution`: for progressive coefficients, `(X, B)` solves the equation `(σ, b)`
iff `B` is an `𝓕`-Brownian motion for the right-continuous complete filtration `𝓕`, `X` is adapted,
condition (3) holds, and `X^i_t = X^i_0 + ∑_j ∫_0^t σ^i_j(s, X) dB^j_s + ∫_0^t b^i(s, X) ds` at all
times, almost surely, with the integrals of Theorem 18.11. -/
theorem isSDESolution_iff {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ)
    (hb : IsProgressiveFunctional b) {X : Ω → C(ℝ≥0, Fin d → ℝ)} :
    IsSDESolution σ b 𝓕 P B X ↔
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) ∧
        Adapted 𝓕 (fun t ω ↦ X ω t) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          ∫⁻ s in Set.Ioc 0 t,
            (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞) ∧
        ∃ J : Fin d → Fin r → ℝ≥0 → Ω → ℝ,
          (∀ i j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ σ t (X ω) i j) (J i j)) ∧
            ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
              X ω t i = X ω 0 i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal := by
  constructor
  · intro h
    unfold IsSDESolution at h
    have hRC : 𝓕.IsRightContinuous := h.isRightContinuous
    have hComp : 𝓕.IsCompleteFor P := h.isCompleteFor
    have hB : IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) := h.isFiltrationBrownianVec
    have hAd : Adapted 𝓕 (fun t ω ↦ X ω t) := h.adapted
    have : 𝓕.IsRightContinuous := hRC
    obtain ⟨hInt, hJ⟩ := (isSDEImageBefore_top_iff hσ hb hComp hB hAd).mp h.isSDEImageBefore
    exact ⟨hRC, hComp, hB, hAd, hInt, hJ⟩
  · rintro ⟨hRC, hComp, hB, hAd, hInt, hJ⟩
    have : 𝓕.IsRightContinuous := hRC
    have hPred : IsPredictableTime 𝓕 P (fun _ ↦ (⊤ : WithTop ℝ≥0)) :=
      isPredictableTime_top 𝓕 P
    have hpos : ∀ᵐ ω ∂P, 0 < (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) ω := by
      filter_upwards with ω
      exact WithTop.coe_lt_top (0 : ℝ≥0)
    have hcont : ∀ᵐ ω ∂P,
        ContinuousOn (fun t ↦ X ω t) {t | (t : WithTop ℝ≥0) < (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) ω} := by
      filter_upwards with ω
      exact (X ω).continuous.continuousOn
    have hImage : IsSDEImageBefore σ b 𝓕 P (fun t ω ↦ B ω t) (fun _ ↦ ⊤)
        (fun t ω ↦ X ω t) (fun t ω ↦ X ω t) :=
      (isSDEImageBefore_top_iff hσ hb hComp hB hAd).mpr ⟨hInt, hJ⟩
    exact ⟨hRC, hComp, hB, hPred, hpos, hAd, hcont, hImage⟩

end Kallenberg.Internal.StochasticEquations

namespace ContinuousMap

/-- Postcomposition of a progressive functional with a continuous map is progressive. This gives in
particular matrix entries, coordinates, sums, products and `σ σᵀ` of progressive coefficients. -/
theorem IsProgressiveFunctional.apply {E F G : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g) {f : F → G} (hf : Continuous f) :
    IsProgressiveFunctional fun t x ↦ f (g t x) := by
  intro t
  exact hf.comp_stronglyMeasurable (hg t)

/-- A progressive functional on `ℝ₊ × C(ℝ₊, E)` is jointly strongly measurable on the whole product.
-/
theorem IsProgressiveFunctional.stronglyMeasurable_uncurry {E F : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace F]
    {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g) :
    StronglyMeasurable (Function.uncurry g) := by
  classical
  by_cases hF : Nonempty F
  swap
  · have : IsEmpty F := not_nonempty_iff.mp hF
    have : Subsingleton F := ⟨fun a ↦ isEmptyElim a⟩
    exact StronglyMeasurable.of_subsingleton_cod
  have : Nonempty F := hF
  let default : F := Classical.choice hF
  by_cases hE : Nonempty E
  swap
  · have : IsEmpty (C(ℝ≥0, E)) := ⟨fun x ↦ hE ⟨x 0⟩⟩
    have : Subsingleton (ℝ≥0 × C(ℝ≥0, E)) :=
      ⟨fun a ↦ isEmptyElim a.2⟩
    exact StronglyMeasurable.of_subsingleton_dom
  have : Nonempty (C(ℝ≥0, E)) := ⟨ContinuousMap.const ℝ≥0 hE.some⟩
  let timeSet : ℕ → Set ℝ≥0 := fun n ↦ Set.Ico ((n : ℕ) : ℝ≥0) (((n + 1 : ℕ)) : ℝ≥0)
  let s : ℕ → Set (ℝ≥0 × C(ℝ≥0, E)) := fun n ↦ {p | p.1 ∈ timeSet n}
  have hdisj : Pairwise fun i j ↦ Disjoint (s i) (s j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun p hpi hpj ↦ ?_
      have h1 : p.1 < ((i + 1 : ℕ) : ℝ≥0) := hpi.2
      have h2 : ((j : ℕ) : ℝ≥0) ≤ p.1 := hpj.1
      have h3 : ((i + 1 : ℕ) : ℝ≥0) ≤ ((j : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact (not_lt_of_ge (h3.trans h2)) h1
    · refine Set.disjoint_left.mpr fun p hpi hpj ↦ ?_
      have h1 : p.1 < ((j + 1 : ℕ) : ℝ≥0) := hpj.2
      have h2 : ((i : ℕ) : ℝ≥0) ≤ p.1 := hpi.1
      have h3 : ((j + 1 : ℕ) : ℝ≥0) ≤ ((i : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      exact (not_lt_of_ge (h3.trans h2)) h1
  have hnonempty : ∀ n, (s n).Nonempty := by
    intro n
    refine ⟨(((n : ℕ) : ℝ≥0), ContinuousMap.const ℝ≥0 hE.some), ?_⟩
    show ((n : ℕ) : ℝ≥0) ∈ timeSet n
    refine ⟨le_rfl, ?_⟩
    exact_mod_cast Nat.lt_succ_self n
  have hcover : ∀ p : ℝ≥0 × C(ℝ≥0, E), ∃ n : ℕ, p ∈ s n := by
    intro p
    let n : ℕ := Nat.floor (p.1 : ℝ)
    refine ⟨n, ?_⟩
    have h0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2
    have hle : (n : ℝ) ≤ (p.1 : ℝ) := Nat.floor_le h0
    have hlt : (p.1 : ℝ) < (n : ℝ) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (p.1 : ℝ)
    refine ⟨?_, ?_⟩
    · exact_mod_cast hle
    · exact_mod_cast hlt
  let hs : IndexedPartition s := IndexedPartition.mk' s hdisj hnonempty hcover
  have hm : ∀ n, MeasurableSet (s n) := by
    intro n
    have hts : MeasurableSet (timeSet n) := by
      change MeasurableSet (Set.Ico ((n : ℕ) : ℝ≥0) (((n + 1 : ℕ)) : ℝ≥0))
      exact measurableSet_Ico
    exact hts.preimage (measurable_fst : Measurable fun p : ℝ≥0 × C(ℝ≥0, E) ↦ p.1)
  have hfi : ∀ n, StronglyMeasurable (fun x : ℝ≥0 × C(ℝ≥0, E) ↦
      if h : x ∈ s n then Function.uncurry g x else default) := by
    intro n
    have hbound : ∀ p : s n, p.1.1 ∈ Set.Iic (((n + 1 : ℕ)) : ℝ≥0) := by
      intro p
      exact le_of_lt p.2.2
    have hmono :
        (inferInstance : MeasurableSpace (Set.Iic (((n + 1 : ℕ)) : ℝ≥0))).prod
            (evalFiltration E ((n + 1 : ℕ)))
          ≤ (inferInstance : MeasurableSpace (Set.Iic (((n + 1 : ℕ)) : ℝ≥0))).prod
            (inferInstance : MeasurableSpace C(ℝ≥0, E)) := by
      change (inferInstance : MeasurableSpace (Set.Iic (((n + 1 : ℕ)) : ℝ≥0))).comap Prod.fst ⊔
          (evalFiltration E ((n + 1 : ℕ))).comap Prod.snd
        ≤ (inferInstance : MeasurableSpace (Set.Iic (((n + 1 : ℕ)) : ℝ≥0))).comap Prod.fst ⊔
          (inferInstance : MeasurableSpace C(ℝ≥0, E)).comap Prod.snd
      exact sup_le_sup_left
        (MeasurableSpace.comap_mono (Filtration.le (evalFiltration E) ((n + 1 : ℕ)))) _
    have hφ : Measurable (fun p : s n ↦
        ((⟨p.1.1, hbound p⟩ : Set.Iic (((n + 1 : ℕ)) : ℝ≥0)), p.1.2)) := by
      refine Measurable.prodMk ?_ ?_
      · exact (measurable_fst.comp measurable_subtype_coe).subtype_mk (h := hbound)
      · exact measurable_snd.comp measurable_subtype_coe
    let φ : s n → Set.Iic (((n + 1 : ℕ)) : ℝ≥0) × C(ℝ≥0, E) :=
        fun p ↦ ((⟨p.1.1, hbound p⟩ : Set.Iic (((n + 1 : ℕ)) : ℝ≥0)), p.1.2)
    have hrest : StronglyMeasurable ((fun q : Set.Iic (((n + 1 : ℕ)) : ℝ≥0) × C(ℝ≥0, E) ↦
        g q.1 q.2) ∘ φ) :=
      ((hg ((n + 1 : ℕ))).mono hmono).comp_measurable hφ
    refine stronglyMeasurable_of_stronglyMeasurable_union_cover (s n) (s n)ᶜ (hm n) (hm n).compl
      (by simp) ?_ ?_
    · have heq : (fun a : s n ↦
          if h : (a : ℝ≥0 × C(ℝ≥0, E)) ∈ s n then Function.uncurry g a else default)
          = (fun q : Set.Iic (((n + 1 : ℕ)) : ℝ≥0) × C(ℝ≥0, E) ↦ g q.1 q.2) ∘ φ := by
        funext a
        simp only [Function.comp_apply, dite_eq_left a.2, φ]
        rfl
      rw [heq]
      exact hrest
    · have heq : (fun a : ↥((s n)ᶜ) ↦
          if h : (a : ℝ≥0 × C(ℝ≥0, E)) ∈ s n then Function.uncurry g a else default)
          = fun _ : ↥((s n)ᶜ) ↦ default := by
        funext a
        exact dite_eq_right a.2
      rw [heq]
      exact stronglyMeasurable_const
  have hpiece : StronglyMeasurable (hs.piecewise fun i x ↦
      if h : x ∈ s i then Function.uncurry g x else default) :=
    hs.stronglyMeasurable_piecewise hm hfi
  have heq : (hs.piecewise fun i x ↦
      if h : x ∈ s i then Function.uncurry g x else default) = Function.uncurry g := by
    funext x
    have hx : x ∈ s (hs.index x) := hs.mem_index x
    simp only [IndexedPartition.piecewise]
    exact dite_eq_left hx
  rwa [heq] at hpiece

end ContinuousMap
