/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.CompoundPoissonLaws
public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.RandomWalk.RenewalBasic
public import Kallenberg.Internal.Feller.PseudoPoissonExistence
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Coupling of compound Poisson processes with converging characteristic measures

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.CouplingAndTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- A measurable version of a compound Poisson process, with cadlag paths, is again a compound
Poisson process with the same characteristic measure. -/
private theorem isCompoundPoissonProcess_of_version {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E]
    {X Y : ℝ≥0 → Ω → E} {ν : Measure E} (hX : IsCompoundPoissonProcess X ν P)
    (hXY : IsVersion P X Y)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) : IsCompoundPoissonProcess Y ν P where
  zero := by
    filter_upwards [hX.zero, hXY 0] with ω h0 hω
    rw [← hω, h0]
  hasStationaryIncrements := by
    intro s t h
    have hstat := hX.hasStationaryIncrements s t h
    have hs : (fun ω ↦ Y (s + h) ω - Y s ω) =ᵐ[P]
        (fun ω ↦ X (s + h) ω - X s ω) := ((hXY _).sub (hXY _)).symm
    have ht : (fun ω ↦ Y (t + h) ω - Y t ω) =ᵐ[P]
        (fun ω ↦ X (t + h) ω - X t ω) := ((hXY _).sub (hXY _)).symm
    exact (IdentDistrib.of_ae_eq hstat.aemeasurable_fst hs.symm).symm.trans
      (hstat.trans (IdentDistrib.of_ae_eq hstat.aemeasurable_snd ht.symm))
  hasIndepIncrements := by
    intro n t ht
    exact (hX.hasIndepIncrements n t ht).congr fun i ↦ (hXY _).sub (hXY _)
  tendstoInMeasure := by
    intro t
    exact (hX.tendstoInMeasure t).congr (fun s ↦ hXY s) (hXY t)
  isCadlag := hYcad
  hasLaw_one := hX.hasLaw_one.congr (hXY 1).symm

/-- Integration against a measure is unchanged by removing a singleton on whose complement the
integrand vanishes. -/
private theorem integral_eq_of_restrict_compl_singleton_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    {f : E → ℂ} {ν : Measure E} (hf0 : f 0 = 0) :
    ∫ x, f x ∂(ν.restrict {0}ᶜ) = ∫ x, f x ∂ν := by
  calc
    ∫ x, f x ∂(ν.restrict {0}ᶜ) = ∫ x in {0}ᶜ, f x ∂ν := rfl
    _ = ∫ x, Set.indicator ({0}ᶜ : Set E) f x ∂ν := by
      rw [integral_indicator (measurableSet_singleton (0 : E)).compl]
    _ = ∫ x, f x ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x = 0
      · simp [hx, hf0]
      · simp [hx]

/-- Removing the atom at the origin from a finite characteristic measure does not change its
compound Poisson law. -/
private theorem compoundPoisson_restrict_compl_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsFiniteMeasure ν] :
    (ν.restrict {0}ᶜ).compoundPoisson = ν.compoundPoisson := by
  let _ : IsFiniteMeasure (ν.restrict {0}ᶜ) := inferInstance
  let _ : IsProbabilityMeasure (ν.restrict {0}ᶜ).compoundPoisson :=
    Kallenberg.Internal.InfinitelyDivisible.isProbabilityMeasure_compoundPoisson _
  let _ : IsProbabilityMeasure ν.compoundPoisson :=
    Kallenberg.Internal.InfinitelyDivisible.isProbabilityMeasure_compoundPoisson _
  apply Measure.ext_of_charFun
  funext u
  rw [Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson,
    Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson]
  congr 1
  exact integral_eq_of_restrict_compl_singleton_zero (by simp)

/-- Adding mass at the origin to a finite characteristic measure does not change its compound
Poisson law. -/
private theorem compoundPoisson_add_dirac_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] (ν : Measure E) [IsFiniteMeasure ν] (a : ℝ≥0) :
    (ν + a • Measure.dirac 0).compoundPoisson = ν.compoundPoisson := by
  rw [← compoundPoisson_restrict_compl_zero ν,
    ← compoundPoisson_restrict_compl_zero (ν + a • Measure.dirac 0)]
  congr 1
  ext B hB
  simp [Measure.restrict_apply hB]

/-- The map sending a point to the law of a translation by that point is measurable. -/
private theorem measurable_map_add_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (μ : Measure E) [SFinite μ] :
    Measurable fun x : E ↦ μ.map fun y : E ↦ y + x := by
  let κ : Kernel E E := ((Kernel.const E μ) ×ₖ Kernel.id).map
    (fun p : E × E ↦ p.1 + p.2)
  convert κ.measurable using 1
  funext x
  change μ.map (fun y : E ↦ y + x) =
    (((Kernel.const E μ) ×ₖ Kernel.id).map (fun p : E × E ↦ p.1 + p.2)) x
  rw [Kernel.map_apply ((Kernel.const E μ) ×ₖ Kernel.id)
    (f := fun p : E × E ↦ p.1 + p.2)
    (measurable_add.comp (measurable_fst.prodMk measurable_snd)) x]
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac]
  have hg : Measurable fun y : E ↦ (y, x) := measurable_id.prodMk measurable_const
  have hmap := Measure.map_map (μ := μ) (g := fun p : E × E ↦ p.1 + p.2)
    (f := fun y : E ↦ (y, x))
    (measurable_add.comp (measurable_fst.prodMk measurable_snd)) hg
  rw [hmap]
  rfl

/-- Independent random variables on the first factor of a product probability space. -/
private theorem iIndepFun_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω₁ → β i}
    (hX : iIndepFun X μ₁) (hmeas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ X i ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have h1 : (μ₁.prod μ₂).map (fun ω : Ω₁ × Ω₂ ↦ fun i ↦ X i ω.1) =
      μ₁.map (fun x i ↦ X i x) := by
    rw [show (fun ω : Ω₁ × Ω₂ ↦ fun i ↦ X i ω.1) =
      (fun x i ↦ X i x) ∘ Prod.fst from rfl]
    rw [← Measure.map_map (measurable_pi_iff.2 hmeas) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [h1, (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hX]
  congr 1
  funext i
  rw [show (fun ω : Ω₁ × Ω₂ ↦ X i ω.1) = X i ∘ Prod.fst from rfl]
  rw [← Measure.map_map (hmeas i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- A measurable pure-jump counting process with the law of a Poisson counting process is itself a
Poisson counting process. -/
private theorem isPoissonCounting_of_identDistrib {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {N : ℝ≥0 → Ω → ℕ} {N' : ℝ≥0 → Ω' → ℕ} {c : ℝ≥0}
    (hN : ∀ t, Measurable (N t))
    (h : IdentDistrib (fun ω t ↦ N t ω) (fun ω t ↦ N' t ω) P P')
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ N t ω)
    (hN' : IsPoissonCounting N' c P') : IsPoissonCounting N c P where
  measurable := hN
  zero_ae := by
    have h0 := h.comp (measurable_pi_apply (0 : ℝ≥0))
    exact h0.symm.ae_snd (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0) hN'.zero_ae
  monotone_ae := hmono
  pureJump_ae := hj
  hasLaw_increment s u := by
    have hg : Measurable fun x : ℝ≥0 → ℕ ↦ x (s + u) - x s :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (h.comp hg).symm.hasLaw (hN'.hasLaw_increment s u)
  hasIndepIncrements n t ht := by
    have hind := hN'.hasIndepIncrements n t ht
    let g : (ℝ≥0 → ℕ) → Fin n → ℕ := fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN'.measurable (t i.succ)).sub (hN'.measurable (t i.castSucc))).aemeasurable).1 hind
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN (t i.succ)).sub (hN (t i.castSucc))).aemeasurable).2 ?_
    refine (h.comp hg).map_eq.trans (h1.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm

/-- The partial sums of independent identically distributed marks, evaluated at an independent
Poisson counting process, form a compound Poisson process in the sense of Chapter 13. -/
private theorem isCompoundPoisson_partialSums {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : ℕ → Ω → E} {N : ℝ≥0 → Ω → ℕ} {q : Measure E} [IsProbabilityMeasure q] {C : ℝ≥0}
    (hVm : ∀ j, Measurable (V j)) (hVind : iIndepFun V P)
    (hVlaw : ∀ j, HasLaw (V j) q P) (hN : IsPoissonCounting N C P) (hC : 0 < C)
    (hVN : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ N t ω) P) :
    IsCompoundPoisson (fun t ω ↦ ∑ j ∈ Finset.range (N t ω), V j ω)
      (fun k ω ↦ ∑ j ∈ Finset.range k, V j ω) N q C P := by
  let Y : ℕ → Ω → E := fun k ω ↦ ∑ j ∈ Finset.range k, V j ω
  have hYm : ∀ k, Measurable (Y k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ hVm j
  let κ : Kernel E E := ⟨fun x ↦ q.map fun y : E ↦ y + x, measurable_map_add_const q⟩
  have hκ : ∀ x, κ x = q.map fun y : E ↦ y + x := fun _ ↦ rfl
  let _ : IsMarkovKernel κ := ⟨fun x ↦ by rw [hκ]; infer_instance⟩
  have hY0 : HasLaw (Y 0) (Measure.dirac 0) P := by
    refine ⟨(hYm 0).aemeasurable, ?_⟩
    simp [Y]
  have hstart : IndepFun (Y 0) (fun ω j ↦ V j ω) P := by
    simpa [Y] using indepFun_const_left (0 : E) (fun ω j ↦ V j ω)
  have hrw : IsRandomWalkFrom Y q (Measure.dirac 0) P := by
    refine (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum).2
      ⟨hY0, V, hVind, hVlaw, hstart, ?_⟩
    exact Eventually.of_forall fun ω k ↦ by simp [Y]
  have hchain := (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_hasTransitionKernels hYm hκ).1 hrw
  let φ : (ℕ → E) → (ℕ → E) := fun v k ↦ ∑ j ∈ Finset.range k, v j
  have hφ : Measurable φ := measurable_pi_iff.2 fun k ↦
    Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j
  have hYN : IndepFun (fun ω k ↦ Y k ω) (fun ω t ↦ N t ω) P := by
    simpa [φ, Y, Function.comp_def] using hVN.comp hφ measurable_id
  refine ⟨κ, hκ, ?_⟩
  exact
    { isMarkovKernel := inferInstance
      measurable_chain := hYm
      chain := hchain.2
      rate_pos := hC
      isPoissonCounting := hN
      indepFun := hYN
      ae_eq := Eventually.of_forall fun _ _ ↦ rfl }

/-- The norm of a difference of partial sums is bounded by the sum of the norms of the mark
differences. -/
private theorem enorm_partialSum_sub_le {E : Type*} [NormedAddCommGroup E]
    (V W : ℕ → E) (k : ℕ) :
    ‖(∑ j ∈ Finset.range k, V j) - (∑ j ∈ Finset.range k, W j)‖ₑ ≤
      ∑ j ∈ Finset.range k, ‖V j - W j‖ₑ := by
  rw [← Finset.sum_sub_distrib]
  exact enorm_sum_le _ _

/-- Centering both partial sums at zero does not affect their difference. -/
private theorem enorm_zeroCenteredPartialSum_sub_le {E : Type*} [NormedAddCommGroup E]
    (V W : ℕ → E) (k : ℕ) :
    ‖((∑ j ∈ Finset.range k, V j) - (∑ j ∈ Finset.range 0, V j)) -
      ((∑ j ∈ Finset.range k, W j) - (∑ j ∈ Finset.range 0, W j))‖ₑ ≤
        ∑ j ∈ Finset.range k, ‖V j - W j‖ₑ := by
  simpa using enorm_partialSum_sub_le V W k

/-- The characteristic measure padded at the origin to total mass `C`. -/
private noncomputable def paddedMeasure {E : Type*} [MeasurableSpace E] [Zero E] [MeasurableSingletonClass E]
    (C : ℝ≥0) (ν : FiniteMeasure E) : FiniteMeasure E :=
  ⟨(ν : Measure E) + (C - ν.mass) • Measure.dirac 0, inferInstance⟩

/-- The probability measure obtained by normalizing the padded characteristic measure. -/
private noncomputable def paddedProbability {E : Type*} [MeasurableSpace E] [Zero E] [Nonempty E]
    [MeasurableSingletonClass E]
    (C : ℝ≥0) (ν : FiniteMeasure E) : ProbabilityMeasure E :=
  (paddedMeasure C ν).normalize

/-- The padded measure has mass `C` when `C` bounds the original mass. -/
private theorem mass_paddedMeasure {E : Type*} [MeasurableSpace E] [Zero E] [MeasurableSingletonClass E]
    (C : ℝ≥0) (ν : FiniteMeasure E) (hC : ν.mass ≤ C) :
    (paddedMeasure C ν).mass = C := by
  rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass]
  change (((ν : Measure E) + (C - ν.mass) • Measure.dirac (0 : E) : Measure E) Set.univ) =
    (C : ℝ≥0∞)
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' (0 : E) MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ (0 : E)), Pi.one_apply, ENNReal.smul_def, smul_eq_mul,
    mul_one]
  rw [← FiniteMeasure.ennreal_mass, ← ENNReal.coe_add]
  exact congrArg (fun a : ℝ≥0 ↦ (a : ℝ≥0∞)) (add_tsub_cancel_of_le hC)

/-- A convergent sequence of finite measures has a common strict upper bound for all the masses,
including the limiting mass. -/
private theorem exists_common_mass_bound {E : Type*} [MeasurableSpace E] [TopologicalSpace E]
    [OpensMeasurableSpace E] (ν : FiniteMeasure E) (νn : ℕ → FiniteMeasure E)
    (hν : Tendsto νn atTop (𝓝 ν)) :
    ∃ C : ℝ≥0, 0 < C ∧ ν.mass ≤ C ∧ ∀ n, (νn n).mass ≤ C := by
  obtain ⟨B, hB⟩ := hν.mass.bddAbove_range
  refine ⟨ν.mass + B + 1, by positivity, by simp [add_assoc], fun n ↦ ?_⟩
  calc
    (νn n).mass ≤ B := hB ⟨n, rfl⟩
    _ ≤ ν.mass + B + 1 := by simp [add_comm, add_left_comm]

/-- The padded measures converge weakly. -/
private theorem tendsto_paddedMeasure {E : Type*} [MeasurableSpace E] [Zero E] [MeasurableSingletonClass E]
    [TopologicalSpace E] [OpensMeasurableSpace E] (C : ℝ≥0)
    (ν : FiniteMeasure E) (νn : ℕ → FiniteMeasure E) (hν : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n ↦ paddedMeasure C (νn n)) atTop (𝓝 (paddedMeasure C ν)) := by
  have hmass := hν.mass
  have hsub : Tendsto (fun n ↦ C - (νn n).mass) atTop (𝓝 (C - ν.mass)) := by
    exact (continuous_const.sub continuous_id).continuousAt.tendsto.comp hmass
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hν ⊢
  intro f
  change Tendsto (fun n ↦ ∫⁻ x, (f x : ℝ≥0∞)
    ∂(((νn n : Measure E) + (C - (νn n).mass) • Measure.dirac (0 : E) : Measure E))) atTop
    (𝓝 (∫⁻ x, (f x : ℝ≥0∞)
      ∂(((ν : Measure E) + (C - ν.mass) • Measure.dirac (0 : E) : Measure E))))
  simp_rw [lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, ENNReal.smul_def]
  exact (hν f).add (ENNReal.Tendsto.mul_const
    ((ENNReal.continuous_coe.tendsto _).comp hsub) (Or.inr ENNReal.coe_ne_top))

/-- The normalized padded measures converge weakly when `C` is a positive bound for the limiting
mass. -/
private theorem tendsto_paddedProbability {E : Type*} [MeasurableSpace E] [Zero E] [Nonempty E]
    [MeasurableSingletonClass E]
    [TopologicalSpace E] [OpensMeasurableSpace E] (C : ℝ≥0)
    (ν : FiniteMeasure E) (νn : ℕ → FiniteMeasure E) (hν : Tendsto νn atTop (𝓝 ν))
    (hC : ν.mass ≤ C) (hC0 : 0 < C) :
    Tendsto (fun n ↦ paddedProbability C (νn n)) atTop (𝓝 (paddedProbability C ν)) := by
  apply FiniteMeasure.tendsto_normalize_of_tendsto (tendsto_paddedMeasure C ν νn hν)
  rw [← FiniteMeasure.mass_nonzero_iff, mass_paddedMeasure C ν hC]
  exact hC0.ne'

/-- Multiplying the normalized padded probability by `C` recovers the padded measure. -/
private theorem smul_paddedProbability {E : Type*} [MeasurableSpace E] [Zero E] [Nonempty E]
    [MeasurableSingletonClass E]
    (C : ℝ≥0) (ν : FiniteMeasure E) (hC : ν.mass ≤ C) :
    C • (paddedProbability C ν : Measure E) = (paddedMeasure C ν : Measure E) := by
  have h := congrArg (fun μ : FiniteMeasure E ↦ (μ : Measure E))
    (paddedMeasure C ν).self_eq_mass_smul_normalize
  rw [mass_paddedMeasure C ν hC] at h
  exact h.symm

/-- The compound Poisson law of rate `C` and normalized padded jump law is the compound Poisson
law of the original characteristic measure. -/
private theorem compoundPoisson_smul_paddedProbability {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] [MeasurableSingletonClass E] (C : ℝ≥0) (ν : FiniteMeasure E) (hC : ν.mass ≤ C) :
    (C • (paddedProbability C ν : Measure E)).compoundPoisson = (ν : Measure E).compoundPoisson := by
  rw [smul_paddedProbability C ν hC]
  change (((ν : Measure E) + (C - ν.mass) • Measure.dirac (0 : E) : Measure E).compoundPoisson) = _
  exact compoundPoisson_add_dirac_zero (ν : Measure E) (C - ν.mass)

/-- A partial sum evaluated at a measurable natural-valued time is measurable. -/
private theorem measurable_partialSum_counting {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {V : ℕ → Ω → E} {N : Ω → ℕ} (hV : ∀ j, Measurable (V j)) (hN : Measurable N) :
    Measurable fun ω ↦ ∑ j ∈ Finset.range (N ω), V j ω := by
  refine (measurable_from_prod_countable_left
    (f := fun p : Ω × ℕ ↦ ∑ j ∈ Finset.range p.2, V j p.1) ?_).comp
      (measurable_id.prodMk hN)
  intro k
  simpa using Finset.measurable_sum (Finset.range k) fun j _ ↦ hV j

/-- The right limit along nonnegative rational times. -/
private noncomputable def rationalRightLimit {E : Type*} [TopologicalSpace E] [Nonempty E]
    (y : ℚ≥0 → E) (t : ℝ≥0) : E :=
  limUnder (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) y

/-- A convergent rational right limit equals the value of `rationalRightLimit`. -/
private theorem rationalRightLimit_eq {E : Type*} [TopologicalSpace E] [Nonempty E] [T2Space E]
    {y : ℚ≥0 → E} {t : ℝ≥0} {a : E}
    (h : Tendsto y (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 a)) :
    rationalRightLimit y t = a := by
  have := neBot_comap_nnratCast_nhdsGT t
  exact h.limUnder_eq

/-- Right-continuous paths are unchanged by taking rational right limits. -/
private theorem rationalRightLimit_restrict {E : Type*} [TopologicalSpace E] [Nonempty E] [T2Space E]
    {x : ℝ≥0 → E} (hx : IsRightContinuous x) :
    rationalRightLimit (fun q : ℚ≥0 ↦ x q) = x :=
  funext fun t ↦ rationalRightLimit_eq ((hx t).tendsto.comp tendsto_comap)

/-- Evaluation of a rational right limit is measurable. -/
private theorem measurable_rationalRightLimit_apply {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [Nonempty E] (t : ℝ≥0) :
    Measurable fun y : ℚ≥0 → E ↦ rationalRightLimit y t := by
  exact (StronglyMeasurable.limUnder fun q : ℚ≥0 ↦
    (measurable_pi_apply q).stronglyMeasurable).measurable

/-- Convergence in measure is preserved by a common path law. -/
private theorem tendstoInMeasure_of_identDistrib_path {Ω Ω' E : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω' → E}
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P')
    {t : ℝ≥0} (hY : TendstoInMeasure P' Y (𝓝 t) (Y t)) : TendstoInMeasure P X (𝓝 t) (X t) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hY ⊢
  intro ε hε
  have hdist (i : ℝ≥0) : IdentDistrib (fun ω ↦ dist (X i ω) (X t ω))
      (fun ω ↦ dist (Y i ω) (Y t ω)) P P' :=
    h.comp ((measurable_pi_apply i).dist (measurable_pi_apply t))
  have heq (i : ℝ≥0) : P.real {ω | ε ≤ dist (X i ω) (X t ω)} =
      P'.real {ω | ε ≤ dist (Y i ω) (Y t ω)} := by
    have hmap := congrArg (fun μ : Measure ℝ ↦ μ.real (Set.Ici ε)) (hdist i).map_eq
    simp only [measureReal_def] at hmap
    rw [Measure.map_apply_of_aemeasurable (hdist i).aemeasurable_fst measurableSet_Ici,
      Measure.map_apply_of_aemeasurable (hdist i).aemeasurable_snd measurableSet_Ici] at hmap
    rw [show (fun ω ↦ dist (X i ω) (X t ω)) ⁻¹' Set.Ici ε =
        {ω | ε ≤ dist (X i ω) (X t ω)} by ext ω; rfl,
      show (fun ω ↦ dist (Y i ω) (Y t ω)) ⁻¹' Set.Ici ε =
        {ω | ε ≤ dist (Y i ω) (Y t ω)} by ext ω; rfl] at hmap
    exact hmap
  simp_rw [heq]
  exact hY ε hε

/-- A measurable process with the path law of a Lévy process is itself a Lévy process. -/
private theorem isLevyProcess_of_identDistrib_path {Ω Ω' E : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω' → E}
    (hXm : ∀ t, Measurable (X t)) (hY : IsLevyProcess Y P')
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P') : IsLevyProcess X P where
  zero := by
    have h0 := h.comp (measurable_pi_apply (0 : ℝ≥0))
    exact h0.symm.ae_snd (p := fun x : E ↦ x = 0) (measurableSet_singleton 0) hY.zero
  hasStationaryIncrements := by
    intro s t a
    have hs := h.comp ((measurable_pi_apply (s + a)).sub (measurable_pi_apply s))
    have ht := h.comp ((measurable_pi_apply (t + a)).sub (measurable_pi_apply t))
    exact hs.trans ((hY.hasStationaryIncrements s t a).trans ht.symm)
  hasIndepIncrements := by
    intro n t ht
    let g : (ℝ≥0 → E) → Fin n → E := fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hXm (t i.succ)).sub (hXm (t i.castSucc))).aemeasurable).2 ?_
    have hvec := h.comp hg
    have hYm : ∀ t, AEMeasurable (Y t) P' :=
      (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hY).2
    have hYmap := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hYm (t i.succ)).sub (hYm (t i.castSucc)))).1 (hY.hasIndepIncrements n t ht)
    refine hvec.map_eq.trans (hYmap.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm
  tendstoInMeasure := by
    intro t
    exact tendstoInMeasure_of_identDistrib_path h (hY.tendstoInMeasure t)

/-- Versions with almost surely right-continuous paths have the same path law. -/
private theorem identDistrib_path_of_version {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hYm : ∀ t, Measurable (Y t))
    (hXcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hYcad : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω)
    (hXY : IsVersion P X Y) : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P := by
  have hpath : (fun ω t ↦ X t ω) =ᵐ[P] (fun ω t ↦ Y t ω) := by
    filter_upwards [ae_eq_of_forall_ae_eq_of_isRightContinuous hXcad hYcad hXY] with ω hω
    exact funext hω
  exact IdentDistrib.of_ae_eq
    ((measurable_pi_iff.2 hYm).aemeasurable.congr hpath.symm) hpath

/-- Rational times approaching a real time from above, staying below a given bound. -/
private lemma exists_rat_seq_above {s u : ℝ≥0} (hsu : s < u) :
    ∃ r : ℕ → ℚ≥0, (∀ n, s < (r n : ℝ≥0)) ∧ (∀ n, (r n : ℝ≥0) < u) ∧
      Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝[>] s) := by
  have hexists (n : ℕ) : ∃ q : ℚ, (s : ℝ) < (q : ℝ) ∧
      (q : ℝ) < min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) :=
    exists_rat_btwn (x := (s : ℝ)) (y := min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)))
      (lt_min (by exact_mod_cast hsu)
        (by
          have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
  let q : ℕ → ℚ := fun n ↦ Classical.choose (hexists n)
  have hq (n : ℕ) : (s : ℝ) < (q n : ℝ) ∧
      (q n : ℝ) < min (u : ℝ) ((s : ℝ) + 1 / ((n : ℝ) + 1)) :=
    Classical.choose_spec (hexists n)
  let r : ℕ → ℚ≥0 := fun n ↦ ⟨q n, by
    have h0 : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
    have h1 : (0 : ℝ) < (q n : ℝ) := lt_of_le_of_lt h0 (hq n).1
    exact_mod_cast h1.le⟩
  have hr_gt (n : ℕ) : s < (r n : ℝ≥0) := by
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_lt_coe, hcoe, hr]
    exact (hq n).1
  have hr_le_u (n : ℕ) : (r n : ℝ≥0) < u := by
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_lt_coe, hcoe, hr]
    exact lt_of_lt_of_le (hq n).2 (min_le_left _ _)
  have hr_tend : Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝 s) := by
    have hs_le_r (n : ℕ) : s ≤ (r n : ℝ≥0) := (hr_gt n).le
    have hr_le_succ (n : ℕ) : (r n : ℝ≥0) ≤ s + ((n : ℝ≥0) + 1)⁻¹ := by
      have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
      have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
      rw [← NNReal.coe_le_coe, hcoe, hr]
      have hle : (q n : ℝ) ≤ (s : ℝ) + 1 / ((n : ℝ) + 1) :=
        le_of_lt (lt_of_lt_of_le (hq n).2 (min_le_right _ _))
      have hcast : ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) = (s : ℝ) + 1 / ((n : ℝ) + 1) := by
        simp
      rw [hcast]
      exact hle
    have hlim : Tendsto (fun n : ℕ ↦ s + ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hs_le_r hr_le_succ
  exact ⟨r, hr_gt, hr_le_u, tendsto_nhdsWithin_iff.2 ⟨hr_tend, Eventually.of_forall hr_gt⟩⟩

/-- A right-continuous path is bounded before `t` by its values at rational times before `t + 1`. -/
private theorem iSup_le_iSup_nnrat_of_isRightContinuous {f : ℝ≥0 → ℝ≥0∞}
    (hf : IsRightContinuous f) (t : ℝ≥0) :
    (⨆ s ≤ t, f s) ≤ ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) < t + 1), f q := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  have hlt : s < t + 1 := lt_of_le_of_lt hs (lt_add_one t)
  obtain ⟨r, hr_gt, hr_le, hnhds⟩ := exists_rat_seq_above hlt
  have hright : Tendsto (fun n : ℕ ↦ f (r n : ℝ≥0)) atTop (𝓝 (f s)) :=
    (show Tendsto f (𝓝[>] s) (𝓝 (f s)) from hf s).comp hnhds
  exact le_of_tendsto hright (Eventually.of_forall fun n ↦
    le_iSup₂_of_le (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) < t + 1) ↦ f q)
      (r n) (hr_le n) le_rfl)

/-- For a right-continuous path, the supremum before `t` is the maximum of the endpoint value and
the supremum at rational times before `t`. -/
private theorem iSup_eq_max_iSup_nnrat_of_isRightContinuous {f : ℝ≥0 → ℝ≥0∞}
    (hf : IsRightContinuous f) (t : ℝ≥0) :
    (⨆ s ≤ t, f s) = max (f t) (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), f q) := by
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    by_cases hst : s = t
    · subst hst
      exact le_max_left _ _
    · have hlt : s < t := lt_of_le_of_ne hs hst
      obtain ⟨r, hr_gt, hr_le, hnhds⟩ := exists_rat_seq_above hlt
      have hright : Tendsto (fun n : ℕ ↦ f (r n : ℝ≥0)) atTop (𝓝 (f s)) :=
        (show Tendsto f (𝓝[>] s) (𝓝 (f s)) from hf s).comp hnhds
      exact (le_of_tendsto hright (Eventually.of_forall fun n ↦
        le_iSup₂_of_le (f := fun (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ t) ↦ f q)
          (r n) (hr_le n).le le_rfl)).trans (le_max_right _ _)
  · exact max_le (le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ f s) t le_rfl le_rfl)
      (iSup_le fun q ↦ iSup_le fun hq ↦
        le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ t) ↦ f s) (q : ℝ≥0) hq le_rfl)

/-- On a probability space in `Type`, weakly convergent jump laws admit copies whose compound
Poisson processes share one Poisson clock and converge locally uniformly almost surely. -/
private theorem exists_compoundPoisson_coupling_model {d : ℕ} (C : ℝ≥0)
    (qn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (hC : 0 < C)
    (hq : Tendsto qn atTop (𝓝 q)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Sn : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (S : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ n t, Measurable (Sn n t)) ∧ (∀ t, Measurable (S t)) ∧
        (∀ n, IsCompoundPoissonProcess (Sn n) (C • (qn n : Measure _)) P) ∧
          IsCompoundPoissonProcess S (C • (q : Measure _)) P ∧
            ∀ᵐ ω ∂P, ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖Sn n s ω - S s ω‖ₑ) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdist : TendstoInDistribution (fun _ (x : E) ↦ x) atTop id
      (fun n ↦ (qn n : Measure E)) (q : Measure E) := by
    refine ⟨fun _ ↦ aemeasurable_id, aemeasurable_id, ?_⟩
    have hq' : Tendsto (fun n ↦ (qn n : Measure E).toProbabilityMeasure) atTop
        (𝓝 (q : Measure E).toProbabilityMeasure) := by
      simpa only [ProbabilityMeasure.toProbabilityMeasure_coe] using hq
    simpa only [show (fun x : E ↦ x) = id from rfl, Measure.map_id]
  obtain ⟨Ωc, mc, Pc, hPc, Vn0, V0, hVnm, hVm, hVlaw, hVnlaw, hlim⟩ :=
    Kallenberg.skorohodDudley (fun _ (x : E) ↦ x) id (fun _ ↦ measurable_id) measurable_id hdist
  let Pseq : Measure (ℕ → Ωc) := Measure.infinitePi fun _ ↦ Pc
  let VnSeq : ℕ → ℕ → (ℕ → Ωc) → E := fun n j ω ↦ Vn0 n (ω j)
  let VSeq : ℕ → (ℕ → Ωc) → E := fun j ω ↦ V0 (ω j)
  have hVnSeqm (n j : ℕ) : Measurable (VnSeq n j) := (hVnm n).comp (measurable_pi_apply j)
  have hVSeqm (j : ℕ) : Measurable (VSeq j) := hVm.comp (measurable_pi_apply j)
  have hVnSeqlaw (n j : ℕ) : HasLaw (VnSeq n j) (qn n : Measure E) Pseq := by
    refine ⟨(hVnSeqm n j).aemeasurable, ?_⟩
    change Pseq.map (Vn0 n ∘ fun ω ↦ ω j) = (qn n : Measure E)
    simp only [Pseq]
    rw [← Measure.map_map (hVnm n) (measurable_pi_apply j), Measure.infinitePi_map_eval]
    simpa using (hVnlaw n).map_eq
  have hVSeqlaw (j : ℕ) : HasLaw (VSeq j) (q : Measure E) Pseq := by
    refine ⟨(hVSeqm j).aemeasurable, ?_⟩
    change Pseq.map (V0 ∘ fun ω ↦ ω j) = (q : Measure E)
    simp only [Pseq]
    rw [← Measure.map_map hVm (measurable_pi_apply j), Measure.infinitePi_map_eval]
    simpa using hVlaw.map_eq
  have hVnSeqind (n : ℕ) : iIndepFun (VnSeq n) Pseq := by
    simpa [VnSeq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Pc) (X := fun _ ↦ Vn0 n) fun _ ↦ hVnm n)
  have hVSeqind : iIndepFun VSeq Pseq := by
    simpa [VSeq] using
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Pc) (X := fun _ ↦ V0) fun _ ↦ hVm)
  have hlimSeq : ∀ᵐ ω ∂Pseq, ∀ j, Tendsto (fun n ↦ VnSeq n j ω) atTop (𝓝 (VSeq j ω)) := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Pc) j).quasiMeasurePreserving.ae hlim
  obtain ⟨ΩN, mN, PN, N0, hPN, hN0⟩ := Kallenberg.Internal.Feller.exists_isPoissonCounting_type C
  let P : Measure ((ℕ → Ωc) × ΩN) := Pseq.prod PN
  let VnM : ℕ → ℕ → ((ℕ → Ωc) × ΩN) → E := fun n j p ↦ VnSeq n j p.1
  let VM : ℕ → ((ℕ → Ωc) × ΩN) → E := fun j p ↦ VSeq j p.1
  let N : ℝ≥0 → ((ℕ → Ωc) × ΩN) → ℕ := fun t p ↦ N0 t p.2
  have hVnMm (n j : ℕ) : Measurable (VnM n j) := (hVnSeqm n j).comp measurable_fst
  have hVMm (j : ℕ) : Measurable (VM j) := (hVSeqm j).comp measurable_fst
  have hNm (t : ℝ≥0) : Measurable (N t) := (hN0.measurable t).comp measurable_snd
  have hNident : IdentDistrib (fun p t ↦ N t p) (fun ω t ↦ N0 t ω) P PN := by
    refine ⟨(measurable_pi_iff.2 hNm).aemeasurable,
      (measurable_pi_iff.2 hN0.measurable).aemeasurable, ?_⟩
    rw [show (fun p t ↦ N t p) = (fun ω t ↦ N0 t ω) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_iff.2 hN0.measurable) measurable_snd,
      measurePreserving_snd.map_eq]
  have hNprod : IsPoissonCounting N C P := isPoissonCounting_of_identDistrib hNm hNident
    (measurePreserving_snd.quasiMeasurePreserving.ae hN0.monotone_ae)
    (measurePreserving_snd.quasiMeasurePreserving.ae hN0.pureJump_ae) hN0
  have hVnMind (n : ℕ) : iIndepFun (VnM n) P :=
    iIndepFun_fst_prod (hVnSeqind n) (hVnSeqm n)
  have hVMind : iIndepFun VM P := iIndepFun_fst_prod hVSeqind hVSeqm
  have hVnMlaw (n j : ℕ) : HasLaw (VnM n j) (qn n : Measure E) P := by
    simpa [VnM, Function.comp_def] using (hVnSeqlaw n j).comp measurePreserving_fst.hasLaw
  have hVMlaw (j : ℕ) : HasLaw (VM j) (q : Measure E) P := by
    simpa [VM, Function.comp_def] using (hVSeqlaw j).comp measurePreserving_fst.hasLaw
  have hVN (n : ℕ) : IndepFun (fun p j ↦ VnM n j p) (fun p t ↦ N t p) P := by
    have hVpath : Measurable fun ω j ↦ VnSeq n j ω := measurable_pi_iff.2 (hVnSeqm n)
    have hNpath : Measurable fun ω t ↦ N0 t ω := measurable_pi_iff.2 hN0.measurable
    simpa [VnM, N, Function.comp_def] using
      (indepFun_prod (μ := Pseq) (ν := PN) hVpath hNpath)
  have hVN0 : IndepFun (fun p j ↦ VM j p) (fun p t ↦ N t p) P := by
    have hVpath : Measurable fun ω j ↦ VSeq j ω := measurable_pi_iff.2 hVSeqm
    have hNpath : Measurable fun ω t ↦ N0 t ω := measurable_pi_iff.2 hN0.measurable
    simpa [VM, N, Function.comp_def] using
      (indepFun_prod (μ := Pseq) (ν := PN) hVpath hNpath)
  let Zn : ℕ → ℝ≥0 → ((ℕ → Ωc) × ΩN) → E := fun n t p ↦ ∑ j ∈ Finset.range (N t p), VnM n j p
  let Z : ℝ≥0 → ((ℕ → Ωc) × ΩN) → E := fun t p ↦ ∑ j ∈ Finset.range (N t p), VM j p
  let Sn : ℕ → ℝ≥0 → ((ℕ → Ωc) × ΩN) → E := fun n t p ↦ Zn n t p - Zn n 0 p
  let S : ℝ≥0 → ((ℕ → Ωc) × ΩN) → E := fun t p ↦ Z t p - Z 0 p
  have hZnm (n : ℕ) (t : ℝ≥0) : Measurable (Zn n t) := measurable_partialSum_counting (hVnMm n) (hNm t)
  have hZm (t : ℝ≥0) : Measurable (Z t) := measurable_partialSum_counting hVMm (hNm t)
  have hSnm (n : ℕ) (t : ℝ≥0) : Measurable (Sn n t) := (hZnm n t).sub (hZnm n 0)
  have hSm (t : ℝ≥0) : Measurable (S t) := (hZm t).sub (hZm 0)
  have hcp (n : ℕ) : IsCompoundPoisson (Zn n)
      (fun k p ↦ ∑ j ∈ Finset.range k, VnM n j p) N (qn n : Measure E) C P :=
    isCompoundPoisson_partialSums (hVnMm n) (hVnMind n) (hVnMlaw n) hNprod hC (hVN n)
  have hcp0 : IsCompoundPoisson Z (fun k p ↦ ∑ j ∈ Finset.range k, VM j p) N (q : Measure E) C P :=
    isCompoundPoisson_partialSums hVMm hVMind hVMlaw hNprod hC hVN0
  have hSn (n : ℕ) : IsCompoundPoissonProcess (Sn n) (C • (qn n : Measure E)) P := by
    simpa [Sn] using isCompoundPoissonProcess_of_isCompoundPoisson (hcp n)
  have hS : IsCompoundPoissonProcess S (C • (q : Measure E)) P := by
    simpa [S] using isCompoundPoissonProcess_of_isCompoundPoisson hcp0
  refine ⟨((ℕ → Ωc) × ΩN), inferInstance, P, Sn, S, inferInstance, hSnm, hSm, hSn, hS, ?_⟩
  have hlimM : ∀ᵐ p ∂P, ∀ j, Tendsto (fun n ↦ VnM n j p) atTop (𝓝 (VM j p)) :=
    measurePreserving_fst.quasiMeasurePreserving.ae hlimSeq
  filter_upwards [hlimM, measurePreserving_snd.quasiMeasurePreserving.ae hN0.zero_ae,
    measurePreserving_snd.quasiMeasurePreserving.ae hN0.monotone_ae] with p hp hp0 hpmono
  intro t
  have hterm (j : ℕ) : Tendsto (fun n ↦ ‖VnM n j p - VM j p‖ₑ) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun n ↦ VnM n j p - VM j p) atTop (𝓝 0) := by
      simpa using (hp j).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ VM j p) atTop (𝓝 (VM j p)))
    have h := (continuous_enorm.tendsto (0 : E)).comp hdiff
    simpa only [Function.comp_def, enorm_zero] using h
  have hsum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (N t p), ‖VnM n j p - VM j p‖ₑ)
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range (N t p)) fun j _ ↦ hterm j
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  calc
    ‖Sn n s p - S s p‖ₑ ≤ ∑ j ∈ Finset.range (N s p), ‖VnM n j p - VM j p‖ₑ := by
      simpa [Sn, S, Zn, Z, N, hp0] using
        enorm_zeroCenteredPartialSum_sub_le (fun j ↦ VnM n j p) (fun j ↦ VM j p) (N s p)
    _ ≤ ∑ j ∈ Finset.range (N t p), ‖VnM n j p - VM j p‖ₑ :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (hpmono hs))

/-- If nonnegative functions converge to zero almost surely, the measure of the set where they are
at least `ε > 0` tends to zero. -/
private theorem tendsto_measure_le_of_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ k, AEMeasurable (E k) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun k ↦ E k ω) atTop (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ε ≤ E k ω}) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop (A := ∅)
    (As := fun k ↦ {ω | ε ≤ (hE k).mk (E k) ω}) MeasurableSet.empty
    (fun k ↦ measurableSet_le measurable_const (hE k).measurable_mk) ?_
  · rw [measure_empty] at h1
    refine h1.congr fun k ↦ measure_congr ?_
    filter_upwards [(hE k).ae_eq_mk] with ω hω
    simp [hω]
  · filter_upwards [h, ae_all_iff.2 fun k ↦ (hE k).ae_eq_mk] with ω hω hmk
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with k hk
    simpa [← hmk k] using hk

/-- Transfer a shared-clock model to an extension of a prescribed measurable cadlag process, and
regularize all the transferred processes on that single extension. -/
private theorem exists_extension_of_compoundPoisson_coupling_model {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ΩM : Type} {mM : MeasurableSpace ΩM} {PM : Measure ΩM} [IsProbabilityMeasure PM]
    {Sn : ℕ → ℝ≥0 → ΩM → EuclideanSpace ℝ (Fin d)}
    {S : ℝ≥0 → ΩM → EuclideanSpace ℝ (Fin d)}
    (C : ℝ≥0) (qn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hXm : ∀ t, Measurable (X t)) (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hSnm : ∀ n t, Measurable (Sn n t)) (hSm : ∀ t, Measurable (S t))
    (hSn : ∀ n, IsCompoundPoissonProcess (Sn n) (C • (qn n : Measure _)) PM)
    (hconv : ∀ᵐ p ∂PM, ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖Sn n s p - S s p‖ₑ) atTop (𝓝 0))
    (hXlaw : IdentDistrib (fun ω t ↦ X t ω) (fun p t ↦ S t p) P PM) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧
          (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun p t ↦ Sn n t p) P' PM) ∧
            (∀ᵐ ω ∂P', ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop (𝓝 0)) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop fun _ ↦ 0 := by
  let ξ : ΩM → (ℚ≥0 → EuclideanSpace ℝ (Fin d)) := fun p q ↦ S q p
  let η₀ : ΩM → (ℕ → ℚ≥0 → EuclideanSpace ℝ (Fin d)) := fun p n q ↦ Sn n q p
  let ξ' : Ω → (ℚ≥0 → EuclideanSpace ℝ (Fin d)) := fun ω q ↦ X q ω
  have hξ : Measurable ξ := measurable_pi_iff.2 fun q ↦ hSm (q : ℝ≥0)
  have hη₀ : Measurable η₀ := measurable_pi_iff.2 fun n ↦
    measurable_pi_iff.2 fun q ↦ hSnm n (q : ℝ≥0)
  have hξ' : Measurable ξ' := measurable_pi_iff.2 fun q ↦ hXm (q : ℝ≥0)
  have hrestrict : Measurable fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ fun q : ℚ≥0 ↦ x q :=
    measurable_pi_iff.2 fun q ↦ measurable_pi_apply (q : ℝ≥0)
  have hlawRat : IdentDistrib ξ' ξ P PM := hXlaw.comp hrestrict
  obtain ⟨Ω', mΩ', P', π, η, hP', hπ, hsurj, hη, hjoint, -⟩ :=
    Kallenberg.exists_extension_transfer (P := P) (Ω₀ := ΩM) (P₀ := PM)
      (S := ℚ≥0 → EuclideanSpace ℝ (Fin d))
      (T := ℕ → ℚ≥0 → EuclideanSpace ℝ (Fin d)) (U := Unit)
      (ζ := fun _ : Ω ↦ ()) hξ hη₀ hξ' measurable_const hlawRat
  let _ : IsProbabilityMeasure P' := hP'
  have hηid : IdentDistrib η η₀ P' PM := hjoint.comp measurable_snd
  let W0 : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) := fun n t ω ↦
    rationalRightLimit (fun q ↦ η ω n q) t
  have hW0m (n : ℕ) (t : ℝ≥0) : Measurable (W0 n t) :=
    (measurable_rationalRightLimit_apply t).comp ((measurable_pi_apply n).comp hη)
  have hRR (n : ℕ) : IdentDistrib (fun ω t ↦ W0 n t ω)
      (fun p t ↦ rationalRightLimit (fun q ↦ Sn n q p) t) P' PM := by
    have hmap : Measurable fun z : ℕ → ℚ≥0 → EuclideanSpace ℝ (Fin d) ↦
        fun t ↦ rationalRightLimit (z n) t := measurable_pi_iff.2 fun t ↦
      (measurable_rationalRightLimit_apply t).comp (measurable_pi_apply n)
    exact hηid.comp hmap
  have hRightAE (n : ℕ) : (fun p t ↦ rationalRightLimit (fun q ↦ Sn n q p) t) =ᵐ[PM]
      (fun p t ↦ Sn n t p) := by
    filter_upwards [(hSn n).isCadlag] with p hp
    exact funext fun t ↦ congrFun (rationalRightLimit_restrict hp.isRightContinuous) t
  have hW0ident (n : ℕ) : IdentDistrib (fun ω t ↦ W0 n t ω) (fun p t ↦ Sn n t p) P' PM :=
    (hRR n).trans (IdentDistrib.of_ae_eq (hRR n).aemeasurable_snd (hRightAE n))
  have hW0levy (n : ℕ) : IsLevyProcess (W0 n) P' :=
    isLevyProcess_of_identDistrib_path (hW0m n) (hSn n).toIsLevyProcess (hW0ident n)
  have hW0cadprob (n : ℕ) : IsCadlagInProbability (W0 n) P' :=
    (Kallenberg.Internal.LevyProcesses.isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability
      (fun t ↦ (hW0m n t).aemeasurable)).2 (hW0levy n).tendstoInMeasure
  have hregular (n : ℕ) := exists_isCadlag_version_of_hasIndepIncrements
    (fun t ↦ (hW0m n t).aemeasurable) (hW0levy n).hasIndepIncrements (hW0cadprob n)
  choose W hWm hW0W hWcad using hregular
  have hWlevy (n : ℕ) : IsLevyProcess (W n) P' := isLevyProcess_of_isVersion (hW0levy n) (hW0W n)
  have hWone (n : ℕ) : IdentDistrib (W n 1) (Sn n 1) P' PM := by
    have hEval : IdentDistrib (W0 n 1) (Sn n 1) P' PM := by
      simpa only [Function.comp_def] using (hW0ident n).comp (measurable_pi_apply (1 : ℝ≥0))
    have hWW0 : IdentDistrib (W n 1) (W0 n 1) P' P' :=
      IdentDistrib.of_ae_eq (hWm n 1).aemeasurable (hW0W n 1).symm
    exact hWW0.trans hEval
  have hWident (n : ℕ) : IdentDistrib (fun ω t ↦ W n t ω) (fun p t ↦ Sn n t p) P' PM :=
    identDistrib_of_isLevyProcess_of_identDistrib_one (hWm n) (hWlevy n)
      (hSnm n) (hSn n).toIsLevyProcess (hWone n)
  let F : ℕ → ((ℚ≥0 → EuclideanSpace ℝ (Fin d)) ×
      (ℕ → ℚ≥0 → EuclideanSpace ℝ (Fin d))) → (ℕ → ℝ≥0∞) := fun k z n ↦
    ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ (k : ℝ≥0) + 1), ‖z.2 n q - z.1 q‖ₑ
  have hFm (k : ℕ) : Measurable (F k) := by
    refine measurable_pi_iff.2 fun n ↦ Measurable.iSup fun q ↦ ?_
    apply Measurable.iSup_Prop
    exact (((measurable_pi_apply q).comp ((measurable_pi_apply n).comp measurable_snd)).sub
      ((measurable_pi_apply q).comp measurable_fst)).enorm
  have hAB (k : ℕ) : IdentDistrib (fun ω n ↦ F k (ξ' (π ω), η ω) n)
      (fun p n ↦ F k (ξ p, η₀ p) n) P' PM := hjoint.comp (hFm k)
  have hAconv (k : ℕ) : ∀ᵐ p ∂PM, Tendsto (fun n ↦ F k (ξ p, η₀ p) n) atTop (𝓝 0) := by
    filter_upwards [hconv] with p hp
    have hreal := hp ((k : ℝ≥0) + 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    exact le_iSup₂_of_le
      (f := fun (s : ℝ≥0) (_ : s ≤ (k : ℝ≥0) + 1) ↦ ‖Sn n s p - S s p‖ₑ)
      (q : ℝ≥0) hq le_rfl
  have hset : MeasurableSet {x : ℕ → ℝ≥0∞ | Tendsto (fun n ↦ x n) atTop (𝓝 0)} :=
    MeasureTheory.measurableSet_tendsto_fun (fun n ↦ measurable_pi_apply n) measurable_const
  have hBconv (k : ℕ) : ∀ᵐ ω ∂P', Tendsto (fun n ↦ F k (ξ' (π ω), η ω) n) atTop (𝓝 0) :=
    (hAB k).symm.ae_snd hset (hAconv k)
  have hBconvAll : ∀ᵐ ω ∂P', ∀ k, Tendsto (fun n ↦ F k (ξ' (π ω), η ω) n) atTop (𝓝 0) :=
    ae_all_iff.2 hBconv
  have hW0Eta (n : ℕ) (q : ℚ≥0) : ∀ᵐ ω ∂P', W0 n q ω = η ω n q := by
    have hpairMeas : Measurable fun z : (ℚ≥0 → EuclideanSpace ℝ (Fin d)) ×
        (ℕ → ℚ≥0 → EuclideanSpace ℝ (Fin d)) ↦
        (rationalRightLimit (z.2 n) q, z.2 n q) :=
      ((measurable_rationalRightLimit_apply q).comp
        ((measurable_pi_apply n).comp measurable_snd)).prodMk
        ((measurable_pi_apply q).comp ((measurable_pi_apply n).comp measurable_snd))
    have hpair := hjoint.comp hpairMeas
    have hmodel : ∀ᵐ p ∂PM, rationalRightLimit (fun r : ℚ≥0 ↦ Sn n r p) q = Sn n q p := by
      filter_upwards [(hSn n).isCadlag] with p hp
      exact congrFun (rationalRightLimit_restrict hp.isRightContinuous) q
    exact hpair.symm.ae_snd measurableSet_diagonal hmodel
  have hWrat : ∀ᵐ ω ∂P', ∀ n (q : ℚ≥0), W n (q : ℝ≥0) ω = η ω n q := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro q
    filter_upwards [hW0W n (q : ℝ≥0), hW0Eta n q] with ω h1 h2
    exact h1.symm.trans h2
  have hXcad' : ∀ᵐ ω ∂P', IsCadlag fun t ↦ X t (π ω) := hπ.quasiMeasurePreserving.ae hXcad
  have hae : ∀ᵐ ω ∂P', ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop (𝓝 0) := by
    filter_upwards [hBconvAll, hWrat, hXcad'] with ω hB hW hX
    intro t
    let k := ⌈t⌉₊
    have hR : Tendsto (fun n ↦ ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ (k : ℝ≥0) + 1),
        ‖W n q ω - X q (π ω)‖ₑ) atTop (𝓝 0) := by
      simpa [F, hW] using hB k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    have hvec : IsRightContinuous fun s ↦ W n s ω - X s (π ω) :=
      (hWcad n ω).isRightContinuous.sub hX.isRightContinuous
    have hrc : IsRightContinuous fun s ↦ ‖W n s ω - X s (π ω)‖ₑ :=
      hvec.continuous_comp continuous_enorm
    refine (iSup_le_iSup_nnrat_of_isRightContinuous hrc t).trans ?_
    apply iSup_le
    intro q
    apply iSup_le
    intro hq
    have htceil : t ≤ (k : ℝ≥0) := Nat.le_ceil t
    have hqk : (q : ℝ≥0) ≤ (k : ℝ≥0) + 1 := hq.le.trans (by simpa [add_comm] using add_le_add_right htceil 1)
    exact le_iSup₂_of_le
      (f := fun (r : ℚ≥0) (_ : (r : ℝ≥0) ≤ (k : ℝ≥0) + 1) ↦ ‖W n r ω - X r (π ω)‖ₑ)
      q hqk le_rfl
  refine ⟨Ω', mΩ', P', π, W, hP', hπ, hsurj, hWident, hae, fun t ↦ ?_⟩
  have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) P' := by
    have hend : Measurable fun ω ↦ ‖W n t ω - X t (π ω)‖ₑ :=
      ((hWm n t).sub ((hXm t).comp hπ.measurable)).enorm
    have hrat : Measurable fun ω ↦ ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t),
        ‖W n q ω - X q (π ω)‖ₑ := by
      refine Measurable.iSup fun q ↦ Measurable.iSup_Prop _ ?_
      exact ((hWm n (q : ℝ≥0)).sub ((hXm (q : ℝ≥0)).comp hπ.measurable)).enorm
    refine (hend.max hrat).aemeasurable.congr ?_
    filter_upwards [ae_of_all _ (hWcad n), hXcad'] with ω hWc hXc
    have hvec : IsRightContinuous fun s ↦ W n s ω - X s (π ω) :=
      hWc.isRightContinuous.sub hXc.isRightContinuous
    have hrc : IsRightContinuous fun s ↦ ‖W n s ω - X s (π ω)‖ₑ :=
      hvec.continuous_comp continuous_enorm
    exact (iSup_eq_max_iSup_nnrat_of_isRightContinuous hrc t).symm
  refine tendstoInMeasure_of_ne_top fun ε hε _ ↦ ?_
  simp only [ENNReal.edist_zero_right]
  exact tendsto_measure_le_of_ae hmeas (hae.mono fun ω hω ↦ hω t) hε

/-- [kallenberg2021], Lemma 16.15: let `X, X^1, X^2, …` be compound Poisson processes in `ℝᵈ` with
finite characteristic measures `ν, ν_1, ν_2, …`, on any probability spaces, such that `ν_n → ν`
weakly. Then, on an extension of the probability space of `X`, there are processes `W^n` with the
laws of the `X^n` such that almost surely `sup_{s ≤ t} |W^n_s - X_s| → 0` for all `t`. In particular
these suprema tend to `0` in probability, as in Theorem 16.14. The measures may be `0`, and may have
a mass at `0`. -/
theorem exists_tendsto_iSup_enorm_sub_of_isCompoundPoissonProcess {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ωn : ℕ → Type v} {mn : ∀ n, MeasurableSpace (Ωn n)} {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Xn : ∀ n, ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d)} {ν : FiniteMeasure (EuclideanSpace ℝ (Fin d))}
    {νn : ℕ → FiniteMeasure (EuclideanSpace ℝ (Fin d))} (hX : IsCompoundPoissonProcess X (ν : Measure _) P)
    (hXn : ∀ n, IsCompoundPoissonProcess (Xn n) (νn n : Measure _) (Pn n)) (hν : Tendsto νn atTop (𝓝 ν)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (W : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
        Function.Surjective π ∧ (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Xn n t ω) P' (Pn n)) ∧
          (∀ᵐ ω ∂P', ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop (𝓝 0)) ∧
            ∀ t, TendstoInMeasure P' (fun n ω ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop fun _ ↦ 0 := by
  obtain ⟨C, hC0, hCν, hCνn⟩ := exists_common_mass_bound ν νn hν
  let qn : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦ paddedProbability C (νn n)
  let q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := paddedProbability C ν
  have hq : Tendsto qn atTop (𝓝 q) := tendsto_paddedProbability C ν νn hν hCν hC0
  obtain ⟨ΩM, mM, PM, Sn, S, hPM, hSnm, hSm, hSn, hS, hconv⟩ :=
    exists_compoundPoisson_coupling_model C qn q hC0 hq
  let _ : IsProbabilityMeasure PM := hPM
  have hXaem : ∀ t, AEMeasurable (X t) P :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX.toIsLevyProcess).2
  have hXcadprob : IsCadlagInProbability X P :=
    isCadlagInProbability_of_isVersion hXaem (fun _ ↦ EventuallyEq.rfl) hX.isCadlag
  obtain ⟨X', hX'm, hXX', hX'cad⟩ := exists_isCadlag_version_of_hasIndepIncrements
    hXaem hX.hasIndepIncrements hXcadprob
  have hX' : IsCompoundPoissonProcess X' (ν : Measure _) P :=
    isCompoundPoissonProcess_of_version hX hXX' (ae_of_all _ hX'cad)
  have hOneSX' : IdentDistrib (S 1) (X' 1) PM P := by
    refine ⟨(hSm 1).aemeasurable, (hX'm 1).aemeasurable, ?_⟩
    rw [hS.hasLaw_one.map_eq, hX'.hasLaw_one.map_eq,
      compoundPoisson_smul_paddedProbability C ν hCν]
  have hSX' : IdentDistrib (fun p t ↦ S t p) (fun ω t ↦ X' t ω) PM P :=
    identDistrib_of_isLevyProcess_of_identDistrib_one hSm hS.toIsLevyProcess
      hX'm hX'.toIsLevyProcess hOneSX'
  have hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω :=
    hX.isCadlag.mono fun _ hω ↦ hω.isRightContinuous
  have hX'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X' t ω :=
    ae_of_all _ fun ω ↦ (hX'cad ω).isRightContinuous
  have hXX'path : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P :=
    identDistrib_path_of_version hX'm hXrc hX'rc hXX'
  have hXnreg (n : ℕ) : ∃ Y : ℝ≥0 → Ωn n → EuclideanSpace ℝ (Fin d),
      (∀ t, Measurable (Y t)) ∧ IsVersion (Pn n) (Xn n) Y ∧ ∀ ω, IsCadlag fun t ↦ Y t ω := by
    have hAem : ∀ t, AEMeasurable (Xn n t) (Pn n) :=
      (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable (hXn n).toIsLevyProcess).2
    have hCadprob : IsCadlagInProbability (Xn n) (Pn n) :=
      isCadlagInProbability_of_isVersion hAem (fun _ ↦ EventuallyEq.rfl) (hXn n).isCadlag
    exact exists_isCadlag_version_of_hasIndepIncrements hAem (hXn n).hasIndepIncrements hCadprob
  choose Xn' hXn'm hXnXn' hXn'cad using hXnreg
  have hXn' (n : ℕ) : IsCompoundPoissonProcess (Xn' n) (νn n : Measure _) (Pn n) :=
    isCompoundPoissonProcess_of_version (hXn n) (hXnXn' n) (ae_of_all _ (hXn'cad n))
  have hSnXn' (n : ℕ) : IdentDistrib (fun p t ↦ Sn n t p) (fun ω t ↦ Xn' n t ω) PM (Pn n) := by
    have hOne : IdentDistrib (Sn n 1) (Xn' n 1) PM (Pn n) := by
      refine ⟨(hSnm n 1).aemeasurable, (hXn'm n 1).aemeasurable, ?_⟩
      rw [(hSn n).hasLaw_one.map_eq, (hXn' n).hasLaw_one.map_eq,
        compoundPoisson_smul_paddedProbability C (νn n) (hCνn n)]
    exact identDistrib_of_isLevyProcess_of_identDistrib_one (hSnm n) (hSn n).toIsLevyProcess
      (hXn'm n) (hXn' n).toIsLevyProcess hOne
  have hXnXn'path (n : ℕ) : IdentDistrib (fun ω t ↦ Xn n t ω) (fun ω t ↦ Xn' n t ω) (Pn n) (Pn n) := by
    have hrc : ∀ᵐ ω ∂(Pn n), IsRightContinuous fun t ↦ Xn n t ω :=
      (hXn n).isCadlag.mono fun _ hω ↦ hω.isRightContinuous
    have hrc' : ∀ᵐ ω ∂(Pn n), IsRightContinuous fun t ↦ Xn' n t ω :=
      ae_of_all _ fun ω ↦ (hXn'cad n ω).isRightContinuous
    exact identDistrib_path_of_version (hXn'm n) hrc hrc' (hXnXn' n)
  have hSnXn (n : ℕ) : IdentDistrib (fun p t ↦ Sn n t p) (fun ω t ↦ Xn n t ω) PM (Pn n) :=
    (hSnXn' n).trans (hXnXn'path n).symm
  obtain ⟨Ω', mΩ', P', π, W, hP', hπ, hsurj, hWmodel, hae, htim⟩ :=
    exists_extension_of_compoundPoisson_coupling_model C qn hX'm (ae_of_all _ hX'cad)
      hSnm hSm hSn hconv hSX'.symm
  have hXX'ae := hπ.quasiMeasurePreserving.ae
    (ae_eq_of_forall_ae_eq_of_isRightContinuous hXrc hX'rc hXX')
  have haeX : ∀ᵐ ω ∂P', ∀ t, Tendsto (fun n ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ) atTop (𝓝 0) := by
    filter_upwards [hae, hXX'ae] with ω hω hXeq
    intro t
    simpa only [hXeq] using hω t
  have htimX : ∀ t, TendstoInMeasure P' (fun n ω ↦ ⨆ s ≤ t, ‖W n s ω - X s (π ω)‖ₑ)
      atTop fun _ ↦ 0 := by
    intro t
    refine (htim t).congr (fun n ↦ ?_) (EventuallyEq.refl _ _)
    filter_upwards [hXX'ae] with ω hXeq
    simp only [hXeq]
  refine ⟨Ω', mΩ', P', π, W, hP', hπ, hsurj, ?_, haeX, htimX⟩
  intro n
  exact (hWmodel n).trans (hSnXn n)

end Kallenberg.Internal.LevyProcesses
