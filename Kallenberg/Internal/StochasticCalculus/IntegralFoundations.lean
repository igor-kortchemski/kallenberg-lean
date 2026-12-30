/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.MartingaleTerminalValues
public import Kallenberg.Internal.StochasticCalculus.SquareIntegrableCompleteness
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.OptionalSampling
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Process.Stopping

/-! # Foundations for the stochastic integral

Optional-time measurability, covariation algebra, Cauchy estimates for continuous `L²`
martingales, and the uniqueness criterion `eq_of_forall_isCovariation` for the stochastic integral.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

set_option linter.style.longFile 0

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The value at an optional time of an adapted right-continuous real process is measurable for
the σ-field at that time. -/
lemma measurable_stoppedValue_ambientSpace_of_isRightContinuous
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable[hρ.ambientSpace] (stoppedValue X ρ) := by
  have hprog := isStronglyProgressive_of_isRightContinuous hX hrc
  have hmeas : Measurable[hρ.measurableSpace] (stoppedValue X ρ) :=
    measurable_stoppedValue hprog hρ
  have hle : hρ.measurableSpace ≤ hρ.ambientSpace := by
    rw [Kallenberg.measurableSpace_eq_ambientSpace_inf]
    exact inf_le_left
  exact Measurable.mono hmeas hle le_rfl

/-- For a two-valued optional time `σ` with values `s ≤ t`, the event `{σ = s}` belongs to the
σ-field at `σ`. -/
private lemma measurableSet_low_of_two_valued_ambientSpace
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {s t : ℝ≥0} (hst : s ≤ t)
    (hval : ∀ ω, σ ω = (s : WithTop ℝ≥0) ∨ σ ω = (t : WithTop ℝ≥0)) :
    MeasurableSet[hσ.ambientSpace] {ω | σ ω = (s : WithTop ℝ≥0)} := by
  classical
  have hBeq : {ω : Ω | σ ω = (s : WithTop ℝ≥0)} = {ω | σ ω ≤ (s : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h; rw [h]
    · intro h
      rcases hval ω with h' | h'
      · exact h'
      · rw [h'] at h
        have hts : t ≤ s := WithTop.coe_le_coe.1 h
        have hts' : t = s := le_antisymm hts hst
        rwa [← hts']
  refine ⟨?_, fun v => ?_⟩
  · rw [hBeq]
    exact 𝓕.le s _ (hσ s)
  · rw [hBeq]
    have hset : {ω : Ω | σ ω ≤ (s : WithTop ℝ≥0)} ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)}
        = {ω | σ ω ≤ ((min s v : ℝ≥0) : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, WithTop.coe_min]
      constructor
      · rintro ⟨h1, h2⟩; exact le_min h1 h2
      · intro h; exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
    rw [hset]
    exact 𝓕.mono (min_le_right _ _) _ (hσ (min s v))

/-- A two-valued optional time `σ : Ω → ℝ≥0` can be written as `s` on a set `B ∈ 𝓕 s` and `t` on
the complement, with `s ≤ t`. -/
lemma exists_two_valued_of_encard_le_two (hΩ : Nonempty Ω) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hcard : (Set.range σ).encard ≤ 2) :
    ∃ s t : ℝ≥0, s ≤ t ∧ ∃ B : Set Ω, MeasurableSet[𝓕 s] B ∧
      ∀ ω, (ω ∈ B → σ ω = s) ∧ (ω ∉ B → σ ω = t) := by
  classical
  have hfin : (Set.range σ).Finite := Set.finite_of_encard_le_coe hcard
  let S : Finset ℝ≥0 := hfin.toFinset
  have hS (x : ℝ≥0) : x ∈ S ↔ ∃ ω, σ ω = x := by
    simp [S]
  have hSne : S.Nonempty := by
    obtain ⟨ω⟩ := hΩ
    exact ⟨σ ω, (hS _).2 ⟨ω, rfl⟩⟩
  have hScard : S.card ≤ 2 := by
    have h := hfin.encard_eq_coe_toFinset_card
    change (Set.range σ).encard = (S.card : ℕ∞) at h
    rw [h] at hcard
    exact_mod_cast hcard
  let s : ℝ≥0 := S.min' hSne
  let t : ℝ≥0 := S.max' hSne
  have hst : s ≤ t := S.min'_le_max' hSne
  have hsS : s ∈ S := S.min'_mem hSne
  have htS : t ∈ S := S.max'_mem hSne
  refine ⟨s, t, hst, {ω | σ ω = s}, ?_, ?_⟩
  · have hset : {ω : Ω | σ ω = s} = {ω : Ω | (σ ω : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h; rw [h]
      · intro h
        have hle : σ ω ≤ s := WithTop.coe_le_coe.1 h
        have hmem : σ ω ∈ S := (hS _).2 ⟨ω, rfl⟩
        have hmin : s ≤ σ ω := S.min'_le _ hmem
        exact le_antisymm hle hmin
    rw [hset]
    exact hσ s
  · intro ω
    constructor
    · intro h; exact h
    · intro hω
      have hmem : σ ω ∈ S := (hS _).2 ⟨ω, rfl⟩
      have hle : σ ω ≤ t := S.le_max' _ hmem
      by_contra hne
      have hlt : σ ω < t := lt_of_le_of_ne hle hne
      have hsle : s ≤ σ ω := S.min'_le _ hmem
      have hslt : s < σ ω := lt_of_le_of_ne hsle (Ne.symm hω)
      have h3 : ({s, σ ω, t} : Finset ℝ≥0).card = 3 := by
        simp [ne_of_lt hslt, ne_of_lt hlt, ne_of_lt (hslt.trans hlt)]
      have hle3 : ({s, σ ω, t} : Finset ℝ≥0).card ≤ S.card := by
        refine Finset.card_le_card ?_
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsS
        · exact hmem
        · exact htS
      omega

/-- The event `{σ ≤ u}` belongs to the σ-field at an optional time `σ`. -/
lemma measurableSet_le_ambientSpace {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ)
    (u : ℝ≥0) : MeasurableSet[hσ.ambientSpace] {ω | σ ω ≤ (u : WithTop ℝ≥0)} := by
  refine ⟨𝓕.le u _ (hσ u), fun v ↦ ?_⟩
  have hset : {ω | σ ω ≤ (u : WithTop ℝ≥0)} ∩ {ω | σ ω ≤ (v : WithTop ℝ≥0)} =
      {ω | σ ω ≤ ((min u v : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, WithTop.coe_min]
    constructor
    · rintro ⟨h1, h2⟩; exact le_min h1 h2
    · intro h; exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  rw [hset]
  exact 𝓕.mono (min_le_right _ _) _ (hσ (min u v))

/-- If `σ ω ≤ u`, the stopped process at time `u` equals the stopped value at `σ`. -/
lemma stoppedProcess_eq_stoppedValue_of_le {X : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0}
    {u : ℝ≥0} {ω : Ω} (h : σ ω ≤ (u : WithTop ℝ≥0)) :
    stoppedProcess X σ u ω = stoppedValue X σ ω := by
  simp only [stoppedProcess, stoppedValue]
  rw [min_eq_right h]

/-- Two measures without mass at `0` that agree on all intervals `(0, t]` are equal. -/
private lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs ↦ hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The real-valued measure of `(0, t]` under the path measure of an increasing path. -/
private lemma toReal_pathMeasure_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a)
    (h0 : a 0 = 0) (t : ℝ≥0) :
    (pathMeasure a (Set.Ioc 0 t)).toReal = a t := by
  rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).1, h0, sub_zero, ENNReal.toReal_ofReal]
  rw [← h0]
  exact ha zero_le

/-- The path measure of a path stopped at `c` is the restriction of the path measure to `[0, c]`. -/
private lemma pathMeasure_stoppedProcess {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : IsRightContinuous a)
    (h0 : a 0 = 0) (c : ℝ≥0) :
    pathMeasure (fun t ↦ a (min t c)) = (pathMeasure a).restrict (Set.Iic c) := by
  have h1 (t : ℝ≥0) : (pathMeasure a).restrict (Set.Iic c) (Set.Ioc 0 t) =
      pathMeasure a (Set.Ioc 0 (min t c)) := by
    rw [Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
  have h2 := (pathMeasure_toReal_measure_Ioc (ν := (pathMeasure a).restrict (Set.Iic c))
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self (pathMeasure_singleton_zero ha hac))
    fun t ↦ by rw [h1]; exact (pathMeasure_lt_top ha hac _).ne).2.2
  simp only [h1, toReal_pathMeasure_Ioc ha hac h0] at h2
  exact h2

/-- The increasing integral against a stopped increasing integrator is the integral up to the
stopping time. -/
lemma increasingIntegral_stoppedProcess {W : ℝ≥0 → Ω → ℝ≥0∞} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {τ : Ω → WithTop ℝ≥0} (hmono : Monotone fun t ↦ A t ω) (hrc : IsRightContinuous fun t ↦ A t ω)
    (h0 : A 0 ω = 0) {c : ℝ≥0} (hτ : τ ω = (c : WithTop ℝ≥0)) (t : ℝ≥0) :
    increasingIntegral W (stoppedProcess A τ) t ω =
      increasingIntegral W A (min t c) ω := by
  simp only [increasingIntegral]
  have hpath : (fun s : ℝ≥0 ↦ stoppedProcess A τ s ω) = fun s ↦ A (min s c) ω := by
    funext s
    simp only [stoppedProcess, hτ]
    rw [untopA_min_coe s c]
  rw [hpath]
  rw [show (∫⁻ s in Set.Ioc 0 t, W s ω ∂pathMeasure (fun r : ℝ≥0 ↦ A (min r c) ω)) =
      ∫⁻ s in Set.Ioc 0 t, W s ω ∂(pathMeasure (fun r : ℝ≥0 ↦ A r ω)).restrict (Set.Iic c) from by
        rw [pathMeasure_stoppedProcess (a := fun r : ℝ≥0 ↦ A r ω) hmono hrc h0 c]]
  have hmeas : ((pathMeasure (fun r : ℝ≥0 ↦ A r ω)).restrict (Set.Iic c)).restrict (Set.Ioc 0 t) =
      (pathMeasure (fun r : ℝ≥0 ↦ A r ω)).restrict (Set.Ioc 0 (min t c)) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic]
  rw [hmeas]

end Basic

section CovariationAlgebra

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The difference of two continuous local martingales is a continuous local martingale. -/
lemma IsContinuousLocalMartingale.sub (h𝓕 : 𝓕.IsCompleteFor P) {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω - N t ω := by
  have h := IsContinuousLocalMartingale.add h𝓕 hM (IsContinuousLocalMartingale.const_mul hN (-1))
  have hfun : (fun t ω ↦ M t ω + (-1) * N t ω) = fun t ω ↦ M t ω - N t ω := by
    funext t ω; ring
  rw [hfun] at h
  exact h

/-- Linearity of the chosen covariation in the second argument, up to indistinguishability. -/
lemma covariation_linear_right_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M N₁ N₂ : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN₁ : IsContinuousLocalMartingale 𝓕 P N₁) (hN₂ : IsContinuousLocalMartingale 𝓕 P N₂) (a b : ℝ) :
    Indistinguishable P (covariation 𝓕 P M (fun t ω ↦ a * N₁ t ω + b * N₂ t ω))
      (fun t ω ↦ a * covariation 𝓕 P M N₁ t ω + b * covariation 𝓕 P M N₂ t ω) := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ a * N₁ t ω + b * N₂ t ω
  have hL : IsContinuousLocalMartingale 𝓕 P L :=
    IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hN₁ a)
      (IsContinuousLocalMartingale.const_mul hN₂ b)
  have hlin : IsCovariation 𝓕 P M L
      (fun t ω ↦ a * covariation 𝓕 P M N₁ t ω + b * covariation 𝓕 P M N₂ t ω) :=
    isCovariation_linear_right h𝓕 hM hN₁ hN₂
      (isCovariation_covariation h𝓕 hM hN₁).1 (isCovariation_covariation h𝓕 hM hN₂).1 a b
  have hchosen := (isCovariation_covariation h𝓕 hM hL).1
  exact (isCovariation_unique h𝓕 hM hL hlin hchosen).symm

/-- Stopping the chosen covariation in the second argument at an optional time. -/
lemma covariation_stopped_right_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Indistinguishable P (covariation 𝓕 P M (stoppedProcess N τ))
      (stoppedProcess (covariation 𝓕 P M N) τ) := by
  have hNτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess N τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hN hτ
  have hC := (isCovariation_covariation h𝓕 hM hN).1
  have hCτ : IsCovariation 𝓕 P M (stoppedProcess N τ) (stoppedProcess (covariation 𝓕 P M N) τ) := by
    have h1 := (isCovariation_stoppedProcess h𝓕 hN hM (isCovariation_comm.1 hC) hτ).1
    exact isCovariation_comm.1 h1
  have hchosen := (isCovariation_covariation h𝓕 hM hNτ).1
  exact isCovariation_unique h𝓕 hM hNτ hchosen hCτ

/-- The chosen covariation of two indistinguishable processes is indistinguishable. -/
lemma covariation_congr_right (h𝓕 : 𝓕.IsCompleteFor P)
    {M N N' : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hNN' : Indistinguishable P N N') :
    Indistinguishable P (covariation 𝓕 P M N) (covariation 𝓕 P M N') := by
  have hN' : IsContinuousLocalMartingale 𝓕 P N' := IsContinuousLocalMartingale.congr h𝓕 hN hNN'
  have hC : IsCovariation 𝓕 P M N' (covariation 𝓕 P M N) :=
    IsCovariation.congr h𝓕 (isCovariation_covariation h𝓕 hM hN).1
      (Indistinguishable.refl P M) hNN' (Indistinguishable.refl P (covariation 𝓕 P M N))
  exact (isCovariation_unique h𝓕 hM hN' (isCovariation_covariation h𝓕 hM hN').1 hC).symm

omit [IsProbabilityMeasure P] in
/-- Finite-variation integrals with respect to indistinguishable integrators agree. -/
lemma finiteVariationIntegral_congr_of_indistinguishable {X Y V : ℝ≥0 → Ω → ℝ}
    (hXY : Indistinguishable P X Y) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V X t ω = finiteVariationIntegral V Y t ω :=
  (pathMeasure_congr_of_indistinguishable hXY).2.2 V

/-- Finite-variation integrals with respect to two versions of the same covariation agree. -/
private lemma finiteVariationIntegral_covariation_congr (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C C' V : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hC : IsCovariation 𝓕 P M N C)
    (hC' : IsCovariation 𝓕 P M N C') :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V C t ω = finiteVariationIntegral V C' t ω :=
  finiteVariationIntegral_congr_of_indistinguishable (isCovariation_unique h𝓕 hM hN hC hC')

omit [IsProbabilityMeasure P] in
/-- The finite-variation integral is linear in the integrator. -/
lemma finiteVariationIntegral_add_integrator {A B V : ℝ≥0 → Ω → ℝ}
    (hA : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hAc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω)
    (hB : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ B t ω) Set.univ)
    (hBc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ B t ω)
    (hVmeas : ∀ ω, Measurable fun s ↦ V s ω)
    (hVfin : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) < ∞ ∧
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ B s ω) < ∞) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V (fun t ω ↦ A t ω + B t ω) t ω =
      finiteVariationIntegral V A t ω + finiteVariationIntegral V B t ω := by
  filter_upwards [hA, hAc, hB, hBc, hVfin] with ω hAω hAcω hBω hBcω hVω t
  have hVA : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure (fun s ↦ A s ω)) :=
    integrableOn_of_lintegral_lt_top (hVmeas ω) (hVω t).1
  have hVB : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure (fun s ↦ B s ω)) :=
    integrableOn_of_lintegral_lt_top (hVmeas ω) (hVω t).2
  exact pathIntegral_add_integrator hAω hAcω hBω hBcω hVA hVB

omit [IsProbabilityMeasure P] in
/-- The finite-variation integral is homogeneous in the integrator. -/
lemma finiteVariationIntegral_const_mul_integrator {A V : ℝ≥0 → Ω → ℝ} (c : ℝ)
    (hA : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hAc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ A t ω) :
    ∀ᵐ ω ∂P, ∀ t, finiteVariationIntegral V (fun t ω ↦ c * A t ω) t ω =
      c * finiteVariationIntegral V A t ω := by
  filter_upwards [hA, hAc] with ω hAω hAcω t
  exact pathIntegral_const_mul_integrator c (fun s ↦ V s ω) hAω hAcω t

end CovariationAlgebra

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Two continuous local martingales which are both `0` at time `0` almost surely and have the
same covariation relation with every continuous local martingale are indistinguishable. -/
theorem eq_of_forall_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsContinuousLocalMartingale 𝓕 P I) (hI' : IsContinuousLocalMartingale 𝓕 P I')
    (hI0 : ∀ᵐ ω ∂P, I 0 ω = 0) (hI'0 : ∀ᵐ ω ∂P, I' 0 ω = 0)
    (h : ∀ N C : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsCovariation 𝓕 P I N C →
      IsCovariation 𝓕 P I' N C) :
    Indistinguishable P I I' := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω - I' t ω
  have hD : IsContinuousLocalMartingale 𝓕 P D := IsContinuousLocalMartingale.sub h𝓕 hI hI'
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hI0, hI'0] with ω h1 h2
    simp [D, h1, h2]
  obtain ⟨C, hC, -⟩ := exists_isCovariation h𝓕 hI hD
  have hC' : IsCovariation 𝓕 P I' D C := h D C hD hC
  have hlin : IsCovariation 𝓕 P (fun t ω ↦ 1 * I t ω + (-1) * I' t ω) D
      (fun t ω ↦ 1 * C t ω + (-1) * C t ω) :=
    isCovariation_linear h𝓕 hI hI' hD hC hC' 1 (-1)
  have hzero : IsCovariation 𝓕 P D D (fun _ _ ↦ 0) := by
    have hDfun : (fun t ω ↦ 1 * I t ω + (-1) * I' t ω) = D := by
      funext t ω; simp only [D, one_mul, neg_one_mul]; ring
    have hCfun : (fun t ω ↦ 1 * C t ω + (-1) * C t ω) = fun _ _ ↦ (0 : ℝ) := by
      funext t ω; ring
    rwa [hDfun, hCfun] at hlin
  have hsq := lintegral_sq_le_of_covariation h𝓕 hD hD0 hzero
  have htermin : ∫⁻ ω, terminalValue (fun _ _ => (0 : ℝ)) ω ∂P = 0 := by
    simp [terminalValue]
  have hzero_lintegral : ∫⁻ ω, (totalSup D ω) ^ 2 ∂P = 0 := by
    refine le_antisymm ?_ (by simp)
    have h2 := hsq.2
    rw [htermin, mul_zero] at h2
    exact h2
  have hmeas : AEMeasurable (fun ω => (totalSup D ω) ^ 2) P :=
    (aemeasurable_totalSup D
      (fun t => ((hD.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hD.continuous.mono fun ω h => h.isRightContinuous)).pow_const 2
  have htot_ae : ∀ᵐ ω ∂P, totalSup D ω = 0 := by
    have h := (lintegral_eq_zero_iff' hmeas).1 hzero_lintegral
    filter_upwards [h] with ω hω
    simpa [pow_two, mul_eq_zero] using hω
  filter_upwards [htot_ae] with ω hω t
  have hle : ‖D t ω‖ₑ ≤ totalSup D ω := le_iSup (fun s ↦ ‖D s ω‖ₑ) t
  rw [hω] at hle
  have hzero_enorm : ‖D t ω‖ₑ = 0 := le_antisymm hle (by simp)
  have hDzero : D t ω = 0 := by
    by_contra hne
    have hpos : 0 < ‖D t ω‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_pos.2 (abs_pos.2 hne)
    exact hpos.ne' hzero_enorm
  exact sub_eq_zero.1 hDzero

section Progressive

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The squared extended norm of a progressive process is progressive. -/
private lemma isProgressive_enorm_sq {V : ℝ≥0 → Ω → ℝ} (hV : IsProgressive 𝓕 V) :
    IsProgressive 𝓕 (fun s ω ↦ ‖V s ω‖ₑ ^ 2) := by
  have hnr : IsProgressive 𝓕 (fun s ω ↦ ‖V s ω‖) := hV.norm
  intro t
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      (fun p : Set.Iic t × Ω => ENNReal.ofReal ‖V p.1 p.2‖) :=
    (hnr t).ennreal_ofReal
  have h2 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      (fun p : Set.Iic t × Ω => (ENNReal.ofReal ‖V p.1 p.2‖) ^ 2) := h1.pow_const 2
  convert h2 using 1
  funext p
  simp [Real.enorm_eq_ofReal_abs]

/-- The squared extended norm of a strongly progressive process is strongly progressive. -/
lemma isStronglyProgressive_enorm_sq {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) :
    IsStronglyProgressive 𝓕 (fun s ω ↦ ‖V s ω‖ₑ ^ 2) :=
  (isProgressive_enorm_sq hV.isProgressive).isStronglyProgressive

end Progressive

section L2Martingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- A process of `𝓜²` is a continuous local martingale. -/
lemma isL2BoundedContinuousMartingale_isContinuousLocalMartingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M) :
    IsContinuousLocalMartingale 𝓕 P M :=
  ⟨isLocalMartingale_of_martingale hM.martingale, hM.continuous⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Every time value of a process of `𝓜²` is in `L²`. -/
lemma isL2BoundedContinuousMartingale_memLp
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M) (t : ℝ≥0) :
    MemLp (M t) 2 P :=
  lt_of_le_of_lt (le_iSup (fun s ↦ eLpNorm (M s) 2 P) t) hM.bounded

/-- The exponents `2`, `2`, `1` are a Hölder triple. -/
private local instance integHolderTripleTwoTwo : ENNReal.HolderTriple (2 : ℝ≥0∞) (2 : ℝ≥0∞) 1 where
  inv_add_inv_eq_inv := by
    simpa using ENNReal.inv_two_add_inv_two

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Products of two processes of `𝓜²` are integrable at each time. -/
lemma isL2BoundedContinuousMartingale_integrable_mul
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M)
    (hN : IsL2BoundedContinuousMartingale 𝓕 P N) (t : ℝ≥0) :
    Integrable (fun ω ↦ M t ω * N t ω) P :=
  (isL2BoundedContinuousMartingale_memLp hM t).integrable_mul
    (isL2BoundedContinuousMartingale_memLp hN t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The zero process is in `𝓜²`. -/
lemma isL2BoundedContinuousMartingale_zero :
    IsL2BoundedContinuousMartingale 𝓕 P (fun _ _ => (0 : ℝ)) := by
  refine ⟨martingale_zero ℝ 𝓕 P, ?_, ?_, ?_⟩
  · exact ae_of_all _ fun _ => continuous_const
  · exact ae_of_all _ fun _ => rfl
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) ENNReal.zero_lt_top
    show eLpNorm (0 : Ω → ℝ) 2 P ≤ 0
    simp

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A sum of two processes of `𝓜²` is in `𝓜²`. -/
lemma isL2BoundedContinuousMartingale_add {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) (hN : IsL2BoundedContinuousMartingale 𝓕 P N) :
    IsL2BoundedContinuousMartingale 𝓕 P (fun t ω ↦ M t ω + N t ω) := by
  refine ⟨hM.martingale.add hN.martingale, ?_, ?_, ?_⟩
  · filter_upwards [hM.continuous, hN.continuous] with ω h1 h2
    exact h1.add h2
  · filter_upwards [hM.zero, hN.zero] with ω h1 h2
    simp [h1, h2]
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.add_lt_top.2 ⟨hM.bounded, hN.bounded⟩)
    calc eLpNorm (fun ω ↦ M t ω + N t ω) 2 P
        ≤ eLpNorm (M t) 2 P + eLpNorm (N t) 2 P := eLpNorm_add_le (by norm_num)
      _ ≤ (⨆ s, eLpNorm (M s) 2 P) + (⨆ s, eLpNorm (N s) 2 P) :=
          add_le_add (le_iSup (fun s ↦ eLpNorm (M s) 2 P) t) (le_iSup (fun s ↦ eLpNorm (N s) 2 P) t)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A scalar multiple of a process of `𝓜²` is in `𝓜²`. -/
lemma isL2BoundedContinuousMartingale_smul {M : ℝ≥0 → Ω → ℝ}
    (hM : IsL2BoundedContinuousMartingale 𝓕 P M) (c : ℝ) :
    IsL2BoundedContinuousMartingale 𝓕 P (fun t ω ↦ c * M t ω) := by
  refine ⟨hM.martingale.smul c, ?_, ?_, ?_⟩
  · filter_upwards [hM.continuous] with ω h
    exact h.const_mul c
  · filter_upwards [hM.zero] with ω h
    simp [h]
  · refine lt_of_le_of_lt (iSup_le fun t => ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) hM.bounded)
    calc eLpNorm (fun ω ↦ c * M t ω) 2 P
        = eLpNorm (c • M t) 2 P := rfl
      _ ≤ ‖c‖ₑ * eLpNorm (M t) 2 P := eLpNorm_const_smul_le
      _ ≤ ‖c‖ₑ * ⨆ s, eLpNorm (M s) 2 P :=
          mul_le_mul_right (le_iSup (fun s ↦ eLpNorm (M s) 2 P) t) _

/-- A process of `𝓜²` stopped at an optional time is in `𝓜²`. -/
lemma isL2BoundedContinuousMartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsL2BoundedContinuousMartingale 𝓕 P M)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    IsL2BoundedContinuousMartingale 𝓕 P (stoppedProcess M σ) := by
  refine ⟨martingale_stoppedProcess_of_rc h𝓕 hM.martingale
      (hM.continuous.mono fun ω h => h.isRightContinuous) hσ, ?_, ?_, ?_⟩
  · filter_upwards [hM.continuous] with ω h
    exact continuous_stoppedProcess h σ
  · filter_upwards [hM.zero] with ω h
    rw [stoppedProcess_zero_time, h]
  · obtain ⟨ξ, hξ_mem, hξ_ae, -, -, -, hξ_max⟩ :=
      exists_terminal_of_isL2BoundedContinuousMartingale hM
    have htot_lt : eLpNorm (totalSup M) 2 P < ⊤ :=
      lt_of_le_of_lt hξ_max (ENNReal.mul_lt_top (by simp) hξ_mem)
    refine lt_of_le_of_lt (iSup_le fun t => ?_) htot_lt
    have hmeas : AEStronglyMeasurable (stoppedProcess M σ t) P :=
      ((stronglyAdapted_stoppedProcess_of_rc h𝓕 hM.martingale.stronglyAdapted
        (hM.continuous.mono fun ω h => h.isRightContinuous) hσ t).mono (𝓕.le t)).aestronglyMeasurable
    refine eLpNorm_mono_enorm hmeas fun ω => ?_
    have hle := le_iSup (fun s : ℝ≥0 => ‖M s ω‖ₑ) ((min (t : WithTop ℝ≥0) (σ ω)).untopA)
    simpa [stoppedProcess, totalSup] using hle

omit [𝓕.IsRightContinuous] in
/-- A bounded continuous martingale starting at `0` belongs to `𝓜²`. -/
lemma isL2BoundedContinuousMartingale_of_bounded
    {M : ℝ≥0 → Ω → ℝ} (hMart : Martingale M 𝓕 P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω)
    (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hbd : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ C) :
    IsL2BoundedContinuousMartingale 𝓕 P M := by
  obtain ⟨C, hC⟩ := hbd
  refine ⟨hMart, hc, h0, ?_⟩
  have hle (t : ℝ≥0) : eLpNorm (M t) 2 P ≤ ENNReal.ofReal (max C 0) := by
    have hmeas : AEStronglyMeasurable (M t) P :=
      ((hMart.stronglyAdapted t).mono (𝓕.le t)).aestronglyMeasurable
    have hbound : ∀ᵐ ω ∂P, ‖M t ω‖ ≤ max C 0 := by
      filter_upwards [hC] with ω hω
      rw [Real.norm_eq_abs]
      exact (hω t).trans (le_max_left C 0)
    have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := P) hmeas hbound
    simpa using h
  refine lt_of_le_of_lt (iSup_le hle) ENNReal.ofReal_lt_top

end L2Martingales

section CauchyEstimate

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Cauchy's bound for the Stieltjes integral `V · [M, N]` up to time `n`: its `L¹` norm is at
most the product of the `L²` norms of `V` against `[M]` and of the terminal value of `[N]`. -/
lemma lintegral_enorm_finiteVariationIntegral_le
    (h𝓕 : 𝓕.IsCompleteFor P)
    {M N C Q R : ℝ≥0 → Ω → ℝ} (t : ℝ≥0) {V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hC : IsCovariation 𝓕 P M N C) (hQ : IsCovariation 𝓕 P M M Q)
    (hR : IsCovariation 𝓕 P N N R)
    (hVprog : IsStronglyProgressive 𝓕 V) (hVint : IsVariationIntegrand 𝓕 P C V) :
    ∫⁻ ω, ‖finiteVariationIntegral V C t ω‖ₑ ∂P ≤
      (∫⁻ ω, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, terminalValue R ω ∂P) ^ (1 / 2 : ℝ) := by
  let X : Ω → ℝ≥0∞ := fun ω ↦ increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω
  let Y : Ω → ℝ≥0∞ := fun ω ↦ increasingIntegral (fun _ _ ↦ (1 : ℝ≥0∞)) R t ω
  have hVsec : ∀ ω, Measurable fun s : ℝ≥0 ↦ V s ω :=
    fun ω ↦ measurable_section_of_isStronglyProgressive hVprog ω
  have hCv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ :=
    hC.hasLocallyFiniteVariation
  have hCrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ C t ω :=
    hC.continuous.mono fun ω h ↦ h.isRightContinuous
  have hpoint : ∀ᵐ ω ∂P,
      ‖finiteVariationIntegral V C t ω‖ₑ ≤
        ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) := by
    filter_upwards [hCv, hCrc, hVint.lt_top] with ω hCvω hCrcω hVfinω
    have hInt : IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure (fun s ↦ C s ω)) :=
      integrableOn_of_lintegral_lt_top (hVsec ω) (hVfinω t)
    have h := iSup_enorm_pathIntegral_le (x := fun s ↦ C s ω) (v := fun s ↦ V s ω)
      (t := t) hCvω hCrcω hInt
    have hle : ‖finiteVariationIntegral V C t ω‖ₑ ≤
        ⨆ s ≤ t,
          ‖pathIntegral (fun s ↦ V s ω) (fun s ↦ C s ω) s‖ₑ :=
      le_iSup₂ (f := fun s (_ : s ≤ t) ↦
        ‖pathIntegral (fun s ↦ V s ω) (fun s ↦ C s ω) s‖ₑ) t le_rfl
    exact hle.trans h
  have hcauchy : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) ≤
        (increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω *
          increasingIntegral (fun _ _ ↦ (1 : ℝ≥0∞)) R t ω) ^ (1 / 2 : ℝ) := by
    have h := ae_lintegral_enorm_mul_le h𝓕 hM hN hC hQ hR
      (U := V) (V := fun _ _ ↦ (1 : ℝ))
      (IsStronglyProgressive.measurable_uncurry hVprog) measurable_const
    filter_upwards [h] with ω hω t
    simpa only [mul_one, enorm_one, one_pow] using hω t
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    (isCovariation_self_monotone h𝓕 hN).1 R hR
  have hRrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ R t ω :=
    hR.continuous.mono fun ω h ↦ h.isRightContinuous
  have hYle : ∀ᵐ ω ∂P, Y ω ≤ terminalValue R ω := by
    filter_upwards [hRmono, hRrc, hR.zero] with ω hmono hrc hzero
    have hYeq : Y ω = ENNReal.ofReal (R t ω - R 0 ω) :=
      increasingIntegral_one (A := R) (ω := ω) hmono hrc t
    calc Y ω = ENNReal.ofReal (R t ω - R 0 ω) := hYeq
      _ = ENNReal.ofReal (R t ω) := by rw [hzero, sub_zero]
      _ ≤ terminalValue R ω := le_iSup (fun t : ℝ≥0 ↦ ENNReal.ofReal (R t ω)) t
  have hXmeas : AEMeasurable X P := by
    have hQad : Adapted 𝓕 Q :=
      (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hQ).adapted
    have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω :=
      (isCovariation_self_monotone h𝓕 hM).1 Q hQ
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQad hQmono hQ.continuous
      (isStronglyProgressive_enorm_sq hVprog)).1 t
    exact ((h.mono (𝓕.le t) le_rfl).aemeasurable)
  have hYmeas : AEMeasurable Y P := by
    have hRad : Adapted 𝓕 R :=
      (stronglyAdapted_of_isCovariation hN.stronglyAdapted hN.stronglyAdapted hR).adapted
    have h := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hRad hRmono hR.continuous
      (isStronglyProgressive_const 𝓕 (1 : ℝ≥0∞))).1 t
    exact ((h.mono (𝓕.le t) le_rfl).aemeasurable)
  have hYlintegral : ∫⁻ ω, Y ω ∂P ≤ ∫⁻ ω, terminalValue R ω ∂P :=
    lintegral_mono_ae hYle
  have hholder : ∫⁻ ω, (X ω * Y ω) ^ (1 / 2 : ℝ) ∂P ≤
      (∫⁻ ω, X ω ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, Y ω ∂P) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := P) (f := X) (g := Y) hXmeas hYmeas
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have hEq : (fun ω ↦ X ω ^ (1 / 2 : ℝ) * Y ω ^ (1 / 2 : ℝ)) =
        fun ω ↦ (X ω * Y ω) ^ (1 / 2 : ℝ) := by
      funext ω
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rwa [hEq] at h
  have hYpow : (∫⁻ ω, Y ω ∂P) ^ (1 / 2 : ℝ) ≤ (∫⁻ ω, terminalValue R ω ∂P) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hYlintegral (by norm_num)
  calc ∫⁻ ω, ‖finiteVariationIntegral V C t ω‖ₑ ∂P
      ≤ ∫⁻ ω, (∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
          ∂pathVariationMeasure (fun s ↦ C s ω)) ∂P :=
        lintegral_mono_ae hpoint
    _ ≤ ∫⁻ ω, (X ω * Y ω) ^ (1 / 2 : ℝ) ∂P :=
        lintegral_mono_ae (hcauchy.mono fun ω hω ↦ hω t)
    _ ≤ (∫⁻ ω, X ω ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, Y ω ∂P) ^ (1 / 2 : ℝ) := hholder
    _ ≤ (∫⁻ ω, X ω ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, terminalValue R ω ∂P) ^ (1 / 2 : ℝ) :=
        mul_le_mul_right hYpow _

end CauchyEstimate

end Uniqueness

end Kallenberg.Internal.StochasticCalculus
