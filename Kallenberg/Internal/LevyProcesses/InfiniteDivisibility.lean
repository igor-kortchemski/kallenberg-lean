/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Internal.Feller.LevyProcessExistence
public import Kallenberg.Internal.Feller.LevyProcessChecks
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Topology.Instances.Real.Lemmas
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.RationalTimes

/-! # Infinitely divisible laws and Lévy processes; the law of a process from that of its value at time 1

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.LevyItoRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### The law of a process from its increments -/

private lemma orderEmbWithZero_monotone (I : Finset ℝ≥0) :
    Monotone (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => exact zero_le
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      exfalso
      have h : i'.succ ≤ (0 : Fin (I.card + 1)) := hij
      exact Fin.succ_ne_zero i' (Fin.le_zero_iff.mp h)
    | succ j' =>
      have h : i'.succ ≤ j'.succ := hij
      exact (I.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.mp h)

/-- The continuous linear map sending a vector of increments to the vector of its partial sums at
the times of a finite set `I` of nonnegative times. -/
private noncomputable def cumSumMap {d : ℕ} (I : Finset ℝ≥0) :
    (Fin I.card → EuclideanSpace ℝ (Fin d)) →L[ℝ] (I → EuclideanSpace ℝ (Fin d)) :=
  { toFun x i := ∑ j ≤ (I.orderIsoOfFin rfl).symm i, x j
    map_add' x y := by ext i; simp [Finset.sum_add_distrib]
    map_smul' c x := by ext i; simp [Finset.smul_sum]
    cont := by fun_prop }

private lemma restrict_ae_eq_cumSumMap {d : ℕ}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) (I : Finset ℝ≥0) :
    (fun ω => I.restrict (fun t => X t ω)) =ᵐ[P]
      (cumSumMap (d := d) I) ∘
        (fun ω (i : Fin I.card) =>
          X (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl) i.succ) ω -
          X (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl) i.castSucc) ω) := by
  filter_upwards [hzero] with ω hω
  funext i
  simp only [Finset.restrict, Function.comp_apply, cumSumMap, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  change X (i : ℝ≥0) ω = ∑ j ≤ (I.orderIsoOfFin rfl).symm i,
      (X (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl) j.succ) ω -
        X (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl) j.castSucc) ω)
  rw [Fin.sum_Iic_sub _ (fun j => X (Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl) j) ω)]
  have horder : (I.orderEmbOfFin rfl) ((I.orderIsoOfFin rfl).symm i) = (i : ℝ≥0) := by
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp
  simp [hω, horder]

/-- Step for [kallenberg2021], Lemma 16.1 (iii): two measurable processes starting at `0` almost
surely, with independent increments and the same laws of increments, have the same law on the path
space. -/
theorem identDistrib_path_of_increments
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hXm' : ∀ t, Measurable (X' t))
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) (hzero' : ∀ᵐ ω ∂P', X' 0 ω = 0)
    (hinc : HasIndepIncrements X P) (hinc' : HasIndepIncrements X' P')
    (hlaw : ∀ s t, s ≤ t → IdentDistrib (fun ω ↦ X t ω - X s ω)
      (fun ω ↦ X' t ω - X' s ω) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  have hproj : ∀ I : Finset ℝ≥0,
      P'.map (fun ω (i : I) => X' (i : ℝ≥0) ω) =
        P.map (fun ω (i : I) => X (i : ℝ≥0) ω) := by
    intro I
    let τ : Fin (I.card + 1) → ℝ≥0 := Fin.cases (0 : ℝ≥0) (I.orderEmbOfFin rfl)
    let DX : Fin I.card → Ω → EuclideanSpace ℝ (Fin d) :=
      fun i ω => X (τ i.succ) ω - X (τ i.castSucc) ω
    let DX' : Fin I.card → Ω' → EuclideanSpace ℝ (Fin d) :=
      fun i ω => X' (τ i.succ) ω - X' (τ i.castSucc) ω
    have hτmono : Monotone τ := orderEmbWithZero_monotone I
    have hindX : iIndepFun DX P := hinc I.card τ hτmono
    have hindX' : iIndepFun DX' P' := hinc' I.card τ hτmono
    have hDXm : ∀ i, AEMeasurable (DX i) P := fun i =>
      ((hXm (τ i.succ)).sub (hXm (τ i.castSucc))).aemeasurable
    have hDXm' : ∀ i, AEMeasurable (DX' i) P' := fun i =>
      ((hXm' (τ i.succ)).sub (hXm' (τ i.castSucc))).aemeasurable
    have hpiX : P.map (fun ω i => DX i ω) = Measure.pi (fun i : Fin I.card => P.map (DX i)) :=
      hindX.map_fun_eq_pi_map hDXm
    have hpiX' : P'.map (fun ω i => DX' i ω) =
        Measure.pi (fun i : Fin I.card => P'.map (DX' i)) :=
      hindX'.map_fun_eq_pi_map hDXm'
    have hpi : Measure.pi (fun i : Fin I.card => P.map (DX i)) =
        Measure.pi (fun i : Fin I.card => P'.map (DX' i)) := by
      rw [show (fun i : Fin I.card => P.map (DX i)) =
          (fun i : Fin I.card => P'.map (DX' i)) by
        funext i
        exact (hlaw (τ i.castSucc) (τ i.succ) (hτmono (Fin.castSucc_le_succ i))).map_eq]
    have hDXeq : P.map (fun ω i => DX i ω) = P'.map (fun ω i => DX' i ω) := by
      rw [hpiX, hpi, ← hpiX']
    have hmeasL : Measurable (cumSumMap (d := d) I) := (cumSumMap (d := d) I).measurable
    have hmeasDX : Measurable (fun ω i => DX i ω) :=
      measurable_pi_iff.2 fun i => (hXm (τ i.succ)).sub (hXm (τ i.castSucc))
    have hmeasDX' : Measurable (fun ω i => DX' i ω) :=
      measurable_pi_iff.2 fun i => (hXm' (τ i.succ)).sub (hXm' (τ i.castSucc))
    have hmapX : P.map (fun ω (i : I) => X (i : ℝ≥0) ω) =
        (P.map (fun ω i => DX i ω)).map (cumSumMap (d := d) I) := by
      rw [Measure.map_map hmeasL hmeasDX]
      exact Measure.map_congr (restrict_ae_eq_cumSumMap hzero I)
    have hmapX' : P'.map (fun ω (i : I) => X' (i : ℝ≥0) ω) =
        (P'.map (fun ω i => DX' i ω)).map (cumSumMap (d := d) I) := by
      rw [Measure.map_map hmeasL hmeasDX']
      exact Measure.map_congr (restrict_ae_eq_cumSumMap hzero' I)
    calc
      P'.map (fun ω (i : I) => X' (i : ℝ≥0) ω)
          = (P'.map (fun ω i => DX' i ω)).map (cumSumMap (d := d) I) := hmapX'
      _ = (P.map (fun ω i => DX i ω)).map (cumSumMap (d := d) I) := by rw [← hDXeq]
      _ = P.map (fun ω (i : I) => X (i : ℝ≥0) ω) := hmapX.symm
  let Q : ∀ J : Finset ℝ≥0, Measure (∀ j : J, EuclideanSpace ℝ (Fin d)) :=
    fun J => P.map (fun ω (i : J) => X (i : ℝ≥0) ω)
  have : ∀ J : Finset ℝ≥0, IsFiniteMeasure (Q J) := fun _ => inferInstance
  have hμ : IsProjectiveLimit (P.map (fun ω t => X t ω)) Q := by
    intro I
    have hrestrict : I.restrict =
        (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (i : I) => x (i : ℝ≥0)) := rfl
    rw [hrestrict, Measure.map_map (measurable_pi_iff.2 fun i : I => measurable_pi_apply (i : ℝ≥0))
      (measurable_pi_iff.2 hXm)]
    rfl
  have hν : IsProjectiveLimit (P'.map (fun ω t => X' t ω)) Q := by
    intro I
    have hrestrict : I.restrict =
        (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (i : I) => x (i : ℝ≥0)) := rfl
    rw [hrestrict, Measure.map_map (measurable_pi_iff.2 fun i : I => measurable_pi_apply (i : ℝ≥0))
      (measurable_pi_iff.2 hXm')]
    exact hproj I
  have hpath : P.map (fun ω t => X t ω) = P'.map (fun ω t => X' t ω) :=
    IsProjectiveLimit.unique hμ hν
  exact ⟨(measurable_pi_iff.2 hXm).aemeasurable,
    (measurable_pi_iff.2 hXm').aemeasurable, hpath⟩

/-- [kallenberg2021], Lemma 16.1 (iii): the law of a Lévy process, on the space of paths, is
determined by the law of its value at time `1`. -/
theorem identDistrib_of_isLevyProcess_of_identDistrib_one
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hXm' : ∀ t, Measurable (X' t)) (hX' : IsLevyProcess X' P')
    (h : IdentDistrib (X 1) (X' 1) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ X' t ω) P P' := by
  obtain ⟨T, hT, _⟩ := Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hX
  have hT' : HasCharacteristics (P'.map (X' 1)) T := by
    rw [← h.map_eq]
    exact hT
  have h_eval (t : ℝ≥0) : IdentDistrib (X t) (X' t) P P' := by
    refine ⟨(hXm t).aemeasurable, (hXm' t).aemeasurable, ?_⟩
    refine Measure.ext_of_charFun ?_
    funext u
    rw [Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hX hT t u,
      Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hX' hT' t u]
  have h_incr : ∀ s t : ℝ≥0, s ≤ t →
      IdentDistrib (fun ω ↦ X t ω - X s ω) (fun ω ↦ X' t ω - X' s ω) P P' := by
    intro s t hst
    have hXstat : IdentDistrib (fun ω ↦ X t ω - X s ω) (X (t - s)) P P := by
      have hh := hX.hasStationaryIncrements s 0 (t - s)
      rw [add_tsub_cancel_of_le hst] at hh
      have hzeroEq : (fun ω ↦ X (0 + (t - s)) ω - X 0 ω) =ᵐ[P] X (t - s) := by
        filter_upwards [hX.zero] with ω hω
        simp [hω]
      exact hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd hzeroEq)
    have hX'stat : IdentDistrib (fun ω ↦ X' t ω - X' s ω) (X' (t - s)) P' P' := by
      have hh := hX'.hasStationaryIncrements s 0 (t - s)
      rw [add_tsub_cancel_of_le hst] at hh
      have hzeroEq : (fun ω ↦ X' (0 + (t - s)) ω - X' 0 ω) =ᵐ[P'] X' (t - s) := by
        filter_upwards [hX'.zero] with ω hω
        simp [hω]
      exact hh.trans (IdentDistrib.of_ae_eq hh.aemeasurable_snd hzeroEq)
    exact hXstat.trans ((h_eval (t - s)).trans hX'stat.symm)
  exact identDistrib_path_of_increments hXm hXm' hX.zero hX'.zero
    hX.hasIndepIncrements hX'.hasIndepIncrements h_incr

/-! ### Stationary independent increments and convolution powers -/

/-! ### Infinitely divisible laws and Lévy processes -/

private lemma isInfinitelyDivisible_of_exists_stationary_indep_increments
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)}
    (h : ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ (∀ᵐ ω ∂P', X 0 ω = 0) ∧
        HasStationaryIncrements X P' ∧ HasIndepIncrements X P' ∧ IdentDistrib ξ (X 1) P P') :
    (P.map ξ).IsInfinitelyDivisible := by
  obtain ⟨Ω', m', P', X, hP', hXm, hzero, hstat, hindep, hident⟩ := h
  have instP' : IsProbabilityMeasure P' := hP'
  rw [hident.map_eq]
  unfold Measure.IsInfinitelyDivisible
  intro n hn
  refine ⟨P'.map (X ((n : ℝ≥0)⁻¹)), ?_, ?_⟩
  · infer_instance
  · rw [convPower_map_eval_of_stationary_indep (fun t => (hXm t).aemeasurable) hzero hstat hindep
      n ((n : ℝ≥0)⁻¹)]
    have hcancel : (n : ℝ≥0) * (n : ℝ≥0)⁻¹ = 1 := by
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    rw [hcancel]

private lemma exists_isLevyProcess_of_infinitelyDivisible
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P)
    (hdiv : (P.map ξ).IsInfinitelyDivisible) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ IsLevyProcess X P' ∧
        IdentDistrib ξ (X 1) P P' := by
  obtain ⟨T, hT⟩ :=
    (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics (P.map ξ)).mp hdiv
  obtain ⟨Ω', m', P', X, hXm, hXlevy, hT'⟩ :=
    Kallenberg.Internal.Feller.exists_isLevyProcess_hasCharacteristics T
  have instP' : IsProbabilityMeasure P' :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hXlevy).1
  refine ⟨Ω', m', P', X, instP', hXm, hXlevy, hξ, (hXm 1).aemeasurable, ?_⟩
  refine Measure.ext_of_charFun ?_
  funext u
  rw [ProbabilityTheory.HasCharacteristics.charFun_eq hT u,
    ProbabilityTheory.HasCharacteristics.charFun_eq hT' u]

/-- [kallenberg2021], Lemma 16.1 (de Finetti), (i), (ii) and the sentence after them: for a random
vector `ξ` in `ℝᵈ`, there is equivalence between: `ξ` is infinitely divisible; `ξ` has the law of
`X_1` for a process `X` with stationary, independent increments and `X_0 = 0`; the same with `X`
continuous in probability, that is, for a Lévy process `X`. The process is on another probability
space. -/
theorem isInfinitelyDivisible_tfae
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : AEMeasurable ξ P) :
    [(P.map ξ).IsInfinitelyDivisible,
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ (∀ᵐ ω ∂P', X 0 ω = 0) ∧
          HasStationaryIncrements X P' ∧ HasIndepIncrements X P' ∧ IdentDistrib ξ (X 1) P P',
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω')
        (X : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P' ∧ (∀ t, Measurable (X t)) ∧ IsLevyProcess X P' ∧
          IdentDistrib ξ (X 1) P P'].TFAE := by
  tfae_have 1 → 3 := exists_isLevyProcess_of_infinitelyDivisible hξ
  tfae_have 3 → 2 := by
    rintro ⟨Ω', m', P', X, hP', hXm, hXlevy, hident⟩
    exact ⟨Ω', m', P', X, hP', hXm, hXlevy.zero, hXlevy.hasStationaryIncrements,
      hXlevy.hasIndepIncrements, hident⟩
  tfae_have 2 → 1 := isInfinitelyDivisible_of_exists_stationary_indep_increments
  tfae_finish

/-! ### Lévy processes in the nonnegative orthant -/

private theorem convPower_ae_mem_nonnegOrthant {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [zero_mem_nonnegOrthant]
  | succ n ih =>
      have instFin : IsFiniteMeasure (ν.convPower n) :=
        Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2)
        (μ := (ν.convPower n).prod ν)
        (by fun_prop) (by simpa using measurableSet_nonnegOrthant d)]
      rw [Measure.ae_prod_iff_ae_ae
        ((measurableSet_nonnegOrthant d).preimage
          (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
            p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hν] with y hy
      exact add_mem_nonnegOrthant hx hy

private lemma convPower_measure_neg_coord_ge {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ]
    (n : ℕ) (hn : 1 ≤ n) (i : Fin d) :
    (ρ {x | x i < 0}) ^ n ≤ (ρ.convPower n) {x | x i < 0} := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | x i < 0}
  have hA : MeasurableSet A := by
    change MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i < 0}
    exact (isOpen_lt (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d => ℝ) i)
      continuous_const).measurableSet
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction k with
  | zero =>
      change ρ A ^ 1 ≤ (ρ.convPower 1) A
      rw [pow_one]
      simp [Measure.convPower]
  | succ k ih =>
      have ih' : ρ A ^ (k + 1) ≤ (ρ.convPower (k + 1)) A := ih
      have instFin : IsFiniteMeasure (ρ.convPower (k + 1)) :=
        Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower ρ (k + 1)
      change ρ A ^ (k + 2) ≤ (ρ.convPower (k + 1)).conv ρ A
      rw [Measure.conv, Measure.map_apply (by fun_prop) hA]
      have hBsub : {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ A ∧ p.2 ∈ A} ⊆
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ⁻¹' A := by
        intro p hp
        change (p.1 + p.2) i < 0
        simp only [PiLp.add_apply]
        exact add_neg hp.1 hp.2
      calc
        ρ A ^ (k + 2) = ρ A ^ (k + 1) * ρ A := by rw [pow_succ]
        _ ≤ (ρ.convPower (k + 1)) A * ρ A := by gcongr
        _ = ((ρ.convPower (k + 1)).prod ρ) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ A ∧ p.2 ∈ A} := by
            rw [show {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ A ∧ p.2 ∈ A} = A ×ˢ A from rfl, Measure.prod_prod]
        _ ≤ ((ρ.convPower (k + 1)).prod ρ)
              ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) ⁻¹' A) :=
            measure_mono hBsub

private lemma root_compl_nonnegOrthant {d : ℕ}
    {ρ μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ρ]
    (hμ : μ (nonnegOrthant d)ᶜ = 0) (n : ℕ) (hn : n ≠ 0)
    (hpow : ρ.convPower n = μ) :
    ρ (nonnegOrthant d)ᶜ = 0 := by
  have hAunion : (nonnegOrthant d)ᶜ = ⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i < 0} := by
    ext x
    simp [nonnegOrthant, not_forall]
  have hcoord : ∀ i : Fin d, ρ {x : EuclideanSpace ℝ (Fin d) | x i < 0} = 0 := by
    intro i
    let A : Set (EuclideanSpace ℝ (Fin d)) := {x | x i < 0}
    have hAsub : A ⊆ (nonnegOrthant d)ᶜ := by
      intro x hx
      change ¬ ∀ j, 0 ≤ x j
      exact fun hall => (not_le.mpr hx) (hall i)
    have hμA : μ A = 0 := measure_mono_null hAsub hμ
    have hge := convPower_measure_neg_coord_ge ρ n (Nat.pos_of_ne_zero hn) i
    have hpow0 : ρ A ^ n = 0 := by
      rw [hpow, hμA] at hge
      exact le_antisymm hge zero_le
    by_contra hne
    have hpos : 0 < ρ A := pos_iff_ne_zero.mpr hne
    have hpospow : 0 < ρ A ^ n := ENNReal.pow_pos hpos n
    rw [hpow0] at hpospow
    exact lt_irrefl 0 hpospow
  rw [hAunion]
  apply le_antisymm ?_ zero_le
  calc
    ρ (⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | x i < 0})
        ≤ ∑ i : Fin d, ρ {x : EuclideanSpace ℝ (Fin d) | x i < 0} :=
          measure_iUnion_fintype_le ρ _
    _ = 0 := by simp [hcoord]

private lemma ae_mem_nonnegOrthant_of_law_compl_eq_zero {d : ℕ}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (h : (P.map X) (nonnegOrthant d)ᶜ = 0) :
    ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d := by
  rw [ae_iff]
  have hpre : (P.map X) (nonnegOrthant d)ᶜ = P {ω | X ω ∉ nonnegOrthant d} :=
    Measure.map_apply_of_aemeasurable hX (measurableSet_nonnegOrthant d).compl
  rw [← hpre]
  exact h

private lemma law_compl_nonnegOrthant_eq_zero {d : ℕ}
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (h : ∀ᵐ ω ∂P, X ω ∈ nonnegOrthant d) :
    (P.map X) (nonnegOrthant d)ᶜ = 0 := by
  have hpre : (P.map X) (nonnegOrthant d)ᶜ = P {ω | X ω ∉ nonnegOrthant d} :=
    Measure.map_apply_of_aemeasurable hX (measurableSet_nonnegOrthant d).compl
  rw [hpre]
  exact (ae_iff).mp h

/-- [kallenberg2021], Lemma 16.1 (iv): for a Lévy process `X`, the vector `X_1` is almost surely in
`ℝ₊ᵈ` iff, for every `t`, the vector `X_t` is almost surely in `ℝ₊ᵈ`. -/
theorem ae_mem_nonnegOrthant_one_iff_of_isLevyProcess
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P) :
    (∀ᵐ ω ∂P, X 1 ω ∈ nonnegOrthant d) ↔
      ∀ t, ∀ᵐ ω ∂P, X t ω ∈ nonnegOrthant d := by
  refine ⟨?_, fun h => h 1⟩
  intro h1
  have hXaemeas : ∀ t, AEMeasurable (X t) P :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  have hlaw1 : (P.map (X 1)) (nonnegOrthant d)ᶜ = 0 :=
    law_compl_nonnegOrthant_eq_zero (hXaemeas 1) h1
  have hroot_ae : ∀ n : ℕ, n ≠ 0 →
      ∀ᵐ ω ∂P, X ((n : ℝ≥0)⁻¹) ω ∈ nonnegOrthant d := by
    intro n hn
    have hpow : (P.map (X ((n : ℝ≥0)⁻¹))).convPower n = P.map (X 1) := by
      rw [convPower_map_eval_of_stationary_indep hXaemeas hX.zero hX.hasStationaryIncrements
        hX.hasIndepIncrements n ((n : ℝ≥0)⁻¹)]
      congr 1
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn)]
    have hroot : (P.map (X ((n : ℝ≥0)⁻¹))) (nonnegOrthant d)ᶜ = 0 :=
      root_compl_nonnegOrthant hlaw1 n hn hpow
    exact ae_mem_nonnegOrthant_of_law_compl_eq_zero (hXaemeas _) hroot
  have hrat : ∀ (k n : ℕ), 0 < n →
      ∀ᵐ ω ∂P, X ((k : ℝ≥0) * (n : ℝ≥0)⁻¹) ω ∈ nonnegOrthant d := by
    intro k n hn
    have hroot_law : ∀ᵐ x ∂(P.map (X ((n : ℝ≥0)⁻¹))),
        x ∈ nonnegOrthant d :=
      (ae_map_iff (hXaemeas _) (measurableSet_nonnegOrthant d)).mpr
        (hroot_ae n (Nat.ne_of_gt hn))
    have hconv : (P.map (X ((n : ℝ≥0)⁻¹))).convPower k =
        P.map (X ((k : ℝ≥0) * (n : ℝ≥0)⁻¹)) :=
      convPower_map_eval_of_stationary_indep hXaemeas hX.zero hX.hasStationaryIncrements
        hX.hasIndepIncrements k ((n : ℝ≥0)⁻¹)
    have hlaw : ∀ᵐ x ∂(P.map (X ((k : ℝ≥0) * (n : ℝ≥0)⁻¹))),
        x ∈ nonnegOrthant d := by
      rw [← hconv]
      exact convPower_ae_mem_nonnegOrthant hroot_law k
    exact (ae_map_iff (hXaemeas _) (measurableSet_nonnegOrthant d)).mp hlaw
  have hq_ae : ∀ q : ℚ≥0, ∀ᵐ ω ∂P, X (q : ℝ≥0) ω ∈ nonnegOrthant d := by
    intro q
    rw [nnratCast_eq_mul_inv q]
    exact hrat q.num q.den (NNRat.den_pos q)
  intro t
  obtain ⟨r, _, _, hr_tend⟩ :=
    Real.exists_seq_rat_strictMono_tendsto (t : ℝ)
  let q : ℕ → ℝ≥0 := fun n => ((Rat.toNNRat (r n) : ℚ≥0) : ℝ≥0)
  have hq_tend_real : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hmax : Tendsto (fun n => max ((r n : ℚ) : ℝ) 0) atTop (𝓝 (max (t : ℝ) 0)) :=
      ((continuous_id.max continuous_const).tendsto (t : ℝ)).comp hr_tend
    rw [max_eq_left t.coe_nonneg] at hmax
    refine hmax.congr fun n => ?_
    change max ((r n : ℚ) : ℝ) 0 = (((Rat.toNNRat (r n) : ℚ≥0) : ℝ≥0) : ℝ)
    norm_cast
  have hq_tend : Tendsto q atTop (𝓝 t) := NNReal.tendsto_coe.mp hq_tend_real
  have hq_ae' : ∀ n : ℕ, ∀ᵐ ω ∂P, X (q n) ω ∈ nonnegOrthant d := by
    intro n
    exact hq_ae (Rat.toNNRat (r n))
  have htim : TendstoInMeasure P (fun n ω => X (q n) ω) atTop (X t) :=
    (hX.tendstoInMeasure t).comp hq_tend
  obtain ⟨ns, _, hns_tend⟩ := htim.exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂P, ∀ k, X (q (ns k)) ω ∈ nonnegOrthant d := by
    rw [ae_all_iff]
    exact fun k => hq_ae' (ns k)
  filter_upwards [hns_tend, hall] with ω hconv hmem
  exact (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := d)).mem_of_tendsto hconv
    (Eventually.of_forall hmem)

end Kallenberg.Internal.LevyProcesses
