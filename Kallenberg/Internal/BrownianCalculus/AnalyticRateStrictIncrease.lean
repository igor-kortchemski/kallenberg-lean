/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Compactness.Lindelof
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.PlanarCoordinates
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths

/-! # Auxiliary results

The rate of a multivalued analytic function along a Brownian motion is strictly increasing.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Analytic branches -/

private lemma continuous_deriv_of_hasAnalyticBranches
    {R : Type*} [TopologicalSpace R] {π f f' : R → ℂ}
    (hπ : IsLocalHomeomorph π) (hf : Complex.HasAnalyticBranches π f f') :
    Continuous f' := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, hev⟩ := hf x
  have hcomp : ContinuousAt (fun y => deriv g (π y)) x :=
    (hg.deriv.continuousAt).comp (hπ.continuous.continuousAt)
  refine hcomp.congr_of_eventuallyEq ?_
  exact hev.mono fun y hy => hy.2

private lemma eventually_zero_zeroSet_open {R : Type*} [TopologicalSpace R] {f' : R → ℂ} :
    IsOpen {x : R | ∀ᶠ y in 𝓝 x, f' y = 0} := by
  have h_eq : {x : R | ∀ᶠ y in 𝓝 x, f' y = 0} = interior {x : R | f' x = 0} := by
    ext x
    rw [mem_interior_iff_mem_nhds]
    rfl
  rw [h_eq]
  exact isOpen_interior

private lemma eventually_zero_zeroSet_closed
    {R : Type*} [TopologicalSpace R] {π f f' : R → ℂ}
    (hπ : IsLocalHomeomorph π) (hf : Complex.HasAnalyticBranches π f f') :
    IsClosed {x : R | ∀ᶠ y in 𝓝 x, f' y = 0} := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  obtain ⟨g, hg, hev⟩ := hf x
  have hpi_cont : ContinuousAt π x := hπ.continuous.continuousAt
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · filter_upwards [hev, hpi_cont.eventually hzero] with y hy hz
    rw [hy.2, hz]
  · by_cases hxU : x ∈ {x : R | ∀ᶠ y in 𝓝 x, f' y = 0}
    · exact hxU
    · exfalso
      rw [eventually_nhdsWithin_iff] at hne
      have hne_pull : ∀ᶠ y in 𝓝 x, π y ≠ π x → deriv g (π y) ≠ 0 :=
        hpi_cont.eventually hne
      obtain ⟨e, hxe, hπe⟩ := hπ x
      have hev_all : ∀ᶠ y in 𝓝 x,
          y ∈ e.source ∧ f' y = deriv g (π y) ∧ (π y ≠ π x → deriv g (π y) ≠ 0) := by
        filter_upwards [e.open_source.mem_nhds hxe, hev, hne_pull] with y hye hy hyne
        exact ⟨hye, hy.2, hyne⟩
      rcases mem_nhds_iff.mp hev_all with ⟨O, hOsub, hOopen, hxO⟩
      rcases mem_closure_iff_nhds.mp hx O (hOopen.mem_nhds hxO) with ⟨y, hyO, hyU⟩
      have hyx : y ≠ x := by
        intro hyx
        subst y
        exact hxU hyU
      have hmem := hOsub hyO
      have hπy_ne : π y ≠ π x := by
        intro hEq
        apply hyx
        apply e.injOn hmem.1 hxe
        simpa [hπe] using hEq
      have hderiv_ne : deriv g (π y) ≠ 0 := hmem.2.2 hπy_ne
      have hfy : f' y = 0 := hyU.self_of_nhds
      exact hderiv_ne (by rw [← hmem.2.1, hfy])

private lemma eventually_zero_set_empty
    {R : Type*} [TopologicalSpace R] [PreconnectedSpace R] {π f f' : R → ℂ}
    (hπ : IsLocalHomeomorph π) (hf : Complex.HasAnalyticBranches π f f')
    (hf' : ∃ x, f' x ≠ 0) :
    {x : R | ∀ᶠ y in 𝓝 x, f' y = 0} = ∅ := by
  let U : Set R := {x : R | ∀ᶠ y in 𝓝 x, f' y = 0}
  have hUopen : IsOpen U := eventually_zero_zeroSet_open
  have hUclosed : IsClosed U := eventually_zero_zeroSet_closed hπ hf
  have hclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  rcases (isClopen_iff.mp hclopen) with h | h
  · exact h
  · exfalso
    obtain ⟨x, hx⟩ := hf'
    have hxU : x ∈ U := by rw [h]; trivial
    exact hx hxU.self_of_nhds

private lemma isDiscrete_zeroSet_of_hasAnalyticBranches
    {R : Type*} [TopologicalSpace R] [PreconnectedSpace R] {π f f' : R → ℂ}
    (hπ : IsLocalHomeomorph π) (hf : Complex.HasAnalyticBranches π f f')
    (hf' : ∃ x, f' x ≠ 0) :
    IsDiscrete {x : R | f' x = 0} := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  have hUempty := eventually_zero_set_empty hπ hf hf'
  intro x hxS
  have hxU : ¬ (∀ᶠ y in 𝓝 x, f' y = 0) := by
    intro hx
    have hx' : x ∈ {x : R | ∀ᶠ y in 𝓝 x, f' y = 0} := hx
    rw [hUempty] at hx'
    exact hx'
  obtain ⟨e, hxe, hπe⟩ := hπ x
  obtain ⟨g, hg, hev⟩ := hf x
  have hpi_cont : ContinuousAt π x := hπ.continuous.continuousAt
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    apply hxU
    filter_upwards [hev, hpi_cont.eventually hzero] with y hy hz
    rw [hy.2, hz]
  · rw [eventually_nhdsWithin_iff] at hne
    have hne_pull : ∀ᶠ y in 𝓝 x, π y ≠ π x → deriv g (π y) ≠ 0 :=
      hpi_cont.eventually hne
    have hev_all : ∀ᶠ y in 𝓝 x,
        y ∈ e.source ∧ f' y = deriv g (π y) ∧ (π y ≠ π x → deriv g (π y) ≠ 0) := by
      filter_upwards [e.open_source.mem_nhds hxe, hev, hne_pull] with y hye hy hyne
      exact ⟨hye, hy.2, hyne⟩
    rcases mem_nhds_iff.mp hev_all with ⟨O, hOsub, hOopen, hxO⟩
    refine ⟨O, hOopen, ?_⟩
    ext y
    constructor
    · rintro ⟨hyO, hyS⟩
      have hmem := hOsub hyO
      have hderiv0 : deriv g (π y) = 0 := by
        rw [← hmem.2.1, hyS]
      have hπeq : π y = π x := by
        by_contra hneπ
        exact hmem.2.2 hneπ hderiv0
      have hyx : y = x := by
        apply e.injOn hmem.1 hxe
        simpa [hπe] using hπeq
      exact hyx
    · intro hy
      subst y
      exact ⟨hxO, hxS⟩

private lemma countable_zeroSet_of_hasAnalyticBranches
    {R : Type*} [TopologicalSpace R] [SecondCountableTopology R] [PreconnectedSpace R]
    {π f f' : R → ℂ}
    (hπ : IsLocalHomeomorph π) (hf : Complex.HasAnalyticBranches π f f')
    (hf' : ∃ x, f' x ≠ 0) :
    ({x : R | f' x = 0}).Countable := by
  have hdisc := isDiscrete_zeroSet_of_hasAnalyticBranches hπ hf hf'
  let S : Set R := {x : R | f' x = 0}
  have : DiscreteTopology S := hdisc.to_subtype
  have hcount_univ : (Set.univ : Set S).Countable :=
    IsLindelof.countable_of_isDiscrete isLindelof_univ IsDiscrete.univ
  exact (Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hcount_univ))

/-! ### Measurable versions and pointwise Gaussian zero sets -/

private noncomputable def gridTime (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (n + 1 : ℝ≥0)

private lemma coe_gridTime (n k : ℕ) :
    ((gridTime n k : ℝ≥0) : ℝ) = (k : ℝ) / (n + 1 : ℝ) := by
  simp [gridTime]

private lemma gridTime_le (n : ℕ) (t : ℝ≥0) :
    ((gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ))) : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
  rw [coe_gridTime]
  have h1 : (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) ≤ (n + 1 : ℝ) * (t : ℝ) :=
    Nat.floor_le (by positivity)
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  simpa [mul_comm] using h1

private lemma gridTime_gt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - 1 / (n + 1 : ℝ) <
      ((gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ))) : ℝ≥0) : ℝ) := by
  rw [coe_gridTime]
  have h1 : (t : ℝ) * (n + 1 : ℝ) < (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) + 1 := by
    simpa [mul_comm] using Nat.lt_floor_add_one ((n + 1 : ℝ) * (t : ℝ))
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have h4 : ((t : ℝ) - 1 / (n + 1 : ℝ)) * (n + 1 : ℝ) <
      (Nat.floor ((n + 1 : ℝ) * (t : ℝ)) : ℝ) := by
    rw [sub_mul, one_div, inv_mul_cancel₀ hpos.ne', sub_eq_add_neg]
    linarith [h1]
  exact (lt_div_iff₀ hpos).2 h4

private lemma tendsto_grid_nat_floor (t : ℝ≥0) :
    Tendsto (fun n : ℕ => gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ)))) atTop (𝓝 t) := by
  refine (tendsto_subtype_rng (p := fun r : ℝ => 0 ≤ r)
    (f := fun n : ℕ => gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ))))
    (x := t)).mpr ?_
  have hlow : Tendsto (fun n : ℕ => (t : ℝ) - (1 / (n + 1 : ℝ))) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hhigh : Tendsto (fun n : ℕ => (t : ℝ)) atTop (𝓝 (t : ℝ)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards with n
    exact le_of_lt (gridTime_gt n t)
  · filter_upwards with n
    exact gridTime_le n t

private lemma aemeasurable_brownianVec_eval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (t : ℝ≥0) : AEMeasurable (B t) P := by
  have hcoord : ∀ i : Fin 2, AEMeasurable (fun ω => B t ω i) P :=
    fun i => (hB.isBrownianReal i).aemeasurable t
  have hpi : AEMeasurable (fun ω => (fun i : Fin 2 => B t ω i)) P :=
    aemeasurable_pi_iff.mpr hcoord
  have h := ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable).comp_aemeasurable hpi
  convert h using 1
  · ext ω
    rfl

@[irreducible] private noncomputable def brownianRep {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (t : ℝ≥0) : Ω → EuclideanSpace ℝ (Fin 2) :=
  (aemeasurable_brownianVec_eval hB t).mk (B t)

private lemma brownianRep_measurable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (t : ℝ≥0) : Measurable (brownianRep hB t) := by
  unfold brownianRep
  exact (aemeasurable_brownianVec_eval hB t).measurable_mk

private lemma brownianRep_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (t : ℝ≥0) :
    B t =ᵐ[P] brownianRep hB t := by
  unfold brownianRep
  exact (aemeasurable_brownianVec_eval hB t).ae_eq_mk

@[irreducible] private noncomputable def measurableVersion {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)) (hB : IsBrownianVec B P) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) :=
  fun t ω => limUnder atTop
    (fun n : ℕ => brownianRep hB (gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ)))) ω)

private lemma measurableVersion_measurable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) :
    Measurable fun p : ℝ≥0 × Ω => measurableVersion B hB p.1 p.2 := by
  unfold measurableVersion
  have happrox : ∀ n : ℕ, Measurable fun p : ℝ≥0 × Ω =>
      brownianRep hB (gridTime n (Nat.floor ((n + 1 : ℝ) * (p.1 : ℝ)))) p.2 := by
    intro n
    have hfloor : Measurable fun t : ℝ≥0 => Nat.floor ((n + 1 : ℝ) * (t : ℝ)) := by
      apply Nat.measurable_floor.comp
      exact measurable_const.mul measurable_subtype_coe
    have hjoint : Measurable (fun p : ℕ × Ω =>
        brownianRep hB (gridTime n p.1) p.2) :=
      measurable_from_prod_countable_right (fun k => brownianRep_measurable hB (gridTime n k))
    have hcomp : Measurable (fun p : ℝ≥0 × Ω =>
        (Nat.floor ((n + 1 : ℝ) * (p.1 : ℝ)), p.2)) :=
      (hfloor.comp measurable_fst).prodMk measurable_snd
    exact hjoint.comp hcomp
  have hstrong : StronglyMeasurable fun p : ℝ≥0 × Ω =>
      limUnder atTop (fun n : ℕ =>
        brownianRep hB (gridTime n (Nat.floor ((n + 1 : ℝ) * (p.1 : ℝ)))) p.2) :=
    StronglyMeasurable.limUnder (l := atTop) (X := ℝ≥0 × Ω)
      (E := EuclideanSpace ℝ (Fin 2))
      (f := fun n p => brownianRep hB (gridTime n (Nat.floor ((n + 1 : ℝ) * (p.1 : ℝ)))) p.2)
      (fun n => (happrox n).stronglyMeasurable)
  simpa only [Function.uncurry] using stronglyMeasurable_iff_measurable.mp hstrong

private lemma measurableVersion_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, measurableVersion B hB t ω = B t ω := by
  filter_upwards [ae_continuous_brownianVec_fin_two hB,
    ae_all_iff.2 fun n => ae_all_iff.2 fun k => brownianRep_ae_eq hB (gridTime n k)] with ω hcont heq
  intro t
  unfold measurableVersion
  have hlim : Tendsto (fun n : ℕ =>
      brownianRep hB (gridTime n (Nat.floor ((n + 1 : ℝ) * (t : ℝ)))) ω) atTop (𝓝 (B t ω)) := by
    have htend := (hcont.tendsto t).comp (tendsto_grid_nat_floor t)
    refine htend.congr' ?_
    filter_upwards with n
    exact heq n (Nat.floor ((n + 1 : ℝ) * (t : ℝ)))
  exact hlim.limUnder_eq

private lemma measure_eq_zero_of_complex_brownian_at {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (z : ℂ) {t : ℝ≥0} (ht : t ≠ 0) (a : ℂ) :
    P {ω | z + planeToComplex (B t ω) = a} = 0 := by
  have hlaw : HasLaw (fun ω => B t ω 0) (gaussianReal 0 t) P :=
    (hB.isBrownianReal 0).hasLaw_eval t
  have hnull : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht
  have hsub : {ω | z + planeToComplex (B t ω) = a} ⊆
      {ω | B t ω 0 = a.re - z.re} := by
    intro ω hω
    have hre := congrArg Complex.re hω
    simp [planeToComplex] at hre
    change (B t ω).ofLp 0 = a.re - z.re
    rw [eq_sub_iff_add_eq]
    linarith [hre]
  have hle : P {ω | z + planeToComplex (B t ω) = a} ≤ 0 := by
    calc
      P {ω | z + planeToComplex (B t ω) = a}
          ≤ P {ω | B t ω 0 = a.re - z.re} := measure_mono hsub
      _ = (gaussianReal 0 t) {x : ℝ | x = a.re - z.re} :=
          hlaw.measure_eq (measurableSet_singleton _)
      _ = 0 := by
          exact hnull.measure_singleton (a.re - z.re)
  exact le_antisymm hle zero_le

private lemma measure_eq_zero_of_complex_brownian_countable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (z : ℂ) {t : ℝ≥0} (ht : t ≠ 0) {A : Set ℂ} (hA : A.Countable) :
    P {ω | z + planeToComplex (B t ω) ∈ A} = 0 := by
  have hset : {ω | z + planeToComplex (B t ω) ∈ A} =
      ⋃ a ∈ A, {ω | z + planeToComplex (B t ω) = a} := by
    ext ω
    simp [Set.mem_iUnion]
  rw [hset]
  exact (measure_biUnion_null_iff hA).2 fun a _ => measure_eq_zero_of_complex_brownian_at hB z ht a

private lemma ae_lebesgue_measure_zero_of_countable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}
    (hB : IsBrownianVec B P) (z : ℂ) {A : Set ℂ} (hA : A.Countable) :
    ∀ᵐ ω ∂P, lebesgueNNReal {t : ℝ≥0 | z + planeToComplex (B t ω) ∈ A} = 0 := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := measurableVersion B hB
  have hB'_meas : Measurable fun p : ℝ≥0 × Ω => B' p.1 p.2 :=
    measurableVersion_measurable hB
  have hB'_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B' t ω = B t ω :=
    measurableVersion_ae_eq hB
  let Eset : Set (ℝ≥0 × Ω) := {p | z + planeToComplex (B' p.1 p.2) ∈ A}
  have hEset_meas : MeasurableSet Eset := by
    have hcomplex : Measurable fun p : ℝ≥0 × Ω => z + planeToComplex (B' p.1 p.2) :=
      (continuous_const.add continuous_planeToComplex).measurable.comp hB'_meas
    exact hcomplex (hA.measurableSet)
  have hae_ne0 : ∀ᵐ t : ℝ≥0 ∂lebesgueNNReal, t ≠ 0 := by
    rw [ae_iff]
    simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  have hsec_bprime : ∀ᵐ t : ℝ≥0 ∂lebesgueNNReal,
      P ((fun ω => (t, ω)) ⁻¹' Eset) = 0 := by
    filter_upwards [hae_ne0] with t ht
    have hb' : {ω | z + planeToComplex (B' t ω) ∈ A} =ᵐ[P]
        {ω | z + planeToComplex (B t ω) ∈ A} := by
      filter_upwards [hB'_ae] with ω hω
      rw [hω t]
    exact (measure_congr hb').trans (measure_eq_zero_of_complex_brownian_countable hB z ht hA)
  have hprod_zero : (lebesgueNNReal.prod P) Eset = 0 := by
    rw [Measure.prod_apply hEset_meas]
    calc
      ∫⁻ t : ℝ≥0, P ((fun ω => (t, ω)) ⁻¹' Eset) ∂lebesgueNNReal
          = ∫⁻ _t : ℝ≥0, (0 : ℝ≥0∞) ∂lebesgueNNReal :=
            lintegral_congr_ae hsec_bprime
      _ = 0 := by simp
  have hsym : ∫⁻ ω : Ω,
      lebesgueNNReal ((fun t : ℝ≥0 => (t, ω)) ⁻¹' Eset) ∂P = 0 := by
    rw [← hprod_zero, Measure.prod_apply_symm hEset_meas]
  have hsection_meas : Measurable fun ω : Ω =>
      lebesgueNNReal ((fun t : ℝ≥0 => (t, ω)) ⁻¹' Eset) :=
    measurable_measure_prodMk_right (μ := lebesgueNNReal) hEset_meas
  have hsec_ae : ∀ᵐ ω ∂P,
      lebesgueNNReal ((fun t : ℝ≥0 => (t, ω)) ⁻¹' Eset) = 0 := by
    have h := (lintegral_eq_zero_iff hsection_meas).mp hsym
    filter_upwards [h] with ω hω
    simpa using hω
  filter_upwards [hB'_ae, hsec_ae] with ω hω hsec
  have hset_eq : {t : ℝ≥0 | z + planeToComplex (B t ω) ∈ A} =
      {t : ℝ≥0 | z + planeToComplex (B' t ω) ∈ A} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    rw [hω t]
  rw [hset_eq]
  simpa [Eset] using hsec

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for a multivalued function `f` on a
connected Riemann surface `R` over `ℂ`, with projection `π`: let `Y` be an almost surely continuous
evolution in `R` above a complex Brownian motion started at `z`. If `f'` is not identically `0`,
then almost surely the rate `∫_0^t |f' (Y_s)|² ds` is finite and strictly increasing in `t`. It may
be bounded: for the inverse of the universal covering of `ℂ \ {1, 2}` by the unit disk, `f (Y)` is a
bounded martingale. -/
theorem strictMono_integral_sq_norm_of_hasAnalyticBranches {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ) {R : Type*}
    [TopologicalSpace R] [SecondCountableTopology R] [PreconnectedSpace R] {π f f' : R → ℂ} (hπ : IsLocalHomeomorph π)
    (hf : Complex.HasAnalyticBranches π f f') (hf' : ∃ x, f' x ≠ 0) {Y : ℝ≥0 → Ω → R} (hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYB : ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = z + planeToComplex (B t ω)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖f' (Y s ω)‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal) := by
  classical
  let S : Set R := {x | f' x = 0}
  let A : Set ℂ := π '' S
  have hS_count : S.Countable := countable_zeroSet_of_hasAnalyticBranches hπ hf hf'
  have hA_count : A.Countable := hS_count.image π
  have hocc : ∀ᵐ ω ∂P, lebesgueNNReal {t : ℝ≥0 | z + planeToComplex (B t ω) ∈ A} = 0 :=
    ae_lebesgue_measure_zero_of_countable hB z hA_count
  have hf'cont : Continuous f' := continuous_deriv_of_hasAnalyticBranches hπ hf
  filter_upwards [hYc, hYB, hocc] with ω hYcont hYeq hω_occ
  have hgcont : Continuous fun s : ℝ≥0 => ‖f' (Y s ω)‖ ^ 2 :=
    (hf'cont.comp hYcont).norm.pow 2
  have hInt : ∀ t : ℝ≥0,
      IntegrableOn (fun s : ℝ≥0 => ‖f' (Y s ω)‖ ^ 2) (Set.Ioc 0 t) lebesgueNNReal := by
    intro t
    refine hgcont.continuousOn.integrableOn_of_subset_isCompact (K := Set.Icc 0 t)
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self ?_
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_ne_top
  refine ⟨hInt, ?_⟩
  have hpos_interval : ∀ a b : ℝ≥0, a < b →
      0 < ∫ s in Set.Ioc a b, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal := by
    intro a b hab
    let g : ℝ≥0 → ℝ := fun s => ‖f' (Y s ω)‖ ^ 2
    have hgint_b : IntegrableOn g (Set.Ioc a b) lebesgueNNReal := by
      refine (hInt b).mono_set ?_
      intro s hs
      exact ⟨lt_of_le_of_lt zero_le hs.1, hs.2⟩
    have hnonneg : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Ioc a b)] g :=
      Eventually.of_forall fun s => by dsimp [g]; positivity
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hgint_b]
    let Z : Set ℝ≥0 := {s | g s = 0}
    have hzero_sub : Z ⊆ {t : ℝ≥0 | z + planeToComplex (B t ω) ∈ A} := by
      intro s hs
      have hnorm_sq : ‖f' (Y s ω)‖ ^ 2 = 0 := hs
      have hnorm : ‖f' (Y s ω)‖ = 0 := by
        rwa [sq_eq_zero_iff] at hnorm_sq
      have hfs : f' (Y s ω) = 0 := norm_eq_zero.mp hnorm
      have hYs : Y s ω ∈ S := by simpa [S] using hfs
      have hmemA : π (Y s ω) ∈ A := ⟨Y s ω, hYs, rfl⟩
      simpa [hYeq s] using hmemA
    have hzero_meas : lebesgueNNReal Z = 0 := measure_mono_null hzero_sub hω_occ
    have hIoc_pos : 0 < lebesgueNNReal (Set.Ioc a b) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact tsub_pos_of_lt (ENNReal.coe_lt_coe.mpr hab)
    have hIoc_sub : Set.Ioc a b ⊆ (Function.support g ∩ Set.Ioc a b) ∪ Z := by
      intro s hs
      by_cases hz : g s = 0
      · exact Or.inr hz
      · exact Or.inl ⟨hz, hs⟩
    have hle : lebesgueNNReal (Set.Ioc a b) ≤
        lebesgueNNReal (Function.support g ∩ Set.Ioc a b) + lebesgueNNReal Z := by
      calc
        lebesgueNNReal (Set.Ioc a b)
            ≤ lebesgueNNReal ((Function.support g ∩ Set.Ioc a b) ∪ Z) := measure_mono hIoc_sub
        _ ≤ lebesgueNNReal (Function.support g ∩ Set.Ioc a b) + lebesgueNNReal Z :=
            measure_union_le _ _
    have hge : lebesgueNNReal (Set.Ioc a b) ≤
        lebesgueNNReal (Function.support g ∩ Set.Ioc a b) := by
      simpa [hzero_meas] using hle
    exact lt_of_lt_of_le hIoc_pos hge
  intro a b hab
  have hsplit : (∫ s in Set.Ioc 0 b, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal) =
      (∫ s in Set.Ioc 0 a, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal) +
        (∫ s in Set.Ioc a b, ‖f' (Y s ω)‖ ^ 2 ∂lebesgueNNReal) := by
    have hunion : Set.Ioc (0 : ℝ≥0) a ∪ Set.Ioc a b = Set.Ioc 0 b :=
      Set.Ioc_union_Ioc_eq_Ioc zero_le hab.le
    rw [← hunion, setIntegral_union]
    · refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    · exact measurableSet_Ioc
    · exact hInt a
    · refine (hInt b).mono_set ?_
      intro s hs
      exact ⟨lt_of_le_of_lt zero_le hs.1, hs.2⟩
  have hpos := hpos_interval a b hab
  linarith

/-- [kallenberg2021], Theorem 19.5 (ii), last assertion, for an analytic function `f` on an open
preconnected subset `D` of `ℂ`: if `f'` does not vanish identically on `D`, then the rate
`∫_0^t |f' (z + B_s)|² ds` along a planar Brownian motion started at `z` is almost surely finite and
strictly increasing in `t`. This is the case `R = D` of
`strictMono_integral_sq_norm_of_hasAnalyticBranches`. -/
theorem ae_integrableOn_and_strictMono_integral_sq_norm_deriv_of_analyticOnNhd {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) (z : ℂ) {D : Set ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D)
    (hfd : ∃ w ∈ D, deriv f w ≠ 0)
    (hBD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, z + planeToComplex (B t ω) ∈ D) :
    ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2)
        (Set.Ioc 0 t) lebesgueNNReal) ∧
      StrictMono (fun t : ℝ≥0 ↦
        ∫ s in Set.Ioc 0 t, ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) := by
  classical
  obtain ⟨w₀, hw₀D, hw₀d⟩ := hfd
  have hne : (D : Set ℂ).Nonempty := ⟨w₀, hw₀D⟩
  let w : D := ⟨Classical.choose hne, Classical.choose_spec hne⟩
  let Y : ℝ≥0 → Ω → D := fun t ω =>
    if h : z + planeToComplex (B t ω) ∈ D then ⟨z + planeToComplex (B t ω), h⟩ else w
  have hπ : IsLocalHomeomorph ((↑) : D → ℂ) := hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hf_branches : Complex.HasAnalyticBranches ((↑) : D → ℂ) (fun x : D => f x)
      (fun x : D => deriv f x) := by
    intro x
    refine ⟨f, hf x x.2, Eventually.of_forall ?_⟩
    intro y
    exact ⟨rfl, rfl⟩
  have hf'_D : ∃ x : D, deriv f x ≠ 0 := ⟨⟨w₀, hw₀D⟩, hw₀d⟩
  have hD_pre : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hconn
  have hYc : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => Y t ω := by
    filter_upwards [hBD, ae_continuous_brownianVec_fin_two hB] with ω hωD hBcont
    have hcont : Continuous fun t : ℝ≥0 => z + planeToComplex (B t ω) :=
      continuous_const.add (continuous_planeToComplex.comp hBcont)
    have hEq : (fun t : ℝ≥0 => Y t ω) =
        fun t : ℝ≥0 => (⟨z + planeToComplex (B t ω), hωD t⟩ : D) := by
      funext t
      simp [Y, hωD t]
    rw [hEq]
    exact Continuous.subtype_mk hcont (fun t => hωD t)
  have hYB : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((↑) : D → ℂ) (Y t ω) = z + planeToComplex (B t ω) := by
    filter_upwards [hBD] with ω hωD t
    simp [Y, hωD t]
  have hmain := strictMono_integral_sq_norm_of_hasAnalyticBranches hB z hπ hf_branches hf'_D hYc hYB
  filter_upwards [hmain, hBD] with ω hω hωD
  have hval : ∀ s : ℝ≥0, ((Y s ω : D) : ℂ) = z + planeToComplex (B s ω) := by
    intro s
    simp [Y, hωD s]
  have hfun : (fun s : ℝ≥0 => ‖(fun x : D => deriv f x) (Y s ω)‖ ^ 2) =
      fun s : ℝ≥0 => ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 := by
    funext s
    change ‖deriv f ((Y s ω : D) : ℂ)‖ ^ 2 = _
    rw [hval s]
  refine ⟨?_, ?_⟩
  · intro t
    rw [← hfun]
    exact hω.1 t
  · rw [show (fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t,
        ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 ∂lebesgueNNReal) =
        (fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t,
          ‖(fun x : D => deriv f x) (Y s ω)‖ ^ 2 ∂lebesgueNNReal) by
        funext t
        congr 1
        funext s
        change ‖deriv f (z + planeToComplex (B s ω))‖ ^ 2 =
          ‖deriv f ((Y s ω : D) : ℂ)‖ ^ 2
        rw [hval s]]
    exact hω.2

end Kallenberg.Internal.BrownianCalculus
