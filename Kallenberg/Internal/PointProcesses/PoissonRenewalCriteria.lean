/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.PointProcesses.CompensatorFromIncrements
public import Kallenberg.Internal.PointProcesses.ExpIntegralODE
public import Kallenberg.Internal.PointProcesses.ExpIntegralPointwise
public import Kallenberg.Internal.PointProcesses.ExponentialSpacing
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.LocalIntegrableExpLeftLim
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria
public import Kallenberg.Internal.PointProcesses.StationaryHalfLine

/-! # Auxiliary results

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- Criteria (2) and (5) are equivalent. -/
private lemma exists_isPoissonProcess_smul_lebesgueNNReal_iff_exp_spacing
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    (∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P) ↔
      (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
        (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
        iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P := by
  constructor
  · exact exists_isPoissonProcess_smul_lebesgueNNReal_imp_exp_spacing
  · exact exp_spacing_imp_exists_isPoissonProcess_smul_lebesgueNNReal hξ hs

/-- Criterion (6) implies criterion (2). -/
private lemma exists_isPoissonProcess_smul_lebesgueNNReal_of_exp_spacing_from_one
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (h6 : (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
      (∀ n, 1 ≤ n → HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P) :
    ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  rcases h6 with hzero | ⟨hfin, c, hc, hlaw, hind⟩
  · exact ⟨0, isPoissonProcess_zero_of_ae_eq_zero hξ.measurable hzero⟩
  · exact right_exp_spacing_imp_exists_isPoissonProcess_smul_lebesgueNNReal hξ hs hst
      hfin c hc hlaw hind

/-- Criterion (2) implies criterion (6). -/
private lemma exp_spacing_from_one_of_exists_isPoissonProcess_smul_lebesgueNNReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0}
    (h : ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
      (∀ n, 1 ≤ n → HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P := by
  rcases exists_isPoissonProcess_smul_lebesgueNNReal_imp_exp_spacing h with hzero | hright
  · exact Or.inl hzero
  · rcases hright with ⟨hfin, c, hc, hlaw, hind⟩
    exact Or.inr ⟨hfin, c, hc, fun n _ => hlaw n, hind⟩

/-- Under a linear compensator, an increment of the mass process on `(s, t]` is Poisson
distributed and independent of the past. -/
private lemma increment_law_and_indep_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0)
    {s t : ℝ≥0} (hst : s ≤ t) :
    let Z : Ω → ℝ≥0∞ := fun ω => η ω (Set.Ioc s t)
    let r : ℝ≥0 := c * (t - s)
    HasLaw Z ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) P ∧
      Indep (MeasurableSpace.comap Z inferInstance) (𝓕 s) P := by
  classical
  intro Z r
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  have hXm : ∀ u : ℝ≥0, Measurable (X u) := fun u =>
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe measurableSet_Ioc).comp hη.measurable)
  have hZeq : ∀ ω, Z ω = ENNReal.ofReal (X t ω - X s ω) := by
    intro ω
    dsimp only [Z, X]
    rw [massProcess_sub_eq hη hst ω]
    exact (ENNReal.ofReal_toReal
      ((hη.isBoundedlyFinite ω).measure_lt_top_of_isBounded
        (Metric.isBounded_Ioc s t)).ne).symm
  have hYnn : ∀ ω, 0 ≤ X t ω - X s ω := by
    intro ω
    have h := massProcess_sub_eq hη hst ω
    dsimp only [X] at h ⊢
    rw [h]
    exact ENNReal.toReal_nonneg
  have hZmeas : Measurable Z :=
    (Measure.measurable_coe measurableSet_Ioc).comp hη.measurable
  have hZfin : ∀ ω, Z ω ≠ ∞ := fun ω =>
    (hη.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc s t) |>.ne
  have hZnat : ∀ ω, ∃ n : ℕ, Z ω = (n : ℝ≥0∞) := fun ω =>
    (hsimple ω).1 (Set.Ioc s t) measurableSet_Ioc (Metric.isBounded_Ioc s t)
  let Yp : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞)
  have hYpmeas : Measurable Yp := measurable_of_countable _
  have hYpfin : ∀ᵐ n ∂poissonMeasure r, Yp n ≠ ∞ :=
    ae_of_all _ fun n => ENNReal.natCast_ne_top n
  have hLaplaceA : ∀ (u : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 s] A →
      ∫ ω in A, ENNReal.expNeg ((u : ℝ≥0∞) * Z ω) ∂P =
        P.real A * Real.exp (-(r : ℝ) * (1 - Real.exp (-(u : ℝ)))) := by
    intro u A hA
    have hint : (fun ω => ENNReal.expNeg ((u : ℝ≥0∞) * Z ω)) =
        fun ω => Real.exp (-(u : ℝ) * (X t ω - X s ω)) := by
      funext ω
      have hmul : (u : ℝ≥0∞) * Z ω =
          ENNReal.ofReal ((u : ℝ) * (X t ω - X s ω)) := by
        rw [hZeq ω]
        have hu : (u : ℝ≥0∞) = ENNReal.ofReal (u : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        rw [hu, ← ENNReal.ofReal_mul (NNReal.coe_nonneg u)]
      rw [hmul, ENNReal.expNeg_ofReal (mul_nonneg (NNReal.coe_nonneg u) (hYnn ω))]
      congr 1
      ring
    rw [hint]
    by_cases hu0 : u = 0
    · subst u
      simp
    · have hupos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)
      have h := setIntegral_exp_sub_eq_of_isCompensator hright hcomplete hη hsimple hadapt c
        hcomp hnoatom (u : ℝ) hupos s t hst A hA
      rw [h]
      congr 1
      dsimp only [r]
      rw [NNReal.coe_mul, NNReal.coe_sub hst]
      ring_nf
  have hLaplace_univ : ∀ u : ℝ≥0,
      ∫ ω, ENNReal.expNeg ((u : ℝ≥0∞) * Z ω) ∂P =
        ∫ n, ENNReal.expNeg ((u : ℝ≥0∞) * Yp n) ∂poissonMeasure r := by
    intro u
    rw [integral_expNeg_mul_poissonMeasure r u, ← setIntegral_univ]
    have h := hLaplaceA u Set.univ MeasurableSet.univ
    rw [h]
    simp [measureReal_def]
  have hId := identDistrib_of_integral_expNeg_mul_eq hZmeas hYpmeas
    (ae_of_all _ hZfin) hYpfin hLaplace_univ
  have hLawZ : HasLaw Z ((poissonMeasure r).map Yp) P :=
    ⟨hId.aemeasurable_fst, hId.map_eq⟩
  have hIndep : Indep (MeasurableSpace.comap Z inferInstance) (𝓕 s) P := by
    refine (Indep_iff _ _ _).2 ?_
    intro C A hC hA
    rcases hC with ⟨D, hD, rfl⟩
    have : IsFiniteMeasure (P.restrict A) :=
      isFiniteMeasure_restrict.mpr (measure_ne_top P A)
    have hLaplace_restrict : ∀ u : ℝ≥0,
        ∫ ω, ENNReal.expNeg ((u : ℝ≥0∞) * Z ω) ∂(P.restrict A) =
          (P.restrict A).real Set.univ *
            ∫ n, ENNReal.expNeg ((u : ℝ≥0∞) * Yp n) ∂poissonMeasure r := by
      intro u
      rw [integral_expNeg_mul_poissonMeasure r u]
      have hrestr : ∫ ω, ENNReal.expNeg ((u : ℝ≥0∞) * Z ω) ∂(P.restrict A) =
          ∫ ω in A, ENNReal.expNeg ((u : ℝ≥0∞) * Z ω) ∂P := rfl
      rw [hrestr, hLaplaceA u A hA]
      have hreal : (P.restrict A).real Set.univ = P.real A := by
        rw [measureReal_def, measureReal_def, Measure.restrict_apply_univ]
      rw [hreal]
    have hMapA := map_eq_smul_of_integral_expNeg_mul_eq (P := P.restrict A)
      (P' := poissonMeasure r) hZmeas hYpmeas (ae_of_all _ hZfin) hYpfin hLaplace_restrict
    rw [Measure.restrict_apply_univ] at hMapA
    have hsingle : ∀ n : ℕ, P (A ∩ Z ⁻¹' {Yp n}) = P A * (poissonMeasure r) {n} := by
      intro n
      have h := congrArg (fun μ : Measure ℝ≥0∞ => μ {Yp n}) hMapA
      rw [Measure.map_apply hZmeas (measurableSet_singleton _),
        Measure.restrict_apply (hZmeas (measurableSet_singleton _)),
        Measure.smul_apply, smul_eq_mul] at h
      have hpre : Yp ⁻¹' {Yp n} = {n} := by
        ext m
        simp [Yp]
      rw [Measure.map_apply hYpmeas (measurableSet_singleton _), hpre] at h
      rw [Set.inter_comm]
      exact h
    let μA : Measure ℝ≥0∞ := (P.restrict A).map Z
    let νA : Measure ℝ≥0∞ := P A • ((poissonMeasure r).map Yp)
    have hμν : μA = νA := by
      have hScount : (Set.range Yp).Countable := Set.countable_range Yp
      refine Kallenberg.Internal.Measure.measure_ext_of_countable hScount ?_ ?_ ?_
      · rw [Measure.map_apply hZmeas (hScount.measurableSet.compl)]
        have hempty : Z ⁻¹' (Set.range Yp)ᶜ = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range]
          rcases hZnat ω with ⟨n, hn⟩
          simp [hn, Yp]
        rw [hempty, measure_empty]
      · rw [Measure.smul_apply, smul_eq_mul]
        have hpre : Yp ⁻¹' (Set.range Yp)ᶜ = ∅ := by
          ext n
          simp
        rw [Measure.map_apply hYpmeas hScount.measurableSet.compl, hpre, measure_empty, mul_zero]
      · intro x hx
        rcases hx with ⟨n, rfl⟩
        rw [Measure.smul_apply, smul_eq_mul]
        rw [Measure.map_apply hZmeas (measurableSet_singleton _),
          Measure.restrict_apply (hZmeas (measurableSet_singleton _))]
        have hpre : Yp ⁻¹' {Yp n} = {n} := by
          ext m
          simp [Yp]
        rw [Measure.map_apply hYpmeas (measurableSet_singleton _), hpre]
        rw [Set.inter_comm]
        exact hsingle n
    have hD_eq := congrArg (fun μ : Measure ℝ≥0∞ => μ D) hμν
    simp only [μA, νA, Measure.map_apply hZmeas hD, Measure.smul_apply, smul_eq_mul] at hD_eq
    rw [Measure.restrict_apply (hZmeas hD)] at hD_eq
    have hPD : P (Z ⁻¹' D) = ((poissonMeasure r).map Yp) D := by
      have h := congrArg (fun μ : Measure ℝ≥0∞ => μ D) hId.map_eq
      simpa [Measure.map_apply hZmeas hD] using h
    calc P (Z ⁻¹' D ∩ A) = P A * ((poissonMeasure r).map Yp) D := hD_eq
      _ = ((poissonMeasure r).map Yp) D * P A := mul_comm _ _
      _ = P (Z ⁻¹' D) * P A := by rw [hPD]
  exact ⟨hLawZ, hIndep⟩

/-- If an adapted real process has increments `X t - X s` independent of the past σ-field
`𝓕 s`, then the successive increments along any non-decreasing sequence are jointly
independent. -/
private lemma iIndepFun_increments_of_indep_past
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Adapted 𝓕 X)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => X t ω - X s ω) inferInstance) (𝓕 s) P)
    {n : ℕ} {t : ℕ → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω => X (t (i + 1)) ω - X (t i) ω) P := by
  let Z : ℕ → Ω → ℝ := fun k ω => X (t (k + 1)) ω - X (t k) ω
  have hZ : iIndepFun Z P := by
    rw [iIndepFun_iff_iIndep (fun _ => inferInstance)]
    refine iIndep_of_indep_initialSegments (m := fun k => MeasurableSpace.comap (Z k) inferInstance)
      fun k => ?_
    have hle : (⨆ j ∈ Set.Iic k, MeasurableSpace.comap (Z j) inferInstance) ≤ 𝓕 (t (k + 1)) := by
      refine iSup₂_le fun j hj => ?_
      have hjk : j ≤ k := hj
      have h1 : t (j + 1) ≤ t (k + 1) := ht (by omega)
      have h0 : t j ≤ t (k + 1) := (ht (Nat.le_succ j)).trans h1
      have hm1 : Measurable[𝓕 (t (k + 1))] (X (t (j + 1))) := hX.measurable_le h1
      have hm0 : Measurable[𝓕 (t (k + 1))] (X (t j)) := hX.measurable_le h0
      exact (hm1.sub hm0).comap_le
    have hindk := (hind (t (k + 1)) (t (k + 2)) (ht (Nat.le_succ (k + 1)))).symm
    exact indep_of_indep_of_le_left hindk hle
  have h := hZ.precomp (g := fun i : Fin n => (i : ℕ)) (fun i j hij => Fin.ext hij)
  simpa [Z] using h

/-- A stationary simple point process with a linear compensator for its augmented induced
filtration is a Poisson process of the corresponding rate. -/
private lemma exists_isPoissonProcess_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (h7 : ∃ c : ℝ≥0, IsCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P) P.completion
      (massProcess ξ) fun t _ ↦ (c : ℝ) * (t : ℝ)) :
    ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  classical
  rcases h7 with ⟨c, hcomp⟩
  let 𝓕 := (Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P
  have : IsProbabilityMeasure P.completion :=
    ⟨by change P Set.univ = 1; simp⟩
  have hright : 𝓕.IsRightContinuous := (augmentation_isLeast _ P).1.1
  have hcomplete : 𝓕.IsCompleteFor P.completion := (augmentation_isLeast _ P).1.2.1
  let η : Ω → Measure ℝ≥0 := goodVersion ξ
  have hηmeas : Measurable η := goodVersion_measurable hξ.measurable
  have hηTRM : IsTimeRandomMeasure η := goodVersion_isTimeRandomMeasure hξ.measurable
  have h0 : ∀ s : ℝ≥0, P.bind ξ {s} = 0 := fun s =>
    bind_singleton_eq_zero_of_isStationaryOnHalfLine hξ.toIsRandomMeasure hst s
  have hηξ : ∀ᵐ ω ∂P, η ω = ξ ω :=
    goodVersion_eq_ae hξ hs (ae_measure_singleton_zero_of_bind hξ.measurable 0 (h0 0))
  let η' : NullMeasurableSpace Ω P → Measure ℝ≥0 := η
  let ξ' : NullMeasurableSpace Ω P → Measure ℝ≥0 := ξ
  have hηmeas' : Measurable η' :=
    (hηmeas.nullMeasurable (μ := P)).measurable'
  have hη' : IsTimeRandomMeasure η' :=
    { measurable := hηmeas'
      measure_zero := fun ω => hηTRM.measure_zero ω
      isBoundedlyFinite := fun ω => hηTRM.isBoundedlyFinite ω }
  have hηξ' : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, η' ω = ξ' ω := hηξ
  have hadapt : Adapted 𝓕 (massProcess η') :=
    massProcess_adapted_of_ae_eq hξ.measurable hηξ
  have hXeq : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      ∀ t : ℝ≥0, massProcess η' t ω = massProcess ξ' t ω := by
    filter_upwards [hηξ'] with ω hω t
    simp [massProcess, hω]
  have hXrc : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      IsRightContinuous fun t => massProcess η' t ω :=
    ae_of_all _ fun ω =>
      rightContinuous_Ioc_toReal_of_isBoundedlyFinite (hη'.isBoundedlyFinite ω)
  have hcomp_η : IsCompensator 𝓕 P.completion (massProcess η')
      (fun t _ => (c : ℝ) * (t : ℝ)) :=
    isCompensator_of_ae_eq hcomplete hcomp hXeq hXrc
  have hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, η' ω {r} = 0 := by
    intro r
    have hξr : ∀ᵐ ω ∂P, ξ ω {r} = 0 :=
      ae_measure_singleton_zero_of_bind hξ.measurable r (h0 r)
    have hξr' : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ξ' ω {r} = 0 := hξr
    filter_upwards [hξr', hηξ'] with ω h1 h2
    rw [h2, h1]
  have hstep : ∀ {s t : ℝ≥0}, s ≤ t →
      HasLaw (fun ω : NullMeasurableSpace Ω P => η' ω (Set.Ioc s t))
        ((poissonMeasure (c * (t - s))).map fun n : ℕ => (n : ℝ≥0∞)) P.completion ∧
      Indep (MeasurableSpace.comap (fun ω : NullMeasurableSpace Ω P => η' ω (Set.Ioc s t))
        inferInstance) (𝓕 s) P.completion := by
    intro s t hst
    exact increment_law_and_indep_of_isCompensator hright hcomplete hη'
      (fun ω => goodVersion_isSimplePointMeasure ξ ω) hadapt c hcomp_η hnoatom hst
  have hind_real : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω : NullMeasurableSpace Ω P =>
        massProcess η' t ω - massProcess η' s ω) inferInstance) (𝓕 s) P.completion := by
    intro s t hst
    have h1 := (hstep hst).2
    have hfun : (fun ω : NullMeasurableSpace Ω P => massProcess η' t ω - massProcess η' s ω) =
        (ENNReal.toReal ∘ fun ω => η' ω (Set.Ioc s t)) := by
      funext ω
      exact massProcess_sub_eq hη' hst ω
    rw [hfun]
    exact indep_of_indep_of_le_left h1
      (MeasurableSpace.comap_le_comap_of_eq_comp (f := fun ω : NullMeasurableSpace Ω P =>
        η' ω (Set.Ioc s t)) ENNReal.toReal ENNReal.measurable_toReal rfl)
  have hRealIndep : ∀ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      iIndepFun (fun (i : Fin n) (ω : NullMeasurableSpace Ω P) =>
        massProcess η' (t (i + 1)) ω - massProcess η' (t i) ω) P.completion := by
    intro n t ht
    exact iIndepFun_increments_of_indep_past hadapt hind_real ht
  have hIndep : ∀ (n : ℕ) (t : ℕ → ℝ≥0), Monotone t →
      iIndepFun (fun (i : Fin n) (ω : NullMeasurableSpace Ω P) =>
        η' ω (Set.Ioc (t i) (t (i + 1)))) P.completion := by
    intro n t ht
    have h1 := (hRealIndep n t ht).comp
      (fun _ => ENNReal.ofReal) (fun _ => ENNReal.measurable_ofReal)
    refine h1.congr fun i => ?_
    refine ae_of_all _ fun ω => ?_
    have hst : t i ≤ t (i + 1) := ht (Nat.le_succ _)
    rw [Function.comp_apply, massProcess_sub_eq hη' hst ω]
    exact ENNReal.ofReal_toReal ((hη'.isBoundedlyFinite ω).measure_lt_top_of_isBounded
      (Metric.isBounded_Ioc (t i) (t (i + 1)))).ne
  have hPI : Kallenberg.Internal.JumpProcess.HasPoissonIncrements
      (fun (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) => η' ω (Set.Iic t))
      (fun (s t : ℝ≥0) (ω : NullMeasurableSpace Ω P) => η' ω (Set.Ioc s t))
      c P.completion := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ae_of_all _ fun ω => ?_
      have h0set : Set.Iic (0 : ℝ≥0) = {0} := by ext x; simp
      rw [h0set]
      exact goodVersion_zero_at_zero ξ ω
    · intro s t hst
      refine ae_of_all _ fun ω => ?_
      have hun : Set.Iic t = Set.Iic s ∪ Set.Ioc s t := by
        ext x
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx
          by_cases hxs : x ≤ s
          · exact Or.inl hxs
          · exact Or.inr ⟨lt_of_not_ge hxs, hx⟩
        · rintro (hx | ⟨hxs, hxt⟩)
          · exact hx.trans hst
          · exact hxt
      rw [hun, measure_union ?_ measurableSet_Ioc]
      exact Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1 hx2.1
    · intro s t hst
      exact (hstep hst).1
    · exact hIndep
  have hpois_η : IsPoissonProcess η' (c • lebesgueNNReal) P.completion :=
    Kallenberg.Internal.JumpProcess.isPoissonProcess_of_Iic hηmeas' hPI
  have hdist : IdentDistrib ξ η' P P.completion := by
    refine ⟨hξ.measurable.aemeasurable, hηmeas'.aemeasurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hξ.measurable hB, Measure.map_apply hηmeas' hB]
    have hset : (ξ' ⁻¹' B : Set (NullMeasurableSpace Ω P)) =ᵐ[P.completion]
        (η' ⁻¹' B : Set (NullMeasurableSpace Ω P)) := by
      filter_upwards [hηξ'] with ω hω
      simp [hω]
    rw [← Measure.completion_apply P (ξ' ⁻¹' B)]
    exact measure_congr (μ := P.completion) hset
  exact ⟨c, Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hξ.measurable hdist hpois_η⟩

/-- [kallenberg2021], Corollary 15.12, for a stationary simple point process `ξ` on `ℝ₊`: the
Poisson, independent-increment, Poisson-mass, exponential-renewal and linear-compensator criteria
are equivalent. -/
theorem stationaryPoissonCriteria_tfae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0}
    (hξ : IsPointProcess ξ P) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    [∃ μ : Measure ℝ≥0, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P,
      ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P,
      HasIndepMasses ξ P,
      ∀ B, MeasurableSet B → Bornology.IsBounded B → HasPoissonLaw (fun ω ↦ ξ ω B) P,
      (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
        (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
        iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P,
      (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
        (∀ n, 1 ≤ n → HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
        iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P,
      ∃ c : ℝ≥0, IsCompensator (Ω := NullMeasurableSpace Ω P)
        ((Filtration.ofTimeMeasure ξ hξ.measurable).augmentation P) P.completion
        (massProcess ξ) fun t _ ↦ c * t].TFAE := by
  have h134 := isPoissonProcess_iff_hasIndepMasses_and_hasIndepMasses_iff_hasPoissonLaw hξ hs hst
  tfae_have 1 ↔ 2 := exists_isPoissonProcess_smul_lebesgueNNReal_iff hξ hst
  tfae_have 1 ↔ 3 := h134.1
  tfae_have 3 ↔ 4 := h134.2
  tfae_have 2 ↔ 5 := exists_isPoissonProcess_smul_lebesgueNNReal_iff_exp_spacing hξ hs
  tfae_have 2 ↔ 6 := ⟨exp_spacing_from_one_of_exists_isPoissonProcess_smul_lebesgueNNReal,
    fun h6 => exists_isPoissonProcess_smul_lebesgueNNReal_of_exp_spacing_from_one hξ hs hst h6⟩
  tfae_have 2 → 7 := isCompensator_of_isPoissonProcess hξ hs hst
  tfae_have 7 → 2 := exists_isPoissonProcess_of_isCompensator hξ hs hst
  tfae_finish

end Kallenberg.Internal.PointProcesses
