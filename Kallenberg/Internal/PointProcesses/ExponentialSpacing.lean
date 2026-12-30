/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.RandomWalk.StationaryRenewal
public import Kallenberg.Internal.PointProcesses.GoodVersionAndMassProcess
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria

/-! # ExponentialSpacing

Exponential spacing criteria for stationary Poisson processes: the exponential law of the spacings,
its equilibrium delay, and the right exponential spacing criterion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- A process almost surely equal to zero is a Poisson process of zero intensity. -/
lemma isPoissonProcess_zero_of_ae_eq_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0}
    (hξm : Measurable ξ) (hzero : ∀ᵐ ω ∂P, ξ ω = 0) :
    IsPoissonProcess ξ ((0 : ℝ≥0) • lebesgueNNReal) P := by
  have hdist : IdentDistrib ξ (fun _ : Ω => (0 : Measure ℝ≥0)) P P :=
    IdentDistrib.of_ae_eq hξm.aemeasurable hzero
  exact Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hξm hdist
    zero_isPoissonProcess_and_pointTime_eq_top.2.1

/-- Criterion (2) implies criterion (5): a Poisson process of rate `c > 0` has almost surely finite
points and i.i.d. exponential spacings; for `c = 0` it is almost surely zero. -/
lemma exists_isPoissonProcess_smul_lebesgueNNReal_imp_exp_spacing
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0}
    (h : ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
      (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P := by
  rcases h with ⟨c, hc⟩
  by_cases hc0 : c = 0
  · left
    subst c
    have hnu : ((0 : ℝ≥0) • lebesgueNNReal) Set.univ = 0 := by simp
    have hlaw := hc.hasLaw_apply Set.univ MeasurableSet.univ (by rw [hnu]; simp)
    rw [hnu] at hlaw
    simp only [ENNReal.toNNReal_zero] at hlaw
    have hmap : ((poissonMeasure (0 : ℝ≥0)).map fun n : ℕ => (n : ℝ≥0∞)) =
        Measure.dirac (0 : ℝ≥0∞) := by
      rw [poissonMeasure_zero, Measure.map_dirac]
      simp
    rw [hmap] at hlaw
    have hae : (fun ω => ξ ω Set.univ) =ᵐ[P] fun _ => (0 : ℝ≥0∞) :=
      hlaw.ae_eq_of_dirac
    filter_upwards [hae] with ω hω
    exact Measure.measure_univ_eq_zero.mp hω
  · right
    have hcpos : 0 < c := pos_iff_ne_zero.mpr hc0
    obtain ⟨hfin, hlaw, hind⟩ :=
      Kallenberg.Internal.JumpProcess.iid_pointSpacing_of_isPoissonProcess hcpos hc
    exact ⟨hfin, (c : ℝ), NNReal.coe_pos.mpr hcpos, hlaw, hind⟩

/-- Criterion (5) implies criterion (2): either `ξ` is zero, or its i.i.d. exponential spacings give
a Poisson process by Bateman's theorem. -/
lemma exp_spacing_imp_exists_isPoissonProcess_smul_lebesgueNNReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (h : (∀ᵐ ω ∂P, ξ ω = 0) ∨ (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧ ∃ c : ℝ, 0 < c ∧
      (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
      iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P) :
    ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  rcases h with hzero | ⟨hfin, c, hc, hlaw, hind⟩
  · exact ⟨0, isPoissonProcess_zero_of_ae_eq_zero hξ.measurable hzero⟩
  · let c' : ℝ≥0 := Real.toNNReal c
    have hc' : 0 < c' := Real.toNNReal_pos.mpr hc
    have hcR : (c' : ℝ) = c := Real.coe_toNNReal c hc.le
    refine ⟨c', Kallenberg.Internal.JumpProcess.isPoissonProcess_of_iid_pointSpacing hξ.measurable hs
      hfin hc' ?_ hind⟩
    intro n
    simpa [hcR] using hlaw n

/-- For a stationary simple point process, criteria (1), (3) and (4) are equivalent by the
fixed-atom-free Poisson criteria. -/
lemma isPoissonProcess_iff_hasIndepMasses_and_hasIndepMasses_iff_hasPoissonLaw
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ((∃ μ : Measure ℝ≥0, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) ↔ HasIndepMasses ξ P) ∧
      (HasIndepMasses ξ P ↔
        ∀ B, MeasurableSet B → Bornology.IsBounded B → HasPoissonLaw (fun ω ↦ ξ ω B) P) := by
  have h0 : ∀ s : ℝ≥0, P.bind ξ {s} = 0 := fun s =>
    bind_singleton_eq_zero_of_isStationaryOnHalfLine hξ.toIsRandomMeasure hst s
  have h := poissonCriteria_tfae hξ hs h0
  exact ⟨h.out 1 2, h.out 2 3⟩

/-! ### Compensators from independent increments -/

/-- Comparison of `timeToENNReal` with a finite bound. -/
private lemma timeToENNReal_le_coe_iff (x : WithTop ℝ≥0) (t : ℝ≥0) :
    timeToENNReal x ≤ (t : ℝ≥0∞) ↔ x ≤ (t : WithTop ℝ≥0) := by
  rcases x with _ | a
  · change (⊤ : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top t))
      (not_le_of_gt (WithTop.coe_lt_top t))
  · change (a : ℝ≥0∞) ≤ (t : ℝ≥0∞) ↔ (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)
    rfl

/-- Point times of a pointwise simple random measure are measurable as `ℝ≥0∞`-valued variables. -/
private lemma aemeasurable_timeToENNReal_pointTime {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → Measure ℝ≥0} (hηm : Measurable η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure) (n : ℕ) :
    AEMeasurable (fun ω => timeToENNReal (pointTime (η ω) n)) P := by
  rcases n with _ | m
  · have h0 : (fun ω => timeToENNReal (pointTime (η ω) 0)) = fun _ => (0 : ℝ≥0∞) := by
      funext ω
      rw [Kallenberg.Internal.JumpProcess.pointTime_zero]
      rfl
    rw [h0]
    exact measurable_const.aemeasurable
  · refine (measurable_of_Iic ?_).aemeasurable
    intro x
    by_cases hx : x = ⊤
    · subst x
      simp
    · let r : ℝ≥0 := x.toNNReal
      have hxr : (r : ℝ≥0∞) = x := ENNReal.coe_toNNReal hx
      rw [← hxr]
      have hset : (fun ω => timeToENNReal (pointTime (η ω) (m + 1))) ⁻¹' Set.Iic (r : ℝ≥0∞) =
          {ω | ((m + 1 : ℕ) : ℝ≥0∞) ≤ η ω (Set.Iic r)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        rw [timeToENNReal_le_coe_iff,
          Kallenberg.Internal.JumpProcess.pointTime_le_iff_of_simple (hsimple ω) (m + 1) r,
          ← Kallenberg.Internal.JumpProcess.isSimplePointMeasure_coe_pointCount (hsimple ω) r]
        exact Nat.cast_le.symm
      rw [hset]
      exact measurableSet_le measurable_const
        ((Measure.measurable_coe measurableSet_Iic).comp hηm)

/-- Spacings of a pointwise simple random measure with almost surely finite point times are
almost everywhere measurable. -/
private lemma aemeasurable_pointSpacing_of_forall_simple {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {η : Ω → Measure ℝ≥0} (hηm : Measurable η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hfin : ∀ᵐ ω ∂P, ∀ n, pointTime (η ω) n ≠ ⊤) (n : ℕ) :
    AEMeasurable (fun ω => pointSpacing (η ω) n) P := by
  have h1 := aemeasurable_timeToENNReal_pointTime (P := P) hηm hsimple (n + 1)
  have h2 := aemeasurable_timeToENNReal_pointTime (P := P) hηm hsimple n
  have hfun : (fun ω => pointSpacing (η ω) n) =ᵐ[P]
      fun ω => (timeToENNReal (pointTime (η ω) (n + 1))).toReal -
        (timeToENNReal (pointTime (η ω) n)).toReal := by
    filter_upwards [hfin] with ω hω
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (hω (n + 1))
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (hω n)
    dsimp only [pointSpacing]
    rw [← ha, ← hb]
    change ((a : ℝ) - (b : ℝ)) = ((a : ℝ≥0∞).toReal - (b : ℝ≥0∞).toReal)
    simp
  refine ((ENNReal.measurable_toReal.comp_aemeasurable h1).sub
    (ENNReal.measurable_toReal.comp_aemeasurable h2)).congr ?_
  exact hfun.symm

/-- The sum of the first `n + 1` spacings is the `(n + 1)`-st point time. -/
private lemma sum_pointSpacing_eq_pointTime_untopD (η : Measure ℝ≥0) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), pointSpacing η k) =
      (((pointTime η (n + 1)).untopD 0 : ℝ≥0) : ℝ) := by
  induction n with
  | zero =>
      simp [pointSpacing, Kallenberg.Internal.JumpProcess.pointTime_zero]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pointSpacing]
      ring

/-- A prefix sum written with the first term separated. -/
private lemma sum_prefix_eq_zero_add {Ω : Type*} {S : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) :
    S 0 ω + ∑ k ∈ Finset.range n, S (k + 1) ω = ∑ k ∈ Finset.range (n + 1), S k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hleft : S 0 ω + ∑ k ∈ Finset.range (n + 1), S (k + 1) ω =
          (S 0 ω + ∑ k ∈ Finset.range n, S (k + 1) ω) + S (n + 1) ω := by
        rw [Finset.sum_range_succ]
        ring
      rw [hleft, ih]
      exact (Finset.sum_range_succ (fun k => S k ω) (n + 1)).symm

/-- The occupation measure of the point-time sequence of a simple point measure with finite point
times is the pushforward of the measure by the inclusion of `ℝ≥0` in `ℝ`. -/
private lemma occupationMeasure_eq_map_of_simple_finite {X : ℕ → ℝ} {η : Measure ℝ≥0}
    (hsimple : η.IsSimplePointMeasure) (hfin : ∀ n, pointTime η n ≠ ⊤)
    (hX : ∀ n, X n = (((pointTime η (n + 1)).untopD 0 : ℝ≥0) : ℝ)) :
    Measure.sum (fun n : ℕ => Measure.dirac (X n)) = η.map ((↑) : ℝ≥0 → ℝ) := by
  have hspec := (Kallenberg.Internal.JumpProcess.pointTime_spec hsimple).1
  calc
    Measure.sum (fun n : ℕ => Measure.dirac (X n))
        = Measure.sum (fun n : ℕ => Measure.dirac
            (((pointTime η (n + 1)).untopD 0 : ℝ≥0) : ℝ)) := by
          apply Measure.sum_congr
          intro n
          rw [hX n]
    _ = Measure.map ((↑) : ℝ≥0 → ℝ)
          (Measure.sum (fun n : ℕ => Measure.dirac
            ((pointTime η (n + 1)).untopD 0 : ℝ≥0))) := by
          rw [Measure.map_sum measurable_coe_nnreal_real.aemeasurable]
          simp [Measure.map_dirac]
    _ = Measure.map ((↑) : ℝ≥0 → ℝ) η := by
          congr 1
          conv_rhs => rw [hspec]
          let e : ℕ ≃ {n : ℕ // pointTime η (n + 1) ≠ ⊤} :=
            { toFun := fun n => ⟨n, hfin (n + 1)⟩
              invFun := fun n => n.1
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have h := Measure.sum_comp_equiv e
            (fun i : {n : ℕ // pointTime η (n + 1) ≠ ⊤} =>
              Measure.dirac ((pointTime η (i.1 + 1)).untopD 0 : ℝ≥0))
          simpa [e, Function.comp_def] using h

/-- Stationarity on the half-line depends only on the law of the random measure. -/
private lemma isStationaryOnHalfLine_congr {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → Measure ℝ} (hfg : f =ᵐ[P] g) :
    IsStationaryOnHalfLine f P ↔ IsStationaryOnHalfLine g P := by
  have hfg_t : ∀ t : ℝ≥0, (fun ω => (f ω).futureFrom (t : ℝ)) =ᵐ[P]
      (fun ω => (g ω).futureFrom (t : ℝ)) := by
    intro t
    filter_upwards [hfg] with ω hω
    rw [hω]
  constructor
  · intro hf t
    have hdist := hf t
    refine ⟨?_, ?_, ?_⟩
    · exact hdist.aemeasurable_fst.congr (hfg_t t)
    · exact hdist.aemeasurable_snd.congr (hfg_t 0)
    · calc Measure.map (fun ω => (g ω).futureFrom (t : ℝ)) P
          = Measure.map (fun ω => (f ω).futureFrom (t : ℝ)) P :=
            (Measure.map_congr (hfg_t t)).symm
        _ = Measure.map (fun ω => (f ω).futureFrom (0 : ℝ)) P := hdist.map_eq
        _ = Measure.map (fun ω => (g ω).futureFrom (0 : ℝ)) P :=
            Measure.map_congr (hfg_t 0)
  · intro hg t
    have hdist := hg t
    refine ⟨?_, ?_, ?_⟩
    · exact hdist.aemeasurable_fst.congr (hfg_t t).symm
    · exact hdist.aemeasurable_snd.congr (hfg_t 0).symm
    · calc Measure.map (fun ω => (f ω).futureFrom (t : ℝ)) P
          = Measure.map (fun ω => (g ω).futureFrom (t : ℝ)) P :=
            (Measure.map_congr (hfg_t t).symm).symm
        _ = Measure.map (fun ω => (g ω).futureFrom (0 : ℝ)) P := hdist.map_eq
        _ = Measure.map (fun ω => (f ω).futureFrom (0 : ℝ)) P :=
            Measure.map_congr (hfg_t 0).symm

/-! ### The exponential law and its equilibrium delay -/

/-- The exponential law has no mass on `(-∞, 0)`. -/
private lemma expMeasure_Iio_zero (c : ℝ) : expMeasure c (Set.Iio 0) = 0 := by
  change (volume.withDensity (exponentialPDF c)) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  rw [setLIntegral_congr_fun measurableSet_Iio (g := fun _ => 0)]
  · simp
  · intro x hx
    exact exponentialPDF_of_neg hx

/-- The cumulative mass of the exponential law on `(-∞, t]`. -/
private lemma expMeasure_Iic_eq (c : ℝ) (hc : 0 < c) (t : ℝ) :
    expMeasure c (Set.Iic t) =
      if 0 ≤ t then ENNReal.ofReal (1 - Real.exp (-(c * t))) else 0 := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  rw [← ofReal_cdf (expMeasure c) t, cdf_expMeasure_eq hc t]
  split_ifs <;> simp

/-- The tail mass of the exponential law on `(t, ∞)`. -/
private lemma expMeasure_Ioi_eq (c : ℝ) (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure c (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(c * t))) := by
  have : IsProbabilityMeasure (expMeasure c) := isProbabilityMeasure_expMeasure hc
  have hcompl : expMeasure c (Set.Ioi t) = 1 - expMeasure c (Set.Iic t) := by
    have h := measure_compl (μ := expMeasure c) (s := Set.Iic t) measurableSet_Iic
      (measure_ne_top _ _)
    simpa [Set.compl_Iic] using h
  rw [hcompl, expMeasure_Iic_eq c hc t, ite_eq_left ht]
  rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (Real.exp (-(c * t))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

/-- The mean of the exponential law of rate `c`. -/
private lemma lintegral_ofReal_id_expMeasure (c : ℝ) (hc : 0 < c) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c) = ENNReal.ofReal c⁻¹ := by
  have hμ : expMeasure c (Set.Iio 0) = 0 := expMeasure_Iio_zero c
  have hnn : 0 ≤ᵐ[expMeasure c] (fun x : ℝ => x) :=
    Kallenberg.Internal.Renewal.ae_nonneg_of_measure_Iio_eq_zero hμ
  have hlayer := lintegral_eq_lintegral_meas_lt (expMeasure c) hnn aemeasurable_id
  have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ), expMeasure c {a : ℝ | t < a}) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change expMeasure c {a : ℝ | t < a} = ENNReal.ofReal (Real.exp (-(c * t)))
    rw [show {a : ℝ | t < a} = Set.Ioi t from rfl]
    exact expMeasure_Ioi_eq c hc (le_of_lt ht)
  have hint_exp : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi 0) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
  have hnonneg_exp : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun t : ℝ => Real.exp (-(c * t))) :=
    ae_of_all _ fun t => (Real.exp_pos _).le
  have hreal := (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Set.Ioi 0))
    hint_exp hnonneg_exp).symm
  have hval : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = c⁻¹ := by
    have h := integral_exp_mul_Ioi (a := -c) (by linarith) (0 : ℝ)
    have h' : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-c) * t) := by
      congr 1
      funext t
      ring_nf
    rw [h', h]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
    exact one_div c
  calc
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c)
        = ∫⁻ t in Set.Ioi (0 : ℝ), expMeasure c {a : ℝ | t < a} := hlayer
    _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) := hcongr
    _ = ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t))) := hreal
    _ = ENNReal.ofReal c⁻¹ := by rw [hval]

/-- The exponential law is its own equilibrium delay. -/
private lemma equilibriumDelay_expMeasure (c : ℝ) (hc : 0 < c) :
    (expMeasure c).equilibriumDelay = expMeasure c := by
  let M : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c)
  have hM : M = ENNReal.ofReal c⁻¹ := lintegral_ofReal_id_expMeasure c hc
  have hMinv : M⁻¹ = ENNReal.ofReal c := by
    rw [hM, ENNReal.ofReal_inv_of_pos hc, inv_inv]
  rw [Measure.equilibriumDelay, hMinv]
  have htail : (fun s : ℝ => expMeasure c (Set.Ioi s)) =ᵐ[volume.restrict (Set.Ici (0 : ℝ))]
      fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    exact expMeasure_Ioi_eq c hc hs
  rw [withDensity_congr_ae htail]
  have hmeas_exp : Measurable (fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id).neg)
  rw [← withDensity_smul _ hmeas_exp]
  have hdensity_eq : (ENNReal.ofReal c • (fun s : ℝ => ENNReal.ofReal (Real.exp (-(c * s))))) =ᵐ[
      volume.restrict (Set.Ici (0 : ℝ))] exponentialPDF c := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [exponentialPDF_of_nonneg hs, ← ENNReal.ofReal_mul hc.le]
  rw [withDensity_congr_ae hdensity_eq]
  have hrestrict : (volume.restrict (Set.Ici (0 : ℝ))).withDensity (exponentialPDF c) =
      volume.withDensity (exponentialPDF c) := by
    rw [← withDensity_indicator measurableSet_Ici]
    congr 1
    funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) from hx)]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) from hx)]
      exact (exponentialPDF_of_neg (lt_of_not_ge hx)).symm
  rw [hrestrict]
  rfl

/-- Under stationarity, i.i.d. exponential spacings from the second spacing on force the first
spacing to be exponential as well, and hence the point process to be Poisson. -/
lemma right_exp_spacing_imp_exists_isPoissonProcess_smul_lebesgueNNReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hfin_ξ : ∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤)
    (c : ℝ) (hc : 0 < c)
    (hlaw_ξ : ∀ n, 1 ≤ n → HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P)
    (hind_ξ : iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P) :
    ∃ c' : ℝ≥0, IsPoissonProcess ξ (c' • lebesgueNNReal) P := by
  classical
  have h0 : ∀ s : ℝ≥0, P.bind ξ {s} = 0 := fun s =>
    bind_singleton_eq_zero_of_isStationaryOnHalfLine hξ.toIsRandomMeasure hst s
  have h0ae : ∀ᵐ ω ∂P, ξ ω {0} = 0 := ae_measure_singleton_zero_of_bind hξ.measurable 0 (h0 0)
  let η : Ω → Measure ℝ≥0 := goodVersion ξ
  have hηmeas : Measurable η := goodVersion_measurable hξ.measurable
  have hη : IsTimeRandomMeasure η := goodVersion_isTimeRandomMeasure hξ.measurable
  have hsimple_η : ∀ ω, (η ω).IsSimplePointMeasure := goodVersion_isSimplePointMeasure ξ
  have hηξ : ∀ᵐ ω ∂P, η ω = ξ ω := goodVersion_eq_ae hξ hs h0ae
  have hfin_η : ∀ᵐ ω ∂P, ∀ n, pointTime (η ω) n ≠ ⊤ := by
    filter_upwards [hfin_ξ, hηξ] with ω hf hEq n
    rw [hEq]
    exact hf n
  have hspac_η : ∀ n : ℕ, (fun ω => pointSpacing (η ω) n) =ᵐ[P]
      (fun ω => pointSpacing (ξ ω) n) := by
    intro n
    filter_upwards [hηξ] with ω hEq
    rw [hEq]
  have hlaw_η : ∀ n, 1 ≤ n → HasLaw (fun ω ↦ pointSpacing (η ω) n) (expMeasure c) P := by
    intro n hn
    exact (hlaw_ξ n hn).congr (hspac_η n)
  have hind_η : iIndepFun (fun n ↦ fun ω => pointSpacing (η ω) n) P :=
    hind_ξ.congr (fun n => (hspac_η n).symm)
  have hmap_ae : (fun ω => (η ω).map ((↑) : ℝ≥0 → ℝ)) =ᵐ[P]
      (fun ω => (ξ ω).map ((↑) : ℝ≥0 → ℝ)) := by
    filter_upwards [hηξ] with ω hEq
    rw [hEq]
  have hst_η : IsStationaryOnHalfLine (fun ω => (η ω).map ((↑) : ℝ≥0 → ℝ)) P :=
    (isStationaryOnHalfLine_congr hmap_ae).mpr hst
  let S : ℕ → Ω → ℝ := fun n ω => pointSpacing (η ω) n
  have hS_aem : ∀ n, AEMeasurable (S n) P := fun n =>
    aemeasurable_pointSpacing_of_forall_simple (P := P) hηmeas hsimple_η hfin_η n
  let X : ℕ → Ω → ℝ := fun n ω => S 0 ω + ∑ k ∈ Finset.range n, S (k + 1) ω
  have hX_eq : ∀ n ω, X n ω = (((pointTime (η ω) (n + 1)).untopD 0 : ℝ≥0) : ℝ) := by
    intro n ω
    dsimp only [X]
    rw [sum_prefix_eq_zero_add (S := S) n ω]
    dsimp only [S]
    rw [sum_pointSpacing_eq_pointTime_untopD]
  have hocc_ae : ∀ᵐ ω ∂P, occupationMeasure X ω = (η ω).map ((↑) : ℝ≥0 → ℝ) := by
    filter_upwards [hfin_η] with ω hω
    exact occupationMeasure_eq_map_of_simple_finite (hsimple_η ω) hω (fun n => hX_eq n ω)
  have hst_occ : IsStationaryOnHalfLine (occupationMeasure X) P :=
    (isStationaryOnHalfLine_congr hocc_ae).mpr hst_η
  let ν : Measure ℝ := P.map (X 0)
  have hX0_eqS : (fun ω => X 0 ω) = fun ω => S 0 ω := by
    funext ω
    simp [X]
  have hX0_aem : AEMeasurable (fun ω => X 0 ω) P := by
    rw [hX0_eqS]
    exact hS_aem 0
  have hX0law : HasLaw (fun ω => X 0 ω) ν P := hasLaw_map hX0_aem
  have hdisj : Disjoint ({0} : Set ℕ) (Set.Ici 1) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp at hx1 hx2
    omega
  have hset := hind_η.indepFun_set₀ (I := ({0} : Set ℕ)) (J := Set.Ici 1) hdisj hS_aem
  have hφ : Measurable (fun y : (({0} : Set ℕ) → ℝ) => y ⟨0, by simp⟩) :=
    measurable_pi_apply _
  have hψ : Measurable (fun z : (Set.Ici 1 → ℝ) => fun n : ℕ => z ⟨n + 1, by simp⟩) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hcomp := hset.comp
    (φ := fun y : (({0} : Set ℕ) → ℝ) => y ⟨0, by simp⟩)
    (ψ := fun z : (Set.Ici 1 → ℝ) => fun n : ℕ => z ⟨n + 1, by simp⟩) hφ hψ
  have hIndS : IndepFun (fun ω => S 0 ω) (fun ω n => S (n + 1) ω) P := by
    simpa [Function.comp_def, S] using hcomp
  have hInd : IndepFun (fun ω => X 0 ω) (fun ω n => S (n + 1) ω) P :=
    hIndS.congr (EventuallyEq.of_eq hX0_eqS.symm) (EventuallyEq.refl _ _)
  have hXfrom : IsRandomWalkFrom X (expMeasure c) ν P := by
    rw [Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum]
    refine ⟨hX0law, fun n ω => S (n + 1) ω, ?_, ?_, ?_, ?_⟩
    · exact hind_η.precomp (add_left_injective 1)
    · intro n
      exact hlaw_η (n + 1) (by omega)
    · exact hInd
    · filter_upwards with ω
      intro n
      simp [X]
  have hμ0 : (expMeasure c) (Set.Iio 0) = 0 := expMeasure_Iio_zero c
  have hX0_nonneg : ∀ ω, 0 ≤ X 0 ω := by
    intro ω
    rw [hX_eq 0 ω]
    exact NNReal.coe_nonneg _
  have hν0 : ν (Set.Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX0_aem measurableSet_Iio]
    have hempty : (fun ω => X 0 ω) ⁻¹' Set.Iio 0 = ∅ := by
      ext ω
      simp [Set.mem_Iio, hX0_nonneg ω]
    rw [hempty, measure_empty]
  have hpos : 0 < ∫⁻ x, ENNReal.ofReal x ∂(expMeasure c) := by
    rw [lintegral_ofReal_id_expMeasure c hc]
    exact ENNReal.ofReal_pos.mpr (inv_pos.mpr hc)
  have hstat := (Kallenberg.Internal.Renewal.isStationaryOnHalfLine_iff_eq_equilibriumDelay
    hXfrom hμ0 hν0 hpos).1 hst_occ
  have hν_exp : ν = expMeasure c := by
    rw [hstat.2, equilibriumDelay_expMeasure c hc]
  have hX0law_exp : HasLaw (fun ω => X 0 ω) (expMeasure c) P := by
    rwa [hν_exp] at hX0law
  have hlaw0_η : HasLaw (fun ω => pointSpacing (η ω) 0) (expMeasure c) P := by
    have hX0_eq0 : (fun ω => X 0 ω) = fun ω => pointSpacing (η ω) 0 := hX0_eqS
    exact hX0law_exp.congr (EventuallyEq.of_eq hX0_eq0.symm)
  have hlaw0_ξ : HasLaw (fun ω => pointSpacing (ξ ω) 0) (expMeasure c) P :=
    hlaw0_η.congr (hspac_η 0).symm
  have hlaw_ξ_all : ∀ n, HasLaw (fun ω => pointSpacing (ξ ω) n) (expMeasure c) P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hlaw0_ξ
    · exact hlaw_ξ n hn
  let c' : ℝ≥0 := Real.toNNReal c
  have hc' : 0 < c' := Real.toNNReal_pos.mpr hc
  have hcR : (c' : ℝ) = c := Real.coe_toNNReal c hc.le
  refine ⟨c', Kallenberg.Internal.JumpProcess.isPoissonProcess_of_iid_pointSpacing hξ.measurable hs
    hfin_ξ hc' ?_ hind_ξ⟩
  intro n
  simpa [hcR] using hlaw_ξ_all n

/-- The exponential integral of a Poisson random variable: the moment-generating function of
`poissonMeasure r` at `-(t : ℝ)`. -/
lemma integral_expNeg_mul_poissonMeasure (r t : ℝ≥0) :
    ∫ n : ℕ, ENNReal.expNeg ((t : ℝ≥0∞) * (n : ℝ≥0∞)) ∂poissonMeasure r =
      Real.exp (-(r : ℝ) * (1 - Real.exp (-(t : ℝ)))) := by
  have hpt : ∀ n : ℕ, ENNReal.expNeg ((t : ℝ≥0∞) * (n : ℝ≥0∞)) =
      Real.exp (-(t : ℝ) * (n : ℝ)) := by
    intro n
    have ht : (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    have hn : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    have hmul : (t : ℝ≥0∞) * (n : ℝ≥0∞) = ENNReal.ofReal ((t : ℝ) * (n : ℝ)) := by
      rw [ht, hn, ← ENNReal.ofReal_mul (NNReal.coe_nonneg t)]
    rw [hmul, ENNReal.expNeg_ofReal (by positivity)]
    congr 1
    ring
  simp_rw [hpt]
  rw [integral_poissonMeasure r (fun n : ℕ => Real.exp (-(t : ℝ) * (n : ℝ)))]
  let z : ℝ := (r : ℝ) * Real.exp (-(t : ℝ))
  have hzsum : HasSum (fun n : ℕ => z ^ n / ((n.factorial : ℕ) : ℝ)) (Real.exp z) := by
    have h := NormedSpace.expSeries_div_hasSum_exp z
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hsum : HasSum (fun n : ℕ => Real.exp (-(r : ℝ)) * (z ^ n / ((n.factorial : ℕ) : ℝ)))
      (Real.exp (-(r : ℝ)) * Real.exp z) := hzsum.mul_left _
  have hterm : ∀ n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / ((n.factorial : ℕ) : ℝ)) *
      Real.exp (-(t : ℝ) * (n : ℝ)) = Real.exp (-(r : ℝ)) * (z ^ n / ((n.factorial : ℕ) : ℝ)) := by
    intro n
    have hzpow : z ^ n = (r : ℝ) ^ n * Real.exp (-(t : ℝ) * (n : ℝ)) := by
      dsimp only [z]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hzpow]
    ring
  simp only [smul_eq_mul]
  simp_rw [hterm]
  rw [hsum.tsum_eq, ← Real.exp_add]
  congr 1
  dsimp only [z]
  ring

/-- Uniqueness for Laplace transforms when `P` is a finite measure: the image of `P` under `X` is
`P univ` times the law of `Y`. -/
lemma map_eq_smul_of_integral_expNeg_mul_eq {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : Ω → ℝ≥0∞} {Y : Ω' → ℝ≥0∞} (hX : Measurable X) (hY : Measurable Y)
    (hXfin : ∀ᵐ ω ∂P, X ω ≠ ∞) (hYfin : ∀ᵐ ω ∂P', Y ω ≠ ∞)
    (h : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * X ω) ∂P =
      P.real Set.univ * ∫ ω', ENNReal.expNeg ((t : ℝ≥0∞) * Y ω') ∂P') :
    P.map X = P Set.univ • P'.map Y := by
  by_cases hM0 : P Set.univ = 0
  · have hPzero : P = 0 := Measure.measure_univ_eq_zero.mp hM0
    rw [hPzero]
    simp
  · have hMtop : P Set.univ ≠ ⊤ := measure_ne_top P Set.univ
    let Q : Measure Ω := (P Set.univ)⁻¹ • P
    have : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      change ((P Set.univ)⁻¹ • P) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hM0 hMtop
    have hXfinQ : ∀ᵐ ω ∂Q, X ω ≠ ∞ := by
      rw [ae_iff]
      change ((P Set.univ)⁻¹ • P) {ω | ¬ X ω ≠ ∞} = 0
      rw [Measure.smul_apply, smul_eq_mul]
      have hzero : P {ω | ¬ X ω ≠ ∞} = 0 := ae_iff.1 hXfin
      rw [hzero, mul_zero]
    have hQint : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * X ω) ∂Q =
        ∫ ω', ENNReal.expNeg ((t : ℝ≥0∞) * Y ω') ∂P' := by
      intro t
      rw [integral_smul_measure]
      have hrealR : P.real Set.univ ≠ 0 := by
        rw [measureReal_def]
        exact ENNReal.toReal_ne_zero.mpr ⟨hM0, hMtop⟩
      have htoreal : ((P Set.univ)⁻¹ : ℝ≥0∞).toReal = (P.real Set.univ)⁻¹ := by
        rw [ENNReal.toReal_inv, measureReal_def]
      rw [htoreal, h t, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hrealR, one_mul]
    have hId := identDistrib_of_integral_expNeg_mul_eq (P := Q) (P' := P')
      hX hY hXfinQ hYfin hQint
    have hP_eq : P = P Set.univ • Q := by
      dsimp only [Q]
      rw [smul_smul, ENNReal.mul_inv_cancel hM0 hMtop, one_smul]
    conv_lhs => rw [hP_eq]
    rw [Measure.map_smul (P Set.univ) hX.aemeasurable, hId.map_eq]

end Kallenberg.Internal.PointProcesses
