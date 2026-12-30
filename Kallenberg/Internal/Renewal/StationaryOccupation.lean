/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.LadderWalk
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.Internal.Renewal.Shift
public import Kallenberg.Internal.Renewal.StationaryDelay
public import Kallenberg.Internal.Renewal.LadderHeights
public import Kallenberg.RandomWalk.LadderTimes
public import Kallenberg.RandomWalk.Fluctuations

/-! # Auxiliary results ([kallenberg2021], 12.20)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.StationaryRenewal`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Function ENNReal NNReal Topology

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.dupNamespace false
set_option linter.style.longFile 0

namespace Kallenberg.Internal.Renewal

/-! ### Ladder height process of a measurable walk -/

/-- An almost sure equality of the measures seen from two times transfers to their intensities. -/
private lemma node_intensity_futureFrom_eq_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A B : ℕ → Ω → ℝ}
    (hA : ∀ n, AEMeasurable (A n) P) (hB : ∀ n, AEMeasurable (B n) P)
    {s t : ℝ} (h : ∀ᵐ ω ∂P, (occupationMeasure A ω).futureFrom s =
      (occupationMeasure B ω).futureFrom t) :
    (occupationIntensity A P).futureFrom s = (occupationIntensity B P).futureFrom t := by
  ext C hC
  rw [futureFrom_occupationIntensity_eq_lintegral hA s hC,
    futureFrom_occupationIntensity_eq_lintegral hB t hC]
  exact lintegral_congr_ae (h.mono fun ω hω =>
    congrArg (fun ρ : Measure ℝ≥0 => ρ C) hω)

/-- The overshoot of a stationary walk with nonnegative steps at any `t ≥ 0` has the stationary
delay law. -/
lemma map_overshoot_eq_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {lam ν : Measure ℝ}
    (hY : IsRandomWalkFrom Y lam ν P) (hlam0 : lam (Set.Iio 0) = 0)
    (hν0 : ν (Set.Iio 0) = 0) (hlampos : 0 < ∫⁻ x, ENNReal.ofReal x ∂lam)
    (hYst : IsStationaryOnHalfLine (occupationMeasure Y) P) (t : ℝ≥0) :
    P.map (fun ω => overshoot (fun n ↦ Y n ω) (t : ℝ)) = ν := by
  have : IsProbabilityMeasure lam := hY.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have : IsProbabilityMeasure ν := hY.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  let κ : Ω → ℕ := fun ω => sInf {k | (t : ℝ) ≤ Y k ω}
  let Z : ℕ → Ω → ℝ := fun n ω => Y (κ ω + n) ω - (t : ℝ)
  let νt : Measure ℝ := P.map fun ω => overshoot (fun n => Y n ω) (t : ℝ)
  have hhit : ∀ᵐ ω ∂P, ∃ n, (t : ℝ) ≤ Y n ω :=
    ae_exists_le_of_nonneg_step hY hlam0 hlampos (t : ℝ)
  have hZ : IsRandomWalkFrom Z lam νt P := by
    dsimp only [Z, νt, κ]
    exact isRandomWalkFrom_overshoot hY (t := (t : ℝ)) hhit
  have hYm : ∀ n, AEMeasurable (Y n) P := aemeasurable_of_isRandomWalkFrom hY
  have hZm : ∀ n, AEMeasurable (Z n) P := aemeasurable_of_isRandomWalkFrom hZ
  have hZ0_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z 0 ω := by
    filter_upwards [hhit] with ω hω
    have hmem : (t : ℝ) ≤ Y (sInf {k | (t : ℝ) ≤ Y k ω}) ω := Nat.sInf_mem hω
    simp only [Z, κ, Nat.add_zero]
    linarith
  haveI nodeIsProbabilityMeasureνt : IsProbabilityMeasure νt := by
    dsimp [νt]
    infer_instance
  have hνt_Iio : νt (Set.Iio 0) = 0 := by
    have h1 : νt (Set.Iio (0 : ℝ)) = P (Z 0 ⁻¹' Set.Iio (0 : ℝ)) := by
      rw [← hZ.hasLaw_zero.map_eq]
      exact Measure.map_apply_of_aemeasurable hZ.hasLaw_zero.aemeasurable measurableSet_Iio
    rw [h1]
    have h2 := (MeasureTheory.ae_iff).mp hZ0_nonneg
    convert h2 using 2
    ext ω
    simp
  have hYtr : IsTransientWalk Y P := isTransientWalk_of_isRandomWalkFrom_of_lintegral_pos hY hlam0 hlampos
  have hZtr : IsTransientWalk Z P := isTransientWalk_of_isRandomWalkFrom_of_lintegral_pos hZ hlam0 hlampos
  have hY_fin : (occupationIntensity Y P).IsBoundedlyFinite :=
    (isTransientWalk_iff_sub_and_isBoundedlyFinite hY).2 hYtr
  have hZ_fin : (occupationIntensity Z P).IsBoundedlyFinite :=
    (isTransientWalk_iff_sub_and_isBoundedlyFinite hZ).2 hZtr
  have hZ_ae : ∀ᵐ ω ∂P, (occupationMeasure Y ω).futureFrom (t : ℝ) =
      (occupationMeasure Z ω).futureFrom 0 := by
    filter_upwards [hhit] with ω hω
    simpa only [Z, κ] using futureFrom_occupationMeasure_eq (X := Y) (ω := ω) (t := (t : ℝ)) hω
  have hZt : (occupationIntensity Z P).futureFrom 0 =
      (occupationIntensity Y P).futureFrom (t : ℝ) :=
    node_intensity_futureFrom_eq_of_ae_eq hZm hYm (hZ_ae.mono fun ω h => h.symm)
  have hYt : (occupationIntensity Y P).futureFrom (t : ℝ) =
      (occupationIntensity Y P).futureFrom 0 := by
    ext C hC
    rw [futureFrom_occupationIntensity_eq_lintegral hYm (t : ℝ) hC,
      futureFrom_occupationIntensity_eq_lintegral hYm 0 hC]
    have hmeasC : Measurable (fun ρ : Measure ℝ≥0 => ρ C) := Measure.measurable_coe hC
    have hdist := hYst t
    calc
      ∫⁻ ω, (occupationMeasure Y ω).futureFrom (t : ℝ) C ∂P
          = ∫⁻ ρ, ρ C ∂(P.map (fun ω => (occupationMeasure Y ω).futureFrom (t : ℝ))) :=
            (lintegral_map' hmeasC.aemeasurable hdist.aemeasurable_fst).symm
      _ = ∫⁻ ρ, ρ C ∂(P.map (fun ω => (occupationMeasure Y ω).futureFrom 0)) := by
            rw [hdist.map_eq]
      _ = ∫⁻ ω, (occupationMeasure Y ω).futureFrom 0 C ∂P :=
            lintegral_map' hmeasC.aemeasurable hdist.aemeasurable_snd
  have hIeq : (occupationIntensity Y P).futureFrom 0 =
      (occupationIntensity Z P).futureFrom 0 :=
    (hZt.trans hYt).symm
  have hdelay : ν = νt :=
    delay_eq_of_intensity_futureFrom_eq hY hlam0 hν0 inferInstance hY_fin
      hZ hνt_Iio nodeIsProbabilityMeasureνt hZ_fin hIeq
  exact hdelay.symm

/-- The stationary occupation measure for the walk of 12.20, on a measurable model space. -/
private theorem node_stationary_of_ladderDelay {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {μ : Measure ℝ} (hZm : ∀ n, Measurable (Z n))
    (hZ : IsRandomWalkFrom Z μ μ.ladderHeightLaw.equilibriumDelay P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure Z) P := by
  classical
  letI nodeIsProbabilityMeasureμ : IsProbabilityMeasure μ :=
    hZ.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  let lam : Measure ℝ := μ.ladderHeightLaw
  let ν : Measure ℝ := lam.equilibriumDelay
  obtain ⟨hlamprob, hlamIic, hlampos, hlamfin, hνprob, hνIio⟩ :=
    ladderHeightLaw_spec hint hpos
  letI nodeIsProbabilityMeasureLam : IsProbabilityMeasure lam := hlamprob
  letI nodeIsProbabilityMeasureNu : IsProbabilityMeasure ν := hνprob
  have hlamIio : lam (Set.Iio 0) = 0 :=
    measure_mono_null (fun x hx ↦ le_of_lt hx) hlamIic
  let S : ℕ → Ω → ℝ := fun n ω ↦ Z n ω - Z 0 ω
  have hSm : ∀ n, Measurable (S n) := fun n ↦ (hZm n).sub (hZm 0)
  have hS0 : ∀ ω, S 0 ω = 0 := by intro ω; simp [S]
  let H : ℕ → Ω → ℝ := strictAscHeight S
  let Y : ℕ → Ω → ℝ := fun n ω ↦ Z 0 ω + H n ω
  have hY : IsRandomWalkFrom Y lam ν P :=
    isRandomWalkFrom_add_strictAscHeight hZm hZ
  have hYst : IsStationaryOnHalfLine (occupationMeasure Y) P :=
    (isStationaryOnHalfLine_iff_eq_equilibriumDelay hY hlamIio hνIio hlampos).2
      ⟨hlamfin, rfl⟩
  -- the step process `S` of law `μ` has positive drift
  have hSrw : IsRandomWalk S P := hZ.isRandomWalk_sub
  have hSstep : HasLaw (S 1) μ P := by
    refine hZ.hasLaw_step.congr ?_
    filter_upwards with ω
    simp [S]
  have hSfrom : IsRandomWalkFrom S μ (Measure.dirac 0) P := by
    have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := S) (P := P)).1 hSrw
    simpa [hSstep.map_eq] using h
  have hintS : Integrable (S 1) P := hSstep.integrable hint
  have hposS : 0 < ∫ ω, S 1 ω ∂P := by
    rw [hSstep.integral_eq]
    exact hpos
  have hlt : ∫⁻ ω, ENNReal.ofReal (-S 1 ω) ∂P <
      ∫⁻ ω, ENNReal.ofReal (S 1 ω) ∂P :=
    (Kallenberg.Internal.RandomWalk.lintegral_neg_lt_lintegral_pos_iff (hSstep.aemeasurable)).2
      (Or.inl ⟨hintS, hposS⟩)
  have hStend : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop atTop :=
    (Kallenberg.ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hSrw hlt).1
  have hovershootZ : ∀ t : ℝ≥0, P.map (fun ω => overshoot (fun n => Z n ω) (t : ℝ)) = ν := by
    intro t
    have hYlaw := map_overshoot_eq_of_isStationaryOnHalfLine hY hlamIio hνIio hlampos hYst t
    have heq : (fun ω => overshoot (fun n => Z n ω) (t : ℝ)) =ᵐ[P]
        (fun ω => overshoot (fun n => Y n ω) (t : ℝ)) := by
      filter_upwards [ae_overshoot_add_eq_overshoot_add_strictAscHeight hSm hS0 hSfrom hStend
        (fun ω => Z 0 ω) t] with ω hω
      simpa [Y, S, H] using hω
    rw [Measure.map_congr heq, hYlaw]
  intro t
  let κ : Ω → ℕ := fun ω => sInf {k | (t : ℝ) ≤ Z k ω}
  let W : ℕ → Ω → ℝ := fun n ω => Z (κ ω + n) ω - (t : ℝ)
  have hhitZ : ∀ᵐ ω ∂P, ∃ n, (t : ℝ) ≤ Z n ω := by
    filter_upwards [hStend] with ω hStω
    obtain ⟨n, hn⟩ := (hStω.eventually_ge_atTop ((t : ℝ) - Z 0 ω)).exists
    refine ⟨n, ?_⟩
    have hZn : Z n ω = Z 0 ω + S n ω := by simp [S]
    linarith
  have hW0 : IsRandomWalkFrom W μ
      (P.map fun ω => overshoot (fun n => Z n ω) (t : ℝ)) P := by
    dsimp only [W, κ]
    exact isRandomWalkFrom_overshoot hZ (t := (t : ℝ)) hhitZ
  have hW : IsRandomWalkFrom W μ ν P := by
    rw [hovershootZ t] at hW0
    exact hW0
  have hpath : IdentDistrib (fun ω n => Z n ω) (fun ω n => W n ω) P P :=
    identDistrib_path_of_isRandomWalkFrom hZ hW
  have hocc : IdentDistrib (occupationMeasure Z) (occupationMeasure W) P P :=
    identDistrib_occupationMeasure_of_identDistrib_path hpath
  have hocc_t : IdentDistrib (fun ω => (occupationMeasure Z ω).futureFrom (t : ℝ))
      (fun ω => (occupationMeasure W ω).futureFrom (t : ℝ)) P P :=
    hocc.comp (measurable_futureFrom (t : ℝ))
  have hocc_0 : IdentDistrib (fun ω => (occupationMeasure Z ω).futureFrom 0)
      (fun ω => (occupationMeasure W ω).futureFrom 0) P P :=
    hocc.comp (measurable_futureFrom 0)
  have hZ_ae : ∀ᵐ ω ∂P, (occupationMeasure Z ω).futureFrom (t : ℝ) =
      (occupationMeasure W ω).futureFrom 0 := by
    filter_upwards [hhitZ] with ω hω
    simpa only [W, κ] using futureFrom_occupationMeasure_eq (X := Z) (ω := ω) (t := (t : ℝ)) hω
  have hcongr : IdentDistrib (fun ω => (occupationMeasure Z ω).futureFrom (t : ℝ))
      (fun ω => (occupationMeasure W ω).futureFrom 0) P P :=
    { aemeasurable_fst := hocc_t.aemeasurable_fst
      aemeasurable_snd := hocc_0.aemeasurable_snd
      map_eq := Measure.map_congr hZ_ae }
  exact hcongr.trans hocc_0.symm

/-- [kallenberg2021], Corollary 12.20: the occupation measure of the walk with the stationary ladder
delay is stationary on `[0, ∞)`. -/
theorem isStationaryOnHalfLine_occupationMeasure_of_ladderDelay {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsRandomWalkFrom X μ μ.ladderHeightLaw.equilibriumDelay P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure X) P := by
  letI nodeIsProbabilityMeasureμ : IsProbabilityMeasure μ :=
    hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨-, -, -, -, hνprob, -⟩ := ladderHeightLaw_spec hint hpos
  letI nodeIsProbabilityMeasureν : IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay := hνprob
  obtain ⟨Ω₀, m₀, P₀, Z, hP₀, hZm, hZ⟩ :=
    exists_isRandomWalkFrom μ μ.ladderHeightLaw.equilibriumDelay
  letI nodeIsProbabilityMeasureP₀ : IsProbabilityMeasure P₀ := hP₀
  have hpath : IdentDistrib (fun ω n => X n ω) (fun ω' n => Z n ω') P P₀ :=
    identDistrib_path_of_isRandomWalkFrom hX hZ
  have hstZ : IsStationaryOnHalfLine (occupationMeasure Z) P₀ :=
    node_stationary_of_ladderDelay hZm hZ hint hpos
  have hocc : IdentDistrib (occupationMeasure X) (occupationMeasure Z) P P₀ :=
    identDistrib_occupationMeasure_of_identDistrib_path hpath
  intro t
  have hocc_t : IdentDistrib (fun ω => (occupationMeasure X ω).futureFrom (t : ℝ))
      (fun ω' => (occupationMeasure Z ω').futureFrom (t : ℝ)) P P₀ :=
    hocc.comp (measurable_futureFrom (t : ℝ))
  have hocc_0 : IdentDistrib (fun ω => (occupationMeasure X ω).futureFrom 0)
      (fun ω' => (occupationMeasure Z ω').futureFrom 0) P P₀ :=
    hocc.comp (measurable_futureFrom 0)
  exact hocc_t.trans ((hstZ t).trans hocc_0.symm)

/-- A measurable `ℕ∞`-valued variable has integral equal to the sum of the probabilities of the
events `{k < τ}`. -/
private lemma node_lintegral_enat_eq_tsum_lt {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℕ∞} (hτ : Measurable τ) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂P = ∑' k : ℕ, P {ω | (k : ℕ∞) < τ ω} := by
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | (k : ℕ∞) < τ ω} :=
    fun k => hτ (by trivial : MeasurableSet {x : ℕ∞ | (k : ℕ∞) < x})
  have hpt : ∀ ω, (τ ω : ℝ≥0∞) =
      ∑' k : ℕ, ({ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω) := by
    intro ω
    by_cases htop : τ ω = ⊤
    · have h1 : ∀ k : ℕ, ({ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω) = 1 := by
        intro k
        rw [Set.indicator_of_mem (show ω ∈ {ω | (k : ℕ∞) < τ ω} from by simp [htop])]
        rfl
      rw [htop, ENat.toENNReal_top]
      simp only [h1]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero).symm
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hn, ENat.toENNReal_coe]
      rw [tsum_eq_sum (s := Finset.range n)]
      · have h1 : ∀ k ∈ Finset.range n,
            ({ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω) = 1 := by
          intro k hk
          have hlt : (k : ℕ∞) < τ ω := by
            rw [← hn, ENat.natCast_lt_natCast]
            exact Finset.mem_range.1 hk
          rw [Set.indicator_of_mem (show ω ∈ {ω | (k : ℕ∞) < τ ω} from hlt)]
          rfl
        rw [Finset.sum_congr rfl h1]
        simp
      · intro k hk
        have hkn : n ≤ k := Nat.not_lt.1 (by simpa using hk)
        have hnot : ¬ ((k : ℕ∞) < τ ω) := by
          rw [← hn, ENat.natCast_lt_natCast]
          omega
        rw [Set.indicator_of_notMem (show ω ∉ {ω | (k : ℕ∞) < τ ω} from hnot)]
  have hf : ∀ k : ℕ, AEMeasurable (fun ω : Ω =>
      ({ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞) ω)) P :=
    fun k => (measurable_const.indicator (hmeas k)).aemeasurable
  rw [lintegral_congr hpt]
  rw [lintegral_tsum (f := fun k : ℕ => ({ω | (k : ℕ∞) < τ ω}.indicator (1 : Ω → ℝ≥0∞))) hf]
  refine tsum_congr fun k => ?_
  rw [lintegral_indicator_one (hmeas k)]

/-- The strict ascending ladder times of a measurable walk are measurable. -/
private lemma node_measurable_strictAscTime {Ω : Type*} {m : MeasurableSpace Ω}
    {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n)) (k : ℕ) :
    Measurable (strictAscTime S k) := by
  let 𝓕 : Filtration ℕ m := Filtration.const ℕ m le_rfl
  have hτ : IsStoppingTime 𝓕 (strictAscTime S k) :=
    Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := S)
      (show Adapted 𝓕 S from hSm) measurableSet_lt' k
  have hle : ∀ n : ℕ, MeasurableSet {ω | strictAscTime S k ω ≤ (n : ℕ∞)} := fun n ↦
    𝓕.le n _ (hτ n)
  refine measurable_to_countable' fun x => ?_
  induction x using ENat.recTopCoe with
  | top =>
    have hset : strictAscTime S k ⁻¹' {⊤} =
        (⋃ n : ℕ, {ω | strictAscTime S k ω ≤ (n : ℕ∞)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      constructor
      · rintro h ⟨n, hn⟩
        simp [h] at hn
      · intro h
        by_contra hne
        obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne
        exact h ⟨n, hn.ge⟩
    rw [hset]
    exact (MeasurableSet.iUnion hle).compl
  | coe n => exact 𝓕.le n _ (hτ.measurableSet_eq n)

/-- A walk with an initial law has a measurable version, together with a measurable version of the
walk started at `0` with the same steps. -/
private lemma node_exists_measurable_walk_version {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) :
    ∃ (Xm Sm : ℕ → Ω → ℝ) (X0m : Ω → ℝ),
      (∀ n, Measurable (Xm n)) ∧ (∀ n, Measurable (Sm n)) ∧ Measurable X0m ∧
      IsRandomWalkFrom Xm μ ν P ∧ IsRandomWalkFrom Sm μ (Measure.dirac 0) P ∧
      (∀ ω, Sm 0 ω = 0) ∧ (∀ n ω, Xm n ω = X0m ω + Sm n ω) ∧
      (∀ᵐ ω ∂P, ∀ n, Xm n ω = X n ω) ∧
      IndepFun X0m (fun ω n => Sm n ω) P := by
  obtain ⟨hX0law, ξ, hξi, hξlaw, hX0ind, hsum⟩ :=
    (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum (X := X) (P := P)
      (μ := μ) (ν := ν)).1 hX
  let X0m : Ω → ℝ := (hX0law.aemeasurable).mk (X 0)
  let ξm : ℕ → Ω → ℝ := fun n => (hξlaw n).aemeasurable.mk (ξ n)
  have hX0m_eq : X 0 =ᵐ[P] X0m := hX0law.aemeasurable.ae_eq_mk
  have hξm_eq : ∀ n, ξ n =ᵐ[P] ξm n := fun n => (hξlaw n).aemeasurable.ae_eq_mk
  have hξm_eq_all : ∀ᵐ ω ∂P, ∀ n, ξ n ω = ξm n ω := ae_all_iff.2 hξm_eq
  have hmX0 : Measurable X0m := hX0law.aemeasurable.measurable_mk
  have hmξ : ∀ n, Measurable (ξm n) := fun n => (hξlaw n).aemeasurable.measurable_mk
  have h0m : HasLaw X0m ν P := hX0law.congr hX0m_eq.symm
  have hξmlaw : ∀ n, HasLaw (ξm n) μ P := fun n => (hξlaw n).congr (hξm_eq n).symm
  have hξmi : iIndepFun ξm P :=
    (iIndepFun_congr (f := fun n ω => ξ n ω) (g := fun n ω => ξm n ω) hξm_eq).1 hξi
  have hindm : IndepFun X0m (fun ω n => ξm n ω) P := by
    refine hX0ind.congr hX0m_eq ?_
    filter_upwards [hξm_eq_all] with ω hω
    funext n
    exact hω n
  let Sm : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range n, ξm k ω
  let Xm : ℕ → Ω → ℝ := fun n ω => X0m ω + Sm n ω
  have hmSm : ∀ n, Measurable (Sm n) := fun n =>
    Finset.measurable_fun_sum _ fun k _ => hmξ k
  have hmXm : ∀ n, Measurable (Xm n) := fun n => hmX0.add (hmSm n)
  have hSm0 : ∀ ω, Sm 0 ω = 0 := fun ω => by simp [Sm]
  have hXm0 : ∀ ω, Xm 0 ω = X0m ω := fun ω => by simp [Xm, hSm0 ω]
  have hXm_from : IsRandomWalkFrom Xm μ ν P := by
    refine (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum (X := Xm) (P := P)
      (μ := μ) (ν := ν)).2 ⟨?_, ξm, hξmi, hξmlaw, ?_, ?_⟩
    · exact h0m.congr (Eventually.of_forall fun ω => hXm0 ω)
    · exact hindm.congr (Eventually.of_forall fun ω => (hXm0 ω).symm) (EventuallyEq.refl _ _)
    · filter_upwards with ω n
      simp [Xm, Sm]
  have hSm_from : IsRandomWalkFrom Sm μ (Measure.dirac 0) P := by
    refine (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum (X := Sm) (P := P)
      (μ := μ) (ν := Measure.dirac 0)).2 ⟨?_, ξm, hξmi, hξmlaw, ?_, ?_⟩
    · exact hasLaw_dirac_of_ae_eq (Eventually.of_forall hSm0)
    · refine (indepFun_const_left (μ := P) (β' := ℕ → ℝ) (0 : ℝ)
        (fun ω n => ξm n ω)).congr ?_ (EventuallyEq.refl _ _)
      filter_upwards with ω
      simp [hSm0 ω]
    · filter_upwards with ω n
      simp [Sm, hSm0 ω]
  have hXm_eq : ∀ᵐ ω ∂P, ∀ n, Xm n ω = X n ω := by
    filter_upwards [hX0m_eq, hξm_eq_all, hsum] with ω h0ω hξω hsumω n
    rw [hsumω n]
    simp only [Xm, Sm, h0ω]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (hξω k).symm
  have hindSm : IndepFun X0m (fun ω n => Sm n ω) P := by
    refine hXm_from.indepFun.congr ?_ ?_
    · filter_upwards with ω
      exact hXm0 ω
    · filter_upwards with ω
      funext n
      simp [Xm, hXm0 ω]
  exact ⟨Xm, Sm, X0m, hmXm, hmSm, hmX0, hXm_from, hSm_from, hSm0,
    fun n ω => rfl, hXm_eq, hindSm⟩

/-- The law of the `j`-th term of a walk started at `0`, restricted to the paths that stayed
nonpositive up to time `j`. -/
private noncomputable def nodeKappaJ {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (j : ℕ) : Measure ℝ :=
  (P.restrict {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0}).map (fun ω => S j ω)

/-- The measure `κ` of the pathwise decomposition: the sum over `j` of `nodeKappaJ`. -/
private noncomputable def nodeKappa {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (S : ℕ → Ω → ℝ) : Measure ℝ :=
  Measure.sum fun j => nodeKappaJ P S j

/-- The restriction of the occupation intensity of the ladder walk to `[0, ∞)`; defined in terms of
translated sets to avoid a separate measure on `[0, ∞)`. -/
private noncomputable def nodeSub (B : Set ℝ) (t : ℝ) : Set ℝ :=
  (fun x : ℝ => x + t) ⁻¹' B

/-- The measure of a translated set is unchanged by translation. -/
private lemma node_volume_nodeSub (B : Set ℝ) (t : ℝ) : volume (nodeSub B t) = volume B := by
  rw [nodeSub, measure_preimage_add_right]

/-- The support and total mass of `κ`: it is carried by `(-∞, 0]` and its mass is the mean of the
first strict ascending ladder time. -/
private lemma nodeKappa_spec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hSm : ∀ n, Measurable (S n))
    (hS0 : ∀ ω, S 0 ω = 0) :
    nodeKappa P S (Set.Ioi 0) = 0 ∧
      nodeKappa P S Set.univ = ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := by
  have hτ1 : Measurable (strictAscTime S 1) := node_measurable_strictAscTime hSm 1
  have hmeasC : ∀ j : ℕ, MeasurableSet {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} := by
    intro j
    have : {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} =
        ⋂ i ∈ Finset.Icc 1 j, (S i) ⁻¹' Set.Iic 0 := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
      (hSm i) measurableSet_Iic
  have hsumIoi : nodeKappa P S (Set.Ioi 0) = 0 := by
    rw [nodeKappa, Measure.sum_apply _ measurableSet_Ioi]
    refine (ENNReal.tsum_eq_zero).2 fun j => ?_
    rw [nodeKappaJ, Measure.map_apply (hSm j) measurableSet_Ioi,
      Measure.restrict_apply (hSm j measurableSet_Ioi)]
    have hdisj : (S j) ⁻¹' Set.Ioi 0 ∩ {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false,
        not_and, Set.mem_ofPred_eq]
      intro hSpos hSle
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [hS0 ω] at hSpos
        exact lt_irrefl (0 : ℝ) hSpos
      · have hjmem : j ∈ Finset.Icc 1 j := by
          rw [Finset.mem_Icc]
          exact ⟨hj, le_rfl⟩
        have hle : S j ω ≤ 0 := hSle j hjmem
        linarith
    rw [hdisj, measure_empty]
  refine ⟨hsumIoi, ?_⟩
  rw [nodeKappa, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ j : ℕ, nodeKappaJ P S j Set.univ =
      P {ω | (j : ℕ∞) < strictAscTime S 1 ω} := by
    intro j
    rw [nodeKappaJ, Measure.map_apply (hSm j) MeasurableSet.univ]
    simp only [Set.preimage_univ]
    rw [Measure.restrict_apply MeasurableSet.univ]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    have hτeq : strictAscTime S 1 ω = ladderTime (· < ·) (fun k => S k ω) 1 := rfl
    rw [hτeq, Kallenberg.Internal.RandomWalk.lt_ladderTime_one_iff (· < ·) (fun k => S k ω) j]
    simp only [Finset.mem_Icc]
    constructor
    · intro h k hk1 hkj
      have hle := h k ⟨by omega, hkj⟩
      rw [hS0 ω]
      linarith
    · intro h k hk
      have hle := h k (by omega) hk.2
      rw [hS0 ω] at hle
      linarith
  simp_rw [hterm]
  exact (node_lintegral_enat_eq_tsum_lt hτ1).symm

/-- Wald's identity for the first strict ascending ladder time: its mean is positive and finite, and
the mean of the ladder height law equals the step mean times this mean. -/
private lemma node_lintegral_ladderHeightLaw_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hSm : ∀ n, Measurable (S n)) (hS0 : ∀ ω, S 0 ω = 0)
    (hS : IsRandomWalkFrom S μ (Measure.dirac 0) P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    0 < ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P ∧
      ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P < ∞ ∧
      ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
        ENNReal.ofReal (∫ x, x ∂μ) * ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := by
  letI nodeIsProbabilityMeasureμ : IsProbabilityMeasure μ :=
    hS.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hspec := ladderHeightLaw_spec (μ := μ) hint hpos
  letI nodeIsProbabilityMeasureLam : IsProbabilityMeasure μ.ladderHeightLaw := hspec.1
  have hLaw1 : HasLaw (S 1) μ P :=
    hS.hasLaw_step.congr (Eventually.of_forall fun ω => by simp [hS0 ω])
  have hS' : IsRandomWalkFrom S (P.map (S 1)) (Measure.dirac 0) P := by
    simpa [hLaw1.map_eq] using hS
  have hSrw : IsRandomWalk S P :=
    (Kallenberg.Internal.Renewal.isRandomWalk_iff_isRandomWalkFrom_dirac (X := S) (P := P)).2 hS'
  have hintS : Integrable (S 1) P := hLaw1.integrable hint
  have hposS : 0 < ∫ ω, S 1 ω ∂P := by
    rw [hLaw1.integral_eq]
    exact hpos
  have hneg_fin : ∫⁻ ω, ENNReal.ofReal (-S 1 ω) ∂P < ∞ :=
    hintS.neg.lintegral_lt_top
  have hlt : ∫⁻ ω, ENNReal.ofReal (-S 1 ω) ∂P <
      ∫⁻ ω, ENNReal.ofReal (S 1 ω) ∂P :=
    (Kallenberg.Internal.RandomWalk.lintegral_neg_lt_lintegral_pos_iff (hLaw1.aemeasurable)).2
      (Or.inl ⟨hintS, hposS⟩)
  obtain ⟨_htop, hτfin, hH_eq⟩ :=
    Kallenberg.ae_tendsto_atTop_and_lintegral_ladderHeight hSrw hneg_fin hlt
  have hge1 : ∀ ω, (1 : ℝ≥0∞) ≤ (strictAscTime S 1 ω : ℝ≥0∞) := by
    intro ω
    by_cases htop : strictAscTime S 1 ω = ⊤
    · rw [htop, ENat.toENNReal_top]
      exact le_top
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
      rw [← hn, ENat.toENNReal_coe]
      have hnpos : 0 < n :=
        ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => S k ω) n).1
          hn.symm).1
      exact_mod_cast hnpos
  have hτpos : 0 < ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := by
    have hge : (1 : ℝ≥0∞) ≤ ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := lintegral_mono hge1
    exact lt_of_lt_of_le zero_lt_one hge
  obtain ⟨hlamMap, hprobA⟩ := ladderHeightLaw_eq_map_strictAscHeight hSm hS0 hS
  have hA_ae : ∀ᵐ ω ∂P, strictAscTime S 1 ω < ⊤ := by
    have hcompl : P {ω | strictAscTime S 1 ω = ⊤} = 0 := by
      have hmeas : MeasurableSet {ω | strictAscTime S 1 ω < ⊤} :=
        measurableSet_strictAscTime_lt_top hSm 1
      have hset : {ω | strictAscTime S 1 ω = ⊤} = {ω | strictAscTime S 1 ω < ⊤}ᶜ := by
        ext ω; simp
      rw [hset, measure_compl hmeas (measure_ne_top P _), hprobA, measure_univ, tsub_self]
    rw [ae_iff]
    simpa using hcompl
  have hnode_meas : Measurable (strictAscHeight S 1) := measurable_strictAscHeight hSm 1
  have hH1 : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
      ∫⁻ ω, ENNReal.ofReal (strictAscHeight S 1 ω) ∂P := by
    rw [hlamMap, lintegral_map' ENNReal.measurable_ofReal.aemeasurable hnode_meas.aemeasurable]
  have hH2 : ∫⁻ ω, ENNReal.ofReal (strictAscHeight S 1 ω) ∂P =
      ∫⁻ ω, ENNReal.ofReal (stoppedValue S (strictAscTime S 1) ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hA_ae] with ω hω
    rw [stoppedValue_strictAscTime_eq_strictAscHeight hω]
  have hAeq : ∫⁻ ω, ENNReal.ofReal (S 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal x ∂μ :=
    hLaw1.lintegral_comp ENNReal.measurable_ofReal.aemeasurable
  have hBeq : ∫⁻ ω, ENNReal.ofReal (-S 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal (-x) ∂μ :=
    hLaw1.lintegral_comp (ENNReal.measurable_ofReal.comp measurable_neg).aemeasurable
  let Aμ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  let Bμ : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-x) ∂μ
  have hAfin : Aμ ≠ ⊤ := (Integrable.lintegral_lt_top (μ := μ) (f := fun x : ℝ ↦ x) hint).ne
  have hBfin : Bμ ≠ ⊤ := (Integrable.lintegral_lt_top (μ := μ) (f := fun x : ℝ ↦ -x) hint.neg).ne
  have hmdecomp : ∫ x, x ∂μ = Aμ.toReal - Bμ.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
  have hAof : Aμ = ENNReal.ofReal Aμ.toReal := (ENNReal.ofReal_toReal hAfin).symm
  have hBof : Bμ = ENNReal.ofReal Bμ.toReal := (ENNReal.ofReal_toReal hBfin).symm
  have hmean_eq : Aμ - Bμ = ENNReal.ofReal (∫ x, x ∂μ) := by
    rw [hAof, hBof, ← ENNReal.ofReal_sub Aμ.toReal (q := Bμ.toReal) ENNReal.toReal_nonneg,
      ← hmdecomp]
  have hlaw_eq : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
      ENNReal.ofReal (∫ x, x ∂μ) * ∫⁻ ω, (strictAscTime S 1 ω : ℝ≥0∞) ∂P := by
    rw [hH1, hH2, hH_eq, hAeq, hBeq, show Aμ - Bμ = ENNReal.ofReal (∫ x, x ∂μ) from hmean_eq,
      mul_comm]
  exact ⟨hτpos, hτfin, hlaw_eq⟩

/-- For a stationary renewal process `Y` with nonnegative steps of law `lam`, the occupation
intensity of any translate `nodeSub B t` of a subset `B ⊆ [0, ∞)` by `t ≤ 0` is the intensity `c` of
the renewal process times the Lebesgue measure of `B`. -/
private lemma node_ladderIntensity_nodeSub_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {lam ν : Measure ℝ}
    (hY : IsRandomWalkFrom Y lam ν P)
    (hlamIio : lam (Set.Iio 0) = 0) (hνIio : ν (Set.Iio 0) = 0)
    (hlampos : 0 < ∫⁻ x, ENNReal.ofReal x ∂lam)
    (hYst : IsStationaryOnHalfLine (occupationMeasure Y) P)
    {B : Set ℝ} (hB : MeasurableSet B) (hBnn : B ⊆ Set.Ici 0) {t : ℝ} (ht : t ≤ 0) :
    (occupationIntensity Y P) (nodeSub B t) =
      (∫⁻ x, ENNReal.ofReal x ∂lam)⁻¹ * volume B := by
  have hI :=
    (occupationIntensity_and_delay_of_isStationaryOnHalfLine hY hlamIio hνIio hlampos hYst).1
  let E := occupationIntensity Y P
  let c : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal x ∂lam)⁻¹
  let C : Set ℝ := nodeSub B t
  have hCmeas : MeasurableSet C := hB.preimage (measurable_id.add measurable_const)
  have hCsub : C ⊆ Set.Ici 0 := by
    intro x hx
    have hxt : x + t ∈ B := hx
    have h0 : 0 ≤ x + t := hBnn hxt
    simp only [Set.mem_Ici]
    linarith
  let C' : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' C
  have hC'meas : MeasurableSet C' :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurable hCmeas
  have himg : (fun x : ℝ≥0 => (x : ℝ) + 0) '' C' = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change (x : ℝ) ∈ C at hx
      simpa using hx
    · intro hy
      have hy0 : 0 ≤ y := hCsub hy
      refine ⟨⟨y, hy0⟩, ?_, ?_⟩
      · change (y : ℝ) ∈ C
        exact hy
      · change (y : ℝ) + 0 = y
        ring
  have hE0 : E C = E.futureFrom 0 C' := by
    rw [(futureFrom_apply E 0 hC'meas).1, himg]
  have hlebesgue : lebesgueNNReal C' = volume B := by
    have hf : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Ici
    rw [lebesgueNNReal, hf.comap_apply]
    have himg2 : ((↑) : ℝ≥0 → ℝ) '' C' = C := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        have hy0 : 0 ≤ y := hCsub hy
        exact ⟨⟨y, hy0⟩, hy, rfl⟩
    rw [himg2, node_volume_nodeSub]
  calc
    E C = E.futureFrom 0 C' := hE0
    _ = (c • lebesgueNNReal) C' := by rw [hI]
    _ = c * lebesgueNNReal C' := by rw [Measure.smul_apply, smul_eq_mul]
    _ = c * volume B := by rw [hlebesgue]

/-- In the space of sequences, the event that a ladder time equals a given natural is measurable. -/
private lemma node_measurableSet_seq_ladderTime_eq (n k : ℕ) :
    MeasurableSet {x : ℕ → ℝ | ladderTime (· < ·) x n = (k : ℕ∞)} := by
  induction n generalizing k with
  | zero => exact MeasurableSet.const ((0 : ℕ∞) = k)
  | succ n ih =>
    have hrm (i j : ℕ) : MeasurableSet {x : ℕ → ℝ | x i < x j} :=
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    have e : {x : ℕ → ℝ | ladderTime (· < ·) x (n + 1) = (k : ℕ∞)} =
        ⋃ (j : ℕ) (_ : j < k), {x : ℕ → ℝ | ladderTime (· < ·) x n = (j : ℕ∞)} ∩
          ({x | x j < x k} ∩
            ⋂ (i : ℕ) (_ : j < i) (_ : i < k), {x : ℕ → ℝ | x j < x i}ᶜ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Kallenberg.Internal.RandomWalk.ladderTime_succ_eq_coe_iff,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, exists_prop]
      exact exists_congr fun j => by tauto
    rw [e]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_
    refine (ih j).inter ((hrm j k).inter ?_)
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun hi => (hrm j i).compl

/-- A finite prefix is extended by zeros to a sequence. -/
private noncomputable def node_prefixExtend (n : ℕ) (x : Fin (n + 1) → ℝ) : ℕ → ℝ :=
  fun i => if h : i ≤ n then x ⟨i, Nat.lt_succ_of_le h⟩ else 0

private lemma node_measurable_prefixExtend (n : ℕ) :
    Measurable (node_prefixExtend n) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i ≤ n
  · have hfun : (fun x : Fin (n + 1) → ℝ => node_prefixExtend n x i) =
        fun x : Fin (n + 1) → ℝ => x ⟨i, Nat.lt_succ_of_le h⟩ := by
      funext x
      simp [node_prefixExtend, h]
    rw [hfun]
    exact measurable_pi_apply (⟨i, Nat.lt_succ_of_le h⟩ : Fin (n + 1))
  · have hfun : (fun x : Fin (n + 1) → ℝ => node_prefixExtend n x i) = fun _ => (0 : ℝ) := by
      funext x
      simp [node_prefixExtend, h]
    rw [hfun]
    exact measurable_const

/-- The `k`-th strict ascending ladder time equals `n` iff `n` is a strict record and there are `k`
strict records before `n`. -/
private lemma node_ladderTime_eq_natCast_iff_records (x : ℕ → ℝ) (k n : ℕ) :
    ladderTime (· < ·) x k = (n : ℕ∞) ↔
      (∀ j < n, x j < x n) ∧
        ((Finset.range n).filter (fun m : ℕ => ∀ j < m, x j < x m)).card = k := by
  classical
  have hrec_of : ∀ l, ladderTime (· < ·) x l = (n : ℕ∞) → ∀ j < n, x j < x n := by
    intro l hl j hj
    exact (Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_iff x n).1.mp ⟨l, hl⟩ j hj
  have hcard_of : ∀ l, ladderTime (· < ·) x l = (n : ℕ∞) →
      ((Finset.range n).filter (fun m : ℕ => ∀ j < m, x j < x m)).card = l := by
    intro l hl
    have hbij : (Finset.range l).card =
        ((Finset.range n).filter (fun m : ℕ => ∀ j < m, x j < x m)).card := by
      refine Finset.card_bij (s := Finset.range l)
        (t := (Finset.range n).filter (fun m : ℕ => ∀ j < m, x j < x m))
        (fun a _ => (ladderTime (· < ·) x a).toNat) ?_ ?_ ?_
      · intro a ha
        have hal : a < l := Finset.mem_range.1 ha
        obtain ⟨j, hj, hjn⟩ :=
          Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) x hal hl
        have hto : (ladderTime (· < ·) x a).toNat = j := by simp [hj]
        rw [hto]
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hjn,
          (Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_iff x j).1.mp ⟨a, hj⟩⟩
      · intro a1 ha1 a2 ha2 heq
        obtain ⟨j1, hj1, _⟩ :=
          Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) x (Finset.mem_range.1 ha1) hl
        obtain ⟨j2, hj2, _⟩ :=
          Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) x (Finset.mem_range.1 ha2) hl
        have hf1 : ladderTime (· < ·) x a1 < ⊤ := by rw [hj1]; exact ENat.natCast_lt_top j1
        have hf2 : ladderTime (· < ·) x a2 < ⊤ := by rw [hj2]; exact ENat.natCast_lt_top j2
        have h1' : ladderTime (· < ·) x a1 = ((ladderTime (· < ·) x a1).toNat : ℕ∞) :=
          (ENat.natCast_toNat hf1.ne).symm
        have h2' : ladderTime (· < ·) x a2 = ((ladderTime (· < ·) x a1).toNat : ℕ∞) := by
          rw [heq]
          exact (ENat.natCast_toNat hf2.ne).symm
        exact Kallenberg.Internal.RandomWalk.eq_of_ladderTime_eq_coe (· < ·) x h1' h2'
      · intro m hm
        have hmn : m < n := Finset.mem_range.1 (Finset.mem_filter.1 hm).1
        have hmrec : ∀ j < m, x j < x m := (Finset.mem_filter.1 hm).2
        obtain ⟨a, ha⟩ := (Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_iff x m).1.mpr hmrec
        have hal : a < l := by
          by_contra hnot
          have hle : l ≤ a := le_of_not_gt hnot
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rw [hl] at ha
            have hnm : n = m := Nat.cast_injective ha
            omega
          · obtain ⟨j, hj, hjm⟩ :=
              Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) x hlt ha
            rw [hl] at hj
            have hnj : n = j := Nat.cast_injective hj
            omega
        exact ⟨a, Finset.mem_range.2 hal, by rw [ha]; simp⟩
    simpa using hbij.symm
  constructor
  · intro hτ
    exact ⟨hrec_of k hτ, hcard_of k hτ⟩
  · rintro ⟨hrec, hcard⟩
    obtain ⟨l, hl⟩ := (Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_iff x n).1.mpr hrec
    have hcl := hcard_of l hl
    have hlk : l = k := by omega
    rw [← hlk]
    exact hl

/-- The event that the `k`-th strict ascending ladder time of a sequence equals `n` depends only on
the first `n + 1` terms. -/
private lemma node_ladderTime_eq_natCast_iff_prefixExtend {Ω : Type*} (S : ℕ → Ω → ℝ) (k n : ℕ)
    (ω : Ω) :
    strictAscTime S k ω = (n : ℕ∞) ↔
      node_prefixExtend n (fun i : Fin (n + 1) => S i ω) ∈
        {y : ℕ → ℝ | ladderTime (· < ·) y k = (n : ℕ∞)} := by
  simp only [Set.mem_ofPred_eq]
  rw [node_ladderTime_eq_natCast_iff_records, node_ladderTime_eq_natCast_iff_records]
  have hce : ∀ i ≤ n, node_prefixExtend n (fun i : Fin (n + 1) => S i ω) i = S i ω := by
    intro i hi
    simp [node_prefixExtend, hi]
  have hleft : (∀ j < n, S j ω < S n ω) ↔
      (∀ j < n, node_prefixExtend n (fun i : Fin (n + 1) => S i ω) j <
        node_prefixExtend n (fun i : Fin (n + 1) => S i ω) n) := by
    constructor <;> intro h j hj
    · rw [hce j (le_of_lt hj), hce n le_rfl]
      exact h j hj
    · have := h j hj
      rwa [hce j (le_of_lt hj), hce n le_rfl] at this
  have hfilter : (Finset.range n).filter (fun m : ℕ => ∀ j < m, S j ω < S m ω) =
      (Finset.range n).filter (fun m : ℕ =>
        ∀ j < m, node_prefixExtend n (fun i : Fin (n + 1) => S i ω) j <
          node_prefixExtend n (fun i : Fin (n + 1) => S i ω) m) := by
    refine Finset.filter_congr fun m hm => ?_
    have hmn : m < n := Finset.mem_range.1 hm
    constructor
    · intro h j hj
      have := h j hj
      rwa [hce j (le_trans (le_of_lt hj) (le_of_lt hmn)), hce m (le_of_lt hmn)]
    · intro h j hj
      have := h j hj
      rwa [hce j (le_trans (le_of_lt hj) (le_of_lt hmn)), hce m (le_of_lt hmn)] at this
  rw [hleft, hfilter]

/-- Combining independence: if `f` is independent of the pair `(g, h)` and `g` is independent of
`h`, then the pair `(f, g)` is independent of `h`. -/
private lemma node_indepFun_prodMk_of_indepFun_prod {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : Ω → α} {g : Ω → β} {h : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : IndepFun f (fun ω => (g ω, h ω)) P) (hgh : IndepFun g h P) :
    IndepFun (fun ω => (f ω, g ω)) h P := by
  have hfg_indep : IndepFun f g P := hfgh.comp measurable_id measurable_fst
  have hfg : P.map (fun ω => (f ω, g ω)) = (P.map f).prod (P.map g) :=
    hfg_indep.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have h1 : P.map (fun ω => (f ω, (g ω, h ω))) =
      (P.map f).prod (P.map (fun ω => (g ω, h ω))) :=
    hfgh.map_prod_eq_prod_map_map hf.aemeasurable (hg.prodMk hh).aemeasurable
  have h2 : P.map (fun ω => (g ω, h ω)) = (P.map g).prod (P.map h) :=
    hgh.map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable
  have hmap : P.map (fun ω => ((f ω, g ω), h ω)) =
      (P.map (fun ω => (f ω, (g ω, h ω)))).map MeasurableEquiv.prodAssoc.symm := by
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (hf.prodMk (hg.prodMk hh))]
    rfl
  have h3 : ((P.map f).prod ((P.map g).prod (P.map h))).map MeasurableEquiv.prodAssoc.symm =
      ((P.map f).prod (P.map g)).prod (P.map h) := by
    have h4 := Measure.prodAssoc_prod (μ := P.map f) (ν := P.map g) (τ := P.map h)
    rw [← h4]
    rw [Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    have hcomp : (MeasurableEquiv.prodAssoc.symm : α × (β × γ) → (α × β) × γ) ∘
        (MeasurableEquiv.prodAssoc : ((α × β) × γ) → α × (β × γ)) = id := by
      ext p <;> rfl
    rw [hcomp, Measure.map_id]
  have hprod : P.map (fun ω => ((f ω, g ω), h ω)) =
      (P.map (fun ω => (f ω, g ω))).prod (P.map h) := by
    rw [hmap, h1, h2, h3, ← hfg]
  exact (indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable hh.aemeasurable).2 hprod

/-- After a shift by `n`, the increments of a random walk up to time `j` have the law of the first
`j + 1` values of a walk started at `0`. -/
private lemma node_identDistrib_shift_fin {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} (hS : IsRandomWalk S P) (n j : ℕ) :
    IdentDistrib (fun ω (i : Fin (j + 1)) => S (n + i) ω - S n ω)
      (fun ω (i : Fin (j + 1)) => S i ω) P P := by
  have h := Kallenberg.Internal.RandomWalk.identDistrib_shift hS n
  have hproj : Measurable (fun (x : ℕ → ℝ) (i : Fin (j + 1)) => x (i : ℕ)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
  exact h.comp hproj

/-- At a deterministic time, the past `(X0, S 0, …, S n)` is independent of the increments after
time `n` up to `j` steps. -/
private lemma node_indepFun_past_future_from {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {X0 : Ω → ℝ}
    (hSm : ∀ n, Measurable (S n)) (hS : IsRandomWalk S P) (hX0 : Measurable X0)
    (hind : IndepFun X0 (fun ω n => S n ω) P) (n j : ℕ) :
    IndepFun (fun ω => (X0 ω, fun i : Fin (n + 1) => S i ω))
      (fun ω (i : Fin (j + 1)) => S (n + i) ω - S n ω) P := by
  let pref : Ω → (Fin (n + 1) → ℝ) := fun ω i => S i ω
  let W : Ω → (Fin (j + 1) → ℝ) := fun ω i => S (n + i) ω - S n ω
  let Φ : (ℕ → ℝ) → (Fin (n + 1) → ℝ) × (Fin (j + 1) → ℝ) := fun s =>
    (fun i => s i, fun i => s (n + i) - s n)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk ?_ ?_
    · exact measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ℕ)
    · refine measurable_pi_iff.mpr fun i => ?_
      exact (measurable_pi_apply (n + (i : ℕ))).sub (measurable_pi_apply n)
  have hX0_ind : IndepFun X0 (fun ω => (pref ω, W ω)) P := by
    have hcomp := hind.comp measurable_id hΦ
    simpa [Function.comp_def, Φ, pref, W] using hcomp
  have hpref_meas : Measurable pref :=
    measurable_pi_iff.mpr fun i => hSm i
  have hW_meas : Measurable W :=
    measurable_pi_iff.mpr fun i => (hSm (n + (i : ℕ))).sub (hSm n)
  have hprefW : IndepFun pref W P :=
    Kallenberg.Internal.RandomWalk.indepFun_past_future hS n j
  have h := node_indepFun_prodMk_of_indepFun_prod hX0 hpref_meas hW_meas hX0_ind hprefW
  simpa [pref, W] using h

/-- The measure of the `k`-th ladder position restricted to time `n`, weighted by the position
`X0 + S n`. -/
private noncomputable def nodeNu {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (S : ℕ → Ω → ℝ) (X0 : Ω → ℝ) (k n : ℕ) : Measure ℝ :=
  (P.restrict {ω | strictAscTime S k ω = (n : ℕ∞)}).map (fun ω => X0 ω + S n ω)

private instance nodeIsFiniteMeasure_nodeNu {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (S : ℕ → Ω → ℝ) (X0 : Ω → ℝ) (k n : ℕ) :
    IsFiniteMeasure (nodeNu P S X0 k n) :=
  Measure.isFiniteMeasure_map _ _

private instance nodeIsFiniteMeasure_nodeKappaJ {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (S : ℕ → Ω → ℝ) (j : ℕ) :
    IsFiniteMeasure (nodeKappaJ P S j) :=
  Measure.isFiniteMeasure_map _ _

/-- Integrating the indicator of `B` translated by `z` against a measure gives the measure of the
translated set. -/
private lemma node_lintegral_indicator_add_eq_measure {κ : Measure ℝ} {B : Set ℝ}
    (hB : MeasurableSet B) (z : ℝ) :
    ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂κ = κ (nodeSub B z) := by
  have hmeas : MeasurableSet (nodeSub B z) := hB.preimage (measurable_id.add measurable_const)
  have hfun : (fun y : ℝ => B.indicator (1 : ℝ → ℝ≥0∞) (y + z)) =
      (nodeSub B z).indicator (1 : ℝ → ℝ≥0∞) := by
    funext y
    by_cases h : y + z ∈ B
    · have h' : y ∈ nodeSub B z := h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : y ∉ nodeSub B z := h
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hfun, lintegral_indicator_one hmeas]

/-- For a fixed `j`, the map `z ↦ κ_j (nodeSub B z)` is measurable. -/
private lemma node_measurable_kappa_nodeSub {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} (_hSm : ∀ n, Measurable (S n)) (j : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun z : ℝ => nodeKappaJ P S j (nodeSub B z)) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ B} :=
    hB.preimage (measurable_fst.add measurable_snd)
  have hmeas := measurable_measure_prodMk_left_finite (ν := nodeKappaJ P S j) hs
  have hfun : (fun z : ℝ => nodeKappaJ P S j (nodeSub B z)) =
      fun z => nodeKappaJ P S j (Prod.mk z ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ B}) := by
    funext z
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, nodeSub, add_comm]
  rw [hfun]
  exact hmeas

/-- The term of the pathwise decomposition for fixed `k, j, n` integrates to the corresponding term
of the occupation intensity of the ladder walk. -/
private lemma node_ladder_occupation_term {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {X0 : Ω → ℝ}
    (hSm : ∀ n, Measurable (S n)) (hS0 : ∀ ω, S 0 ω = 0) (hS : IsRandomWalk S P)
    (hX0 : Measurable X0) (hind : IndepFun X0 (fun ω n => S n ω) P)
    (k j n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ ω, ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | X0 ω + S (n + j) ω ∈ B}.indicator (1 : Ω → ℝ≥0∞) ω) ∂P =
      ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂(nodeKappaJ P S j) := by
  classical
  let pref : Ω → (Fin (n + 1) → ℝ) := fun ω i => S i ω
  let W : Ω → (Fin (j + 1) → ℝ) := fun ω i => S (n + i) ω - S n ω
  let V : Ω → ℝ × (Fin (n + 1) → ℝ) := fun ω => (X0 ω, pref ω)
  let A_fin : Set (Fin (n + 1) → ℝ) :=
    node_prefixExtend n ⁻¹' {y : ℕ → ℝ | ladderTime (· < ·) y k = (n : ℕ∞)}
  let C_fin : Set (Fin (j + 1) → ℝ) := {w | ∀ i : Fin (j + 1), w i ≤ 0}
  have hAfin_meas : MeasurableSet A_fin :=
    (node_measurableSet_seq_ladderTime_eq k n).preimage (node_measurable_prefixExtend n)
  have hCfin_meas : MeasurableSet C_fin := by
    have hset : C_fin = ⋂ i : Fin (j + 1), (fun w : Fin (j + 1) → ℝ => w i) ⁻¹' Set.Iic 0 := by
      ext w
      simp [C_fin]
    rw [hset]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Iic
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun i => hSm i
  have hW_meas : Measurable W :=
    measurable_pi_iff.mpr fun i => (hSm (n + (i : ℕ))).sub (hSm n)
  have hV_meas : Measurable V := hX0.prodMk hpref_meas
  let G : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ) → ℝ :=
    fun p => p.1.1 + p.1.2 (Fin.last n) + p.2 (Fin.last j)
  have hG_meas : Measurable G := by
    refine ((measurable_fst.comp measurable_fst).add ?_).add ?_
    · exact (measurable_pi_apply (Fin.last n)).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply (Fin.last j)).comp measurable_snd
  let F : ((ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ)) → ℝ≥0∞ :=
    fun p =>
      (A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) p.1.2) *
      (C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) p.2) *
      (B.indicator (1 : ℝ → ℝ≥0∞) (G p))
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ) =>
        A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) p.1.2) :=
      (measurable_const.indicator hAfin_meas).comp (measurable_snd.comp measurable_fst)
    have h2 : Measurable (fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ) =>
        C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) p.2) :=
      (measurable_const.indicator hCfin_meas).comp measurable_snd
    have h3 : Measurable (fun p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ) =>
        B.indicator (1 : ℝ → ℝ≥0∞) (G p)) :=
      (measurable_const.indicator hB).comp hG_meas
    exact (h1.mul h2).mul h3
  have hGω : ∀ ω, G (V ω, W ω) = X0 ω + S (n + j) ω := by
    intro ω
    simp only [G, V, pref, W, Fin.val_last]
    ring
  have hAind : ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞)) =
      fun ω => A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) (pref ω) := by
    funext ω
    by_cases h : strictAscTime S k ω = (n : ℕ∞)
    · have h' : pref ω ∈ A_fin := (node_ladderTime_eq_natCast_iff_prefixExtend S k n ω).1 h
      have hmem : ω ∈ {ω | strictAscTime S k ω = (n : ℕ∞)} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h']
      rfl
    · have h' : pref ω ∉ A_fin := fun hc =>
        h ((node_ladderTime_eq_natCast_iff_prefixExtend S k n ω).2 hc)
      have hmem : ω ∉ {ω | strictAscTime S k ω = (n : ℕ∞)} := h
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h']
  have hCind : ({ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0}.indicator
      (1 : Ω → ℝ≥0∞)) =
      fun ω => C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) (W ω) := by
    funext ω
    have hiff : (∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0) ↔ W ω ∈ C_fin := by
      constructor
      · intro h i
        rcases i with ⟨i, hi⟩
        by_cases h0 : i = 0
        · subst h0
          simp [W]
        · have hmem : i ∈ Finset.Icc 1 j := by
            rw [Finset.mem_Icc]
            exact ⟨by omega, by omega⟩
          exact h i hmem
      · intro h i hi
        rw [Finset.mem_Icc] at hi
        exact h ⟨i, by omega⟩
    by_cases h : ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0
    · have h' : W ω ∈ C_fin := hiff.1 h
      have hmem : ω ∈ {ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h']
      rfl
    · have h' : W ω ∉ C_fin := fun hc => h (hiff.2 hc)
      have hmem : ω ∉ {ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0} := h
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem h']
  have hlhs : ∫⁻ ω, ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | X0 ω + S (n + j) ω ∈ B}.indicator (1 : Ω → ℝ≥0∞) ω) ∂P =
      ∫⁻ ω, F (V ω, W ω) ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [hAind, hCind]
    simp only [F, V, hGω ω]
    by_cases h : X0 ω + S (n + j) ω ∈ B <;> simp [h]
  have hVW : IndepFun V W P :=
    node_indepFun_past_future_from hSm hS hX0 hind n j
  have hmapab : P.map (fun ω => (V ω, W ω)) = (P.map V).prod (P.map W) :=
    hVW.map_prod_eq_prod_map_map hV_meas.aemeasurable hW_meas.aemeasurable
  have hstep1 : ∫⁻ ω, F (V ω, W ω) ∂P =
      ∫⁻ p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ), F p
        ∂((P.map V).prod (P.map W)) := by
    rw [← hmapab]
    exact (lintegral_map' hF_meas.aemeasurable
      (hV_meas.prodMk hW_meas).aemeasurable).symm
  have hstep2 : ∫⁻ p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ), F p
        ∂((P.map V).prod (P.map W)) =
      ∫⁻ v : ℝ × (Fin (n + 1) → ℝ), ∫⁻ w : Fin (j + 1) → ℝ, F (v, w)
        ∂(P.map W) ∂(P.map V) :=
    lintegral_prod F hF_meas.aemeasurable
  let prefj : Ω → (Fin (j + 1) → ℝ) := fun ω i => S i ω
  have hprefj_meas : Measurable prefj := measurable_pi_iff.mpr fun i => hSm i
  have hWlaw : P.map W = P.map prefj := (node_identDistrib_shift_fin hS n j).map_eq
  have hinner : ∀ v : ℝ × (Fin (n + 1) → ℝ),
      ∫⁻ w, F (v, w) ∂(P.map W) =
        A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) v.2 *
          nodeKappaJ P S j (nodeSub B (v.1 + v.2 (Fin.last n))) := by
    intro v
    let z : ℝ := v.1 + v.2 (Fin.last n)
    have h1 : (fun w => F (v, w)) =
        fun w => A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) v.2 *
          (C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) w *
            B.indicator (1 : ℝ → ℝ≥0∞) (z + w (Fin.last j))) := by
      funext w
      simp only [F, G, z]
      ring
    have hmeas_w : Measurable (fun w : Fin (j + 1) → ℝ =>
        C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) w *
        B.indicator (1 : ℝ → ℝ≥0∞) (z + w (Fin.last j))) := by
      refine (measurable_const.indicator hCfin_meas).mul ?_
      exact (measurable_const.indicator hB).comp
        (measurable_const.add (measurable_pi_apply (Fin.last j)))
    rw [h1, lintegral_const_mul _ hmeas_w]
    congr 1
    rw [hWlaw]
    rw [lintegral_map' hmeas_w.aemeasurable hprefj_meas.aemeasurable]
    -- now integral over P of C_fin(pref ω) * B.ind(z + S j ω)
    have hC0meas : MeasurableSet {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} := by
      have hset : {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} =
          ⋂ i ∈ Finset.Icc 1 j, (S i) ⁻¹' Set.Iic 0 := by
        ext ω; simp
      rw [hset]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
        (hSm i) measurableSet_Iic
    have hCfin_pref : ∀ ω, C_fin.indicator (1 : (Fin (j + 1) → ℝ) → ℝ≥0∞) (prefj ω) =
        ({ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0}.indicator (1 : Ω → ℝ≥0∞) ω) := by
      intro ω
      have hiff : prefj ω ∈ C_fin ↔ ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0 := by
        constructor
        · intro h i hi
          rw [Finset.mem_Icc] at hi
          exact h ⟨i, by omega⟩
        · intro h i
          rcases i with ⟨i, hi⟩
          by_cases h0 : i = 0
          · subst h0
            simp [prefj, hS0 ω]
          · have hmem : i ∈ Finset.Icc 1 j := by
              rw [Finset.mem_Icc]
              exact ⟨by omega, by omega⟩
            exact h i hmem
      by_cases h : prefj ω ∈ C_fin
      · have h' := hiff.1 h
        have hmem : ω ∈ {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} := h'
        rw [Set.indicator_of_mem h, Set.indicator_of_mem hmem]
        rfl
      · have h' : ¬ (∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0) := fun hc => h (hiff.2 hc)
        have hmem : ω ∉ {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0} := h'
        rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hmem]
    have hpref_last : ∀ ω, prefj ω (Fin.last j) = S j ω := by
      intro ω
      simp [prefj, Fin.val_last]
    simp_rw [hCfin_pref]
    simp_rw [hpref_last]
    let C0 : Set Ω := {ω | ∀ i ∈ Finset.Icc 1 j, S i ω ≤ 0}
    rw [show (∫⁻ ω, C0.indicator (1 : Ω → ℝ≥0∞) ω *
        B.indicator (1 : ℝ → ℝ≥0∞) (z + S j ω) ∂P) =
        ∫⁻ ω, C0.indicator (fun ω => B.indicator (1 : ℝ → ℝ≥0∞) (z + S j ω)) ω ∂P from by
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ C0
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]]
    rw [lintegral_indicator hC0meas]
    have hgj : Measurable (fun y : ℝ => B.indicator (1 : ℝ → ℝ≥0∞) (z + y)) :=
      (measurable_const.indicator hB).comp (measurable_const.add measurable_id)
    rw [show (∫⁻ ω, B.indicator (1 : ℝ → ℝ≥0∞) (z + S j ω) ∂(P.restrict C0)) =
        ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (z + y) ∂(nodeKappaJ P S j) from by
      rw [← lintegral_map' hgj.aemeasurable (hSm j).aemeasurable]
      rfl]
    rw [show (fun y : ℝ => B.indicator (1 : ℝ → ℝ≥0∞) (z + y)) =
        fun y => B.indicator (1 : ℝ → ℝ≥0∞) (y + z) from funext fun y => by rw [add_comm]]
    exact node_lintegral_indicator_add_eq_measure (κ := nodeKappaJ P S j) hB z
  have hA_meas : MeasurableSet {ω | strictAscTime S k ω = (n : ℕ∞)} :=
    (node_measurable_strictAscTime hSm k) (by trivial : MeasurableSet ({(n : ℕ∞)} : Set ℕ∞))
  have hφ_meas : Measurable (fun z : ℝ => nodeKappaJ P S j (nodeSub B z)) :=
    node_measurable_kappa_nodeSub hSm j hB
  have hg_meas : Measurable (fun ω : Ω => X0 ω + S n ω) := hX0.add (hSm n)
  have houter :
      ∫⁻ v : ℝ × (Fin (n + 1) → ℝ),
          (A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) v.2 *
            nodeKappaJ P S j (nodeSub B (v.1 + v.2 (Fin.last n)))) ∂(P.map V) =
        ∫⁻ z, nodeKappaJ P S j (nodeSub B z) ∂(nodeNu P S X0 k n) := by
    let ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun v =>
      A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) v.2 *
        nodeKappaJ P S j (nodeSub B (v.1 + v.2 (Fin.last n)))
    have hψ_meas : Measurable ψ := by
      refine ((measurable_const.indicator hAfin_meas).comp measurable_snd).mul ?_
      refine hφ_meas.comp ?_
      exact measurable_fst.add ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have hback : ∫⁻ v, ψ v ∂(P.map V) = ∫⁻ ω, ψ (V ω) ∂P :=
      lintegral_map' hψ_meas.aemeasurable hV_meas.aemeasurable
    have hcomp : (fun ω => ψ (V ω)) =
        fun ω => ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
          (fun z => nodeKappaJ P S j (nodeSub B z)) (X0 ω + S n ω) := by
      funext ω
      simp only [ψ, V, pref]
      rw [← congrFun hAind ω]
      simp [Fin.val_last]
    rw [hback, hcomp]
    have hA_eq : (fun ω => ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
        (fun z => nodeKappaJ P S j (nodeSub B z)) (X0 ω + S n ω)) =
        ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator
          (fun ω => nodeKappaJ P S j (nodeSub B (X0 ω + S n ω)))) := by
      funext ω
      by_cases h : ω ∈ {ω | strictAscTime S k ω = (n : ℕ∞)}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [hA_eq, lintegral_indicator hA_meas]
    exact (lintegral_map' hφ_meas.aemeasurable hg_meas.aemeasurable).symm
  have hswap :
      ∫⁻ z, nodeKappaJ P S j (nodeSub B z) ∂(nodeNu P S X0 k n) =
        ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂(nodeKappaJ P S j) := by
    let ν : Measure ℝ := nodeNu P S X0 k n
    let κ : Measure ℝ := nodeKappaJ P S j
    let f : ℝ × ℝ → ℝ≥0∞ := fun p => B.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)
    have hf : Measurable f :=
      (measurable_const.indicator hB).comp (measurable_fst.add measurable_snd)
    have hleft : ∫⁻ z, κ (nodeSub B z) ∂ν =
        ∫⁻ z, ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂κ ∂ν := by
      refine lintegral_congr fun z => ?_
      exact (node_lintegral_indicator_add_eq_measure (κ := κ) hB z).symm
    rw [hleft]
    have htoProd : ∫⁻ z, ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂κ ∂ν =
        ∫⁻ p, f p ∂(ν.prod κ) := by
      calc ∫⁻ z, ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (y + z) ∂κ ∂ν
          = ∫⁻ z, ∫⁻ y, f (z, y) ∂κ ∂ν := by
              refine lintegral_congr fun z => lintegral_congr fun y => ?_
              simp only [f, add_comm]
        _ = ∫⁻ p, f p ∂(ν.prod κ) := (lintegral_prod f hf.aemeasurable).symm
    rw [htoProd, lintegral_prod_symm f hf.aemeasurable]
    refine lintegral_congr fun y => ?_
    simpa [f, ν] using (node_lintegral_indicator_add_eq_measure (κ := ν) hB y)
  calc
    ∫⁻ ω, ({ω | strictAscTime S k ω = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0}.indicator (1 : Ω → ℝ≥0∞) ω) *
        ({ω | X0 ω + S (n + j) ω ∈ B}.indicator (1 : Ω → ℝ≥0∞) ω) ∂P
        = ∫⁻ ω, F (V ω, W ω) ∂P := hlhs
    _ = ∫⁻ p : (ℝ × (Fin (n + 1) → ℝ)) × (Fin (j + 1) → ℝ), F p
          ∂((P.map V).prod (P.map W)) := hstep1
    _ = ∫⁻ v : ℝ × (Fin (n + 1) → ℝ), ∫⁻ w : Fin (j + 1) → ℝ, F (v, w)
          ∂(P.map W) ∂(P.map V) := hstep2
    _ = ∫⁻ v : ℝ × (Fin (n + 1) → ℝ),
          (A_fin.indicator (1 : (Fin (n + 1) → ℝ) → ℝ≥0∞) v.2 *
            nodeKappaJ P S j (nodeSub B (v.1 + v.2 (Fin.last n)))) ∂(P.map V) := by
        refine lintegral_congr fun v => ?_
        exact hinner v
    _ = ∫⁻ z, nodeKappaJ P S j (nodeSub B z) ∂(nodeNu P S X0 k n) := houter
    _ = ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂(nodeKappaJ P S j) := hswap

/-- If the `k`-th strict ascending ladder time is `n`, then the path stays at most `x n` for the
next `j` steps iff `n + j` is before the next strict ascending ladder time. -/
private lemma node_ladder_succ_gt_iff {x : ℕ → ℝ}
    (hfin : ∀ k : ℕ, ladderTime (· < ·) x k < ⊤) {k n : ℕ}
    (hn : ladderTime (· < ·) x k = (n : ℕ∞)) (j : ℕ) :
    (∀ i ∈ Finset.Icc 1 j, x (n + i) - x n ≤ 0) ↔
      n + j < (ladderTime (· < ·) x (k + 1)).toNat := by
  classical
  let m := (ladderTime (· < ·) x (k + 1)).toNat
  have hm : ladderTime (· < ·) x (k + 1) = (m : ℕ∞) :=
    (ENat.natCast_toNat (hfin (k + 1)).ne).symm
  obtain ⟨j0, hj0, hlt, hx, hinter⟩ :=
    (Kallenberg.Internal.RandomWalk.ladderTime_succ_eq_coe_iff (· < ·) (fun i => x i) k m).1 hm
  have hj0n : j0 = n := Nat.cast_injective (hj0.symm.trans hn)
  subst j0
  constructor
  · intro h
    by_contra hnot
    have hle : m ≤ n + j := Nat.le_of_not_gt hnot
    have hnm : n < m := hlt
    have hi1 : 1 ≤ m - n := by omega
    have hij : m - n ≤ j := by omega
    have hsub : n + (m - n) = m := by omega
    have hle' := h (m - n) (by rw [Finset.mem_Icc]; exact ⟨hi1, hij⟩)
    rw [hsub] at hle'
    linarith
  · intro h i hi
    rw [Finset.mem_Icc] at hi
    have hni_lt : n + i < m := lt_of_le_of_lt (Nat.add_le_add_left hi.2 n) h
    have hni_gt : n < n + i := Nat.lt_add_of_pos_right hi.1
    have hnot := hinter (n + i) hni_gt hni_lt
    linarith

/-- The sequence of strict ascending ladder times is strictly increasing. -/
private lemma node_strictMono_ladderTime {x : ℕ → ℝ}
    (hfin : ∀ k : ℕ, ladderTime (· < ·) x k < ⊤) :
    StrictMono fun k : ℕ => (ladderTime (· < ·) x k).toNat := by
  intro a b hab
  let m := (ladderTime (· < ·) x b).toNat
  have hm : ladderTime (· < ·) x b = (m : ℕ∞) :=
    (ENat.natCast_toNat (hfin b).ne).symm
  obtain ⟨j, hj, hjb⟩ :=
    Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt (· < ·) x hab hm
  have hja : (ladderTime (· < ·) x a).toNat = j := by
    rw [hj]; simp
  change (ladderTime (· < ·) x a).toNat < (ladderTime (· < ·) x b).toNat
  omega

/-- Each index `m` lies in the interval between two consecutive strict ascending ladder times, for a
unique order `k`. -/
private lemma node_exists_unique_ladder_interval {x : ℕ → ℝ}
    (hfin : ∀ k : ℕ, ladderTime (· < ·) x k < ⊤) (m : ℕ) :
    ∃! k : ℕ, (ladderTime (· < ·) x k).toNat ≤ m ∧
      m < (ladderTime (· < ·) x (k + 1)).toNat := by
  classical
  let τ : ℕ → ℕ := fun k => (ladderTime (· < ·) x k).toNat
  have hmono : StrictMono τ := node_strictMono_ladderTime hfin
  have hτ0 : τ 0 = 0 := by
    have h0 : ladderTime (· < ·) x 0 = (0 : ℕ∞) := rfl
    simp [τ, h0]
  have hge : ∀ k, k ≤ τ k := by
    intro k
    induction k with
    | zero => simp [hτ0]
    | succ k ih =>
      have hsk : τ k < τ (k + 1) := hmono (by omega : k < k + 1)
      omega
  have hex : ∃ k : ℕ, m < τ k := ⟨m + 1, lt_of_lt_of_le (Nat.lt_succ_self m) (hge (m + 1))⟩
  let k0 := Nat.find hex
  have hk0 : m < τ k0 := Nat.find_spec hex
  have hk0_ne : k0 ≠ 0 := by
    intro h
    rw [h, hτ0] at hk0
    omega
  have hτprev : τ (k0 - 1) ≤ m := by
    have hnot : ¬ m < τ (k0 - 1) := by
      apply Nat.find_min hex
      omega
    omega
  refine ⟨k0 - 1, ⟨hτprev, ?_⟩, ?_⟩
  · have hk0' : k0 - 1 + 1 = k0 := by omega
    rw [hk0']
    exact hk0
  · intro k hk
    by_contra hne
    have hklt : k < k0 - 1 := by
      by_contra hnot
      have hgek : k0 - 1 ≤ k := le_of_not_gt hnot
      rcases eq_or_lt_of_le hgek with h | hlt
      · exact hne h.symm
      · have hle : k0 ≤ k := by omega
        have hmono' : τ k0 ≤ τ k := hmono.monotone hle
        have hk1 : τ k ≤ m := hk.1
        omega
    have hle : k + 1 ≤ k0 - 1 := by omega
    have hmono' : τ (k + 1) ≤ τ (k0 - 1) := hmono.monotone hle
    have hk2 : m < τ (k + 1) := hk.2
    omega

/-- A nonnegative series on `ℕ` can be summed over the intervals between consecutive strict
ascending ladder times. -/
private lemma node_tsum_ladder_intervals {x : ℕ → ℝ}
    (hfin : ∀ k : ℕ, ladderTime (· < ·) x k < ⊤) (f : ℕ → ℝ≥0∞) :
    ∑' m : ℕ, f m =
      ∑' k : ℕ, ∑' j : ℕ,
        if (ladderTime (· < ·) x k).toNat + j < (ladderTime (· < ·) x (k + 1)).toNat
        then f ((ladderTime (· < ·) x k).toNat + j) else 0 := by
  classical
  let τ : ℕ → ℕ := fun k => (ladderTime (· < ·) x k).toNat
  have hmono : StrictMono τ := node_strictMono_ladderTime hfin
  have hinner : ∀ k : ℕ,
      (∑' j : ℕ, if τ k + j < τ (k + 1) then f (τ k + j) else 0) =
        ∑ m ∈ Finset.Ico (τ k) (τ (k + 1)), f m := by
    intro k
    let d := τ (k + 1) - τ k
    have hsk : τ k < τ (k + 1) := hmono (by omega : k < k + 1)
    have hd : 0 < d := by omega
    have hiff : ∀ j : ℕ, τ k + j < τ (k + 1) ↔ j < d := by
      intro j; omega
    rw [tsum_eq_sum (s := Finset.range d)]
    · have hsum : (∑ j ∈ Finset.range d,
          if τ k + j < τ (k + 1) then f (τ k + j) else 0) =
          ∑ j ∈ Finset.range d, f (τ k + j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [((hiff j).2 (Finset.mem_range.1 hj))]
      rw [hsum]
      refine Finset.sum_bij (fun j _ => τ k + j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j < d := Finset.mem_range.1 hj
        rw [Finset.mem_Ico]
        omega
      · intro j1 _ j2 _ heq
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨m - τ k, ?_, ?_⟩
        · rw [Finset.mem_range]
          omega
        · omega
      · intro j _
        rfl
    · intro j hj
      have hj' : ¬ j < d := by simpa [Finset.mem_range] using hj
      have hnot : ¬ τ k + j < τ (k + 1) := fun hc => hj' ((hiff j).1 hc)
      simp [hnot]
  have houter : (∑' k : ℕ, ∑' j : ℕ,
        if τ k + j < τ (k + 1) then f (τ k + j) else 0) =
      ∑' k : ℕ, ∑ m ∈ Finset.Ico (τ k) (τ (k + 1)), f m := by
    simp_rw [hinner]
  rw [houter]
  have hfinite : ∀ k : ℕ, (∑ m ∈ Finset.Ico (τ k) (τ (k + 1)), f m) =
      ∑' m : ℕ, (if m ∈ Finset.Ico (τ k) (τ (k + 1)) then f m else 0) := by
    intro k
    rw [tsum_eq_sum (s := Finset.Ico (τ k) (τ (k + 1)))]
    · refine Finset.sum_congr rfl fun m hm => by simp [hm]
    · intro m hm
      simp [hm]
  simp_rw [hfinite]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  obtain ⟨k0, hk0, huniq⟩ := node_exists_unique_ladder_interval hfin m
  rw [tsum_eq_single k0]
  · simp [hk0, Finset.mem_Ico, τ]
  · intro k hk
    have hnot : m ∉ Finset.Ico (τ k) (τ (k + 1)) := by
      intro hmem
      rw [Finset.mem_Ico] at hmem
      exact hk (huniq k hmem)
    simp [hnot]

/-- Pathwise decomposition of the occupation sum along strict ascending ladder times: each index
lies in exactly one interval from a ladder time (included) to the next (excluded). -/
private lemma node_tsum_ladder_decomp {x : ℕ → ℝ}
    (hfin : ∀ k : ℕ, ladderTime (· < ·) x k < ⊤) {B : Set ℝ} :
    ∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (x m) =
      ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ,
        ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) n) *
        ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0}.indicator
          (1 : ℕ → ℝ≥0∞) n) *
        B.indicator (1 : ℝ → ℝ≥0∞) (x (n + j)) := by
  classical
  have hinner_n : ∀ k j : ℕ,
      (∑' n : ℕ,
        ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) n) *
        ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0}.indicator
          (1 : ℕ → ℝ≥0∞) n) *
        B.indicator (1 : ℝ → ℝ≥0∞) (x (n + j))) =
        ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator
          (1 : ℕ → ℝ≥0∞) (ladderTime (· < ·) x k).toNat) *
        ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0}.indicator
          (1 : ℕ → ℝ≥0∞) (ladderTime (· < ·) x k).toNat) *
        B.indicator (1 : ℝ → ℝ≥0∞)
          (x ((ladderTime (· < ·) x k).toNat + j)) := by
    intro k j
    let t := (ladderTime (· < ·) x k).toNat
    have ht : ladderTime (· < ·) x k = (t : ℕ∞) :=
      (ENat.natCast_toNat (hfin k).ne).symm
    have hzero : ∀ n : ℕ, n ≠ t →
        ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) n) *
        ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0}.indicator
          (1 : ℕ → ℝ≥0∞) n) *
        B.indicator (1 : ℝ → ℝ≥0∞) (x (n + j)) = 0 := by
      intro n hn
      have hnot : ladderTime (· < ·) x k ≠ (n : ℕ∞) := by
        intro heq
        have hcast : (t : ℕ∞) = (n : ℕ∞) := ht.symm.trans heq
        exact hn (Nat.cast_injective hcast).symm
      have hmem : n ∉ {n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)} := hnot
      rw [Set.indicator_of_notMem hmem, zero_mul, zero_mul]
    rw [tsum_eq_single t hzero]
  rw [node_tsum_ladder_intervals hfin (fun m => B.indicator (1 : ℝ → ℝ≥0∞) (x m))]
  refine tsum_congr fun k => tsum_congr fun j => ?_
  rw [hinner_n k j]
  let t := (ladderTime (· < ·) x k).toNat
  have ht : ladderTime (· < ·) x k = (t : ℕ∞) :=
    (ENat.natCast_toNat (hfin k).ne).symm
  have hiff := node_ladder_succ_gt_iff hfin ht j
  change (if t + j < (ladderTime (· < ·) x (k + 1)).toNat then
      B.indicator (1 : ℝ → ℝ≥0∞) (x (t + j)) else 0) =
    ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) t) *
    ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0}.indicator (1 : ℕ → ℝ≥0∞) t) *
    B.indicator (1 : ℝ → ℝ≥0∞) (x (t + j))
  have hA : ({n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}.indicator
      (1 : ℕ → ℝ≥0∞) t) = 1 := by
    rw [Set.indicator_of_mem (show t ∈ {n' : ℕ | ladderTime (· < ·) x k = (n' : ℕ∞)}
      from ht)]
    rfl
  rw [hA, one_mul]
  by_cases h1 : t + j < (ladderTime (· < ·) x (k + 1)).toNat
  · have hC : t ∈ {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0} := hiff.2 h1
    rw [Set.indicator_of_mem hC, Pi.one_apply, one_mul]
    simp only [h1, ↓reduceIte]
  · have hC : t ∉ {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, x (n' + i) - x n' ≤ 0} :=
      fun hc => h1 (hiff.1 hc)
    rw [Set.indicator_of_notMem hC, zero_mul]
    simp only [h1, ↓reduceIte]

/-- Summing the measures `nodeNu` over the time `n` at which the `k`-th ladder time is attained
gives the law of the `k`-th ladder position. -/
private lemma node_tsum_nodeNu_apply {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {X0 : Ω → ℝ} (hSm : ∀ n, Measurable (S n))
    (hX0 : Measurable X0) {k : ℕ} (hfin : P {ω | strictAscTime S k ω < ⊤} = 1)
    {C : Set ℝ} (hC : MeasurableSet C) :
    (Measure.sum fun n => nodeNu P S X0 k n) C =
      (P.map (fun ω => X0 ω + strictAscHeight S k ω)) C := by
  classical
  let A : ℕ → Set Ω := fun n => {ω | strictAscTime S k ω = (n : ℕ∞)}
  let g : ℕ → Ω → ℝ := fun n ω => X0 ω + S n ω
  let E : ℕ → Set Ω := fun n => g n ⁻¹' C
  have hτmeas : Measurable (strictAscTime S k) := node_measurable_strictAscTime hSm k
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    hτmeas (by trivial : MeasurableSet ({(n : ℕ∞)} : Set ℕ∞))
  have hEmeas : ∀ n, MeasurableSet (E n) :=
    fun n => (hX0.add (hSm n)) hC
  have hdisp : Pairwise (Disjoint on A) := by
    intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    intro ω hn hm
    simp only [A, Set.mem_ofPred_eq] at hn hm
    exact hnm (Nat.cast_injective (hn.symm.trans hm))
  have hdisp' : Pairwise (Disjoint on fun n => A n ∩ E n) :=
    fun n m hnm => (hdisp hnm).mono Set.inter_subset_left Set.inter_subset_left
  have hterm : ∀ n, nodeNu P S X0 k n C = P (A n ∩ E n) := by
    intro n
    have hgmeas : Measurable (fun ω => X0 ω + S n ω) := hX0.add (hSm n)
    have hmap := Measure.map_apply (μ := P.restrict (A n)) hgmeas hC
    change ((P.restrict (A n)).map (fun ω => X0 ω + S n ω)) C = P (A n ∩ E n)
    rw [hmap, Measure.restrict_apply (hgmeas hC)]
    exact congrArg P (Set.inter_comm (E n) (A n))
  rw [Measure.sum_apply _ hC]
  simp_rw [hterm]
  rw [← measure_iUnion (f := fun n => A n ∩ E n) hdisp'
    fun n => (hAmeas n).inter (hEmeas n)]
  let U : Set Ω := ⋃ n, A n ∩ E n
  let V : Set Ω := {ω | X0 ω + S (strictAscTime S k ω).toNat ω ∈ C}
  have hUeq : U = {ω | strictAscTime S k ω < ⊤ ∧
      X0 ω + S (strictAscTime S k ω).toNat ω ∈ C} := by
    ext ω
    simp only [U, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A, E, g]
    constructor
    · rintro ⟨n, hn, hEn⟩
      have hcast : strictAscTime S k ω = (n : ℕ∞) := hn
      have hlt : strictAscTime S k ω < ⊤ := by rw [hcast]; exact ENat.natCast_lt_top n
      have hto : (strictAscTime S k ω).toNat = n := by rw [hcast]; simp
      exact ⟨hlt, by simpa [hto] using hEn⟩
    · rintro ⟨hlt, hmem⟩
      refine ⟨(strictAscTime S k ω).toNat, ?_, ?_⟩
      · exact (ENat.natCast_toNat hlt.ne).symm
      · simpa using hmem
  have hlt_ae : ∀ᵐ ω ∂P, strictAscTime S k ω < ⊤ := by
    rw [ae_iff]
    have hmeas : MeasurableSet {ω | strictAscTime S k ω < ⊤} :=
      measurableSet_strictAscTime_lt_top hSm k
    have hset : {ω | ¬ strictAscTime S k ω < ⊤} = {ω | strictAscTime S k ω < ⊤}ᶜ := by
      ext ω; simp
    rw [hset, measure_compl hmeas (measure_ne_top P _), hfin, measure_univ, tsub_self]
  have hae : U =ᵐ[P] V := by
    filter_upwards [hlt_ae] with ω hω
    apply propext
    constructor
    · intro hU
      rw [hUeq] at hU
      exact hU.2
    · intro hV
      rw [hUeq]
      exact ⟨hω, hV⟩
  change P U = (P.map (fun ω => X0 ω + strictAscHeight S k ω)) C
  rw [measure_congr hae]
  have htoNat : Measurable (fun ω => (strictAscTime S k ω).toNat) :=
    (Measurable.of_discrete (f := fun x : ℕ∞ => x.toNat)).comp hτmeas
  have hS_joint : Measurable (fun p : Ω × ℕ => S p.2 p.1) :=
    measurable_from_prod_countable_left (f := fun p : Ω × ℕ => S p.2 p.1) hSm
  have hval : Measurable (fun ω => S (strictAscTime S k ω).toNat ω) :=
    hS_joint.comp (measurable_id.prodMk htoNat)
  have hVmeas : Measurable (fun ω => X0 ω + S (strictAscTime S k ω).toNat ω) :=
    hX0.add hval
  rw [show P V = (P.map (fun ω => X0 ω + S (strictAscTime S k ω).toNat ω)) C from
    (Measure.map_apply hVmeas hC).symm]
  have hmapeq : (fun ω => X0 ω + S (strictAscTime S k ω).toNat ω) =ᵐ[P]
      (fun ω => X0 ω + strictAscHeight S k ω) := by
    filter_upwards [hlt_ae] with ω hω
    simp [strictAscHeight, hω]
  rw [Measure.map_congr hmapeq]

/-- For any finite measure `κ`, the map `y ↦ κ (nodeSub B y)` is measurable. -/
private lemma node_measurable_measure_nodeSub {κ : Measure ℝ} [IsFiniteMeasure κ]
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun y : ℝ => κ (nodeSub B y)) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ∈ B} :=
    hB.preimage (measurable_fst.add measurable_snd)
  have hmeas := measurable_measure_prodMk_left_finite (ν := κ) hs
  have hfun : (fun y : ℝ => κ (nodeSub B y)) =
      fun y => κ (Prod.mk y ⁻¹' {p : ℝ × ℝ | p.1 + p.2 ∈ B}) := by
    funext y
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, nodeSub, add_comm]
  rw [hfun]
  exact hmeas

/-- Summing over the ladder time `n` and the ladder index `k`, the iterated integrals against
`nodeNu` give the integral against the occupation intensity of the ladder walk. -/
private lemma node_tsum_tsum_nodeNu_lintegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {X0 : Ω → ℝ}
    (hSm : ∀ n, Measurable (S n)) (hX0 : Measurable X0)
    (hfin : ∀ k : ℕ, P {ω | strictAscTime S k ω < ⊤} = 1)
    (j : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (∑' k : ℕ, ∑' n : ℕ,
        ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂(nodeKappaJ P S j)) =
      ∫⁻ y, (occupationIntensity (fun k ω => X0 ω + strictAscHeight S k ω) P)
        (nodeSub B y) ∂(nodeKappaJ P S j) := by
  classical
  let κ : Measure ℝ := nodeKappaJ P S j
  let Y : ℕ → Ω → ℝ := fun k ω => X0 ω + strictAscHeight S k ω
  have hYm : ∀ k, Measurable (Y k) :=
    fun k => hX0.add (measurable_strictAscHeight hSm k)
  have hCmeas : ∀ y : ℝ, MeasurableSet (nodeSub B y) :=
    fun y => hB.preimage (measurable_id.add measurable_const)
  have hEq1 : ∀ k : ℕ,
      (∑' n : ℕ, ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂κ) =
        ∫⁻ y, (P.map (Y k)) (nodeSub B y) ∂κ := by
    intro k
    have hmeas : ∀ n : ℕ, Measurable (fun y : ℝ => nodeNu P S X0 k n (nodeSub B y)) :=
      fun n => node_measurable_measure_nodeSub (κ := nodeNu P S X0 k n) hB
    rw [← lintegral_tsum (fun n => (hmeas n).aemeasurable)]
    congr 1
    funext y
    rw [← Measure.sum_apply _ (hCmeas y)]
    simpa [Y] using node_tsum_nodeNu_apply hSm hX0 (hfin k) (hCmeas y)
  have hEq2 :
      (∑' k : ℕ, ∫⁻ y, (P.map (Y k)) (nodeSub B y) ∂κ) =
        ∫⁻ y, (∑' k : ℕ, (P.map (Y k)) (nodeSub B y)) ∂κ := by
    have hmeas : ∀ k : ℕ, Measurable (fun y : ℝ => (P.map (Y k)) (nodeSub B y)) :=
      fun k => node_measurable_measure_nodeSub (κ := P.map (Y k)) hB
    rw [← lintegral_tsum (fun k => (hmeas k).aemeasurable)]
  have hsumY : ∀ y : ℝ, (∑' k : ℕ, (P.map (Y k)) (nodeSub B y)) =
      (occupationIntensity Y P) (nodeSub B y) := by
    intro y
    have hocc := (Kallenberg.lintegral_occupationIntensity (P := P) (X := Y) (fun k => (hYm k).aemeasurable)).2
    rw [hocc, Measure.sum_apply _ (hCmeas y)]
  calc
    (∑' k : ℕ, ∑' n : ℕ,
        ∫⁻ y, nodeNu P S X0 k n (nodeSub B y) ∂(nodeKappaJ P S j))
        = ∑' k : ℕ, ∫⁻ y, (P.map (Y k)) (nodeSub B y) ∂κ := by
          refine tsum_congr fun k => ?_
          exact hEq1 k
    _ = ∫⁻ y, (∑' k : ℕ, (P.map (Y k)) (nodeSub B y)) ∂κ := hEq2
    _ = ∫⁻ y, (occupationIntensity Y P) (nodeSub B y) ∂κ := by
          refine lintegral_congr fun y => ?_
          exact hsumY y

/-- An indicator indexed by `ℕ` at the value of a ladder time equals the corresponding indicator on
the sample space. -/
private lemma node_indicator_ladder_nat_eq_omega {Ω : Type*} (S : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    ({n' : ℕ | strictAscTime S k ω = (n' : ℕ∞)}.indicator (1 : ℕ → ℝ≥0∞) n) =
      ({ω' : Ω | strictAscTime S k ω' = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) := by
  by_cases h : strictAscTime S k ω = (n : ℕ∞)
  · have h1 : n ∈ {n' : ℕ | strictAscTime S k ω = (n' : ℕ∞)} := h
    have h2 : ω ∈ {ω' : Ω | strictAscTime S k ω' = (n : ℕ∞)} := h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    rfl
  · have h1 : n ∉ {n' : ℕ | strictAscTime S k ω = (n' : ℕ∞)} := h
    have h2 : ω ∉ {ω' : Ω | strictAscTime S k ω' = (n : ℕ∞)} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- A condition on the next `j` steps, indexed by `ℕ`, agrees at the value of a ladder time with the
corresponding condition on the sample space. -/
private lemma node_indicator_cond_nat_eq_omega {Ω : Type*} (S : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω) :
    ({n' : ℕ | ∀ i ∈ Finset.Icc 1 j, S (n' + i) ω - S n' ω ≤ 0}.indicator
      (1 : ℕ → ℝ≥0∞) n) =
      ({ω' : Ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω' - S n ω' ≤ 0}.indicator
      (1 : Ω → ℝ≥0∞) ω) := by
  by_cases h : ∀ i ∈ Finset.Icc 1 j, S (n + i) ω - S n ω ≤ 0
  · have h1 : n ∈ {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, S (n' + i) ω - S n' ω ≤ 0} := h
    have h2 : ω ∈ {ω' : Ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω' - S n ω' ≤ 0} := h
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    rfl
  · have h1 : n ∉ {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, S (n' + i) ω - S n' ω ≤ 0} := h
    have h2 : ω ∉ {ω' : Ω | ∀ i ∈ Finset.Icc 1 j, S (n + i) ω' - S n ω' ≤ 0} := h
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- An indicator of a set evaluated at a point equals the indicator of the preimage. -/
private lemma node_indicator_apply_eq_preimage {Ω : Type*} {g : Ω → ℝ} {B : Set ℝ} (ω : Ω) :
    B.indicator (1 : ℝ → ℝ≥0∞) (g ω) = (g ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) ω := by
  by_cases h : g ω ∈ B
  · have h' : ω ∈ g ⁻¹' B := h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    rfl
  · have h' : ω ∉ g ⁻¹' B := h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- Adding a constant to a sequence does not change its strict ascending ladder times. -/
private lemma node_strictAscTime_add_const {Ω : Type*} (S : ℕ → Ω → ℝ) (c : Ω → ℝ) (k : ℕ)
    (ω : Ω) :
    strictAscTime (fun n ω' => c ω' + S n ω') k ω = strictAscTime S k ω := by
  exact Kallenberg.Internal.RandomWalk.ladderTime_congr (r := (· < ·)) (r' := (· < ·))
    (x := fun n => c ω + S n ω) (x' := fun n => S n ω)
    (fun i j => by constructor <;> intro h <;> linarith) k

/-- For a measurable law `μ` with positive mean, the occupation intensity of a walk whose delay law
is the equilibrium delay of the ladder height law is `m⁻¹` times Lebesgue measure on `[0, ∞)`. -/
private lemma node_occupationIntensity_apply_of_mem_Ici {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Xm Sm : ℕ → Ω → ℝ} {X0m : Ω → ℝ} {μ : Measure ℝ}
    (hmXm : ∀ n, Measurable (Xm n)) (hmSm : ∀ n, Measurable (Sm n)) (hmX0 : Measurable X0m)
    (hXm : IsRandomWalkFrom Xm μ μ.ladderHeightLaw.equilibriumDelay P)
    (hSm_rw : IsRandomWalk Sm P) (hSm0 : ∀ ω, Sm 0 ω = 0)
    (hXm_decomp : ∀ n ω, Xm n ω = X0m ω + Sm n ω)
    (hind : IndepFun X0m (fun ω n => Sm n ω) P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    (hfin_k : ∀ k : ℕ, P {ω | strictAscTime Sm k ω < ⊤} = 1)
    {B : Set ℝ} (hB : MeasurableSet B) (hBnn : B ⊆ Set.Ici 0) :
    (occupationIntensity Xm P) B =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ * volume B := by
  classical
  let lam : Measure ℝ := μ.ladderHeightLaw
  let ν : Measure ℝ := lam.equilibriumDelay
  let Eτ1 : ℝ≥0∞ := ∫⁻ ω, (strictAscTime Sm 1 ω : ℝ≥0∞) ∂P
  letI nodeIsProbabilityMeasureμ : IsProbabilityMeasure μ :=
    hXm.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hspec := ladderHeightLaw_spec (μ := μ) hint hpos
  letI nodeIsProbabilityMeasureLam : IsProbabilityMeasure lam := hspec.1
  letI nodeIsProbabilityMeasureNu : IsProbabilityMeasure ν := hspec.2.2.2.2.1
  have hlamIic : lam (Set.Iic 0) = 0 := hspec.2.1
  have hlamIio : lam (Set.Iio 0) = 0 := by
    apply measure_mono_null ?_ hlamIic
    intro x hx
    exact le_of_lt hx
  have hlampos : 0 < ∫⁻ x, ENNReal.ofReal x ∂lam := hspec.2.2.1
  have hlamfin : ∫⁻ x, ENNReal.ofReal x ∂lam < ∞ := hspec.2.2.2.1
  have hνIio : ν (Set.Iio 0) = 0 := hspec.2.2.2.2.2
  -- the step walk `Sm` is a walk from `0` with step law `μ`
  have hLawSm1 : HasLaw (Sm 1) μ P := by
    refine hXm.hasLaw_step.congr ?_
    filter_upwards with ω
    rw [hXm_decomp 1 ω, hXm_decomp 0 ω, hSm0 ω]
    ring
  have hSm_from : IsRandomWalkFrom Sm μ (Measure.dirac 0) P := by
    have h := (Kallenberg.Internal.Renewal.isRandomWalk_iff_isRandomWalkFrom_dirac
      (X := Sm) (P := P)).1 hSm_rw
    simpa [hLawSm1.map_eq] using h
  -- Wald
  obtain ⟨hτpos, hτfin, hlam_mean⟩ :=
    node_lintegral_ladderHeightLaw_eq hmSm hSm0 hSm_from hint hpos
  -- the ladder walk
  let Y : ℕ → Ω → ℝ := fun n ω => Xm 0 ω + strictAscHeight (fun k ω => Xm k ω - Xm 0 ω) n ω
  have hY : IsRandomWalkFrom Y lam ν P :=
    isRandomWalkFrom_add_strictAscHeight hmXm hXm
  let Y' : ℕ → Ω → ℝ := fun n ω => X0m ω + strictAscHeight Sm n ω
  have hY_eq : Y = Y' := by
    funext n ω
    have h0 : Xm 0 ω = X0m ω := by
      rw [hXm_decomp 0 ω, hSm0 ω, add_zero]
    have hsub : (fun k ω' => Xm k ω' - Xm 0 ω') = Sm := by
      funext k ω'
      rw [hXm_decomp k ω', hXm_decomp 0 ω', hSm0 ω']
      ring
    simp only [Y, Y', h0, hsub]
  have hY' : IsRandomWalkFrom Y' lam ν P := by
    rw [hY_eq] at hY
    exact hY
  have hYst : IsStationaryOnHalfLine (occupationMeasure Y') P := by
    refine (Kallenberg.Internal.Renewal.isStationaryOnHalfLine_iff_eq_equilibriumDelay
      hY' hlamIio hνIio hlampos).2 ⟨hlamfin, ?_⟩
    rfl
  -- the pathwise decomposition term
  let term : ℕ → ℕ → ℕ → Ω → ℝ≥0∞ := fun k j n ω =>
    ({ω' : Ω | strictAscTime Sm k ω' = (n : ℕ∞)}.indicator (1 : Ω → ℝ≥0∞) ω) *
    ({ω' : Ω | ∀ i ∈ Finset.Icc 1 j, Sm (n + i) ω' - Sm n ω' ≤ 0}.indicator
      (1 : Ω → ℝ≥0∞) ω) *
    ({ω' : Ω | X0m ω' + Sm (n + j) ω' ∈ B}.indicator (1 : Ω → ℝ≥0∞) ω)
  have hmeasTerm : ∀ k j n : ℕ, Measurable (term k j n) := by
    intro k j n
    have hτmeas : Measurable (strictAscTime Sm k) := node_measurable_strictAscTime hmSm k
    have hA : MeasurableSet {ω' : Ω | strictAscTime Sm k ω' = (n : ℕ∞)} :=
      hτmeas (by trivial : MeasurableSet ({(n : ℕ∞)} : Set ℕ∞))
    have hC : MeasurableSet {ω' : Ω | ∀ i ∈ Finset.Icc 1 j, Sm (n + i) ω' - Sm n ω' ≤ 0} := by
      have hset : {ω' : Ω | ∀ i ∈ Finset.Icc 1 j, Sm (n + i) ω' - Sm n ω' ≤ 0} =
          ⋂ i ∈ Finset.Icc 1 j,
            (fun ω' => Sm (n + i) ω' - Sm n ω') ⁻¹' Set.Iic 0 := by
        ext ω'; simp
      rw [hset]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
        ((hmSm (n + i)).sub (hmSm n)) measurableSet_Iic
    have hD : MeasurableSet {ω' : Ω | X0m ω' + Sm (n + j) ω' ∈ B} :=
      (hmX0.add (hmSm (n + j))) hB
    exact ((measurable_const.indicator hA).mul (measurable_const.indicator hC)).mul
      (measurable_const.indicator hD)
  have hLHS : (occupationIntensity Xm P) B =
      ∫⁻ ω, ∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (Xm m ω) ∂P := by
    have h := (Kallenberg.lintegral_occupationIntensity (P := P) (X := Xm)
      (fun n => (hmXm n).aemeasurable)).1 (B.indicator (1 : ℝ → ℝ≥0∞))
      (measurable_const.indicator hB)
    have hE : (occupationIntensity Xm P) B =
        ∫⁻ x, B.indicator (1 : ℝ → ℝ≥0∞) x ∂(occupationIntensity Xm P) :=
      (lintegral_indicator_one hB).symm
    have hξB : ∀ ω, (∫⁻ x, B.indicator (1 : ℝ → ℝ≥0∞) x ∂(occupationMeasure Xm ω)) =
        (occupationMeasure Xm ω) B := fun ω => lintegral_indicator_one hB
    calc
      (occupationIntensity Xm P) B
          = ∫⁻ x, B.indicator (1 : ℝ → ℝ≥0∞) x ∂(occupationIntensity Xm P) := hE
      _ = ∫⁻ ω, ∫⁻ x, B.indicator (1 : ℝ → ℝ≥0∞) x ∂(occupationMeasure Xm ω) ∂P := h
      _ = ∫⁻ ω, (occupationMeasure Xm ω) B ∂P := by simp_rw [hξB]
      _ = ∫⁻ ω, ∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (Xm m ω) ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [occupationMeasure, Measure.sum_apply _ hB]
            refine tsum_congr fun n => ?_
            rw [Measure.dirac_apply' _ hB]
  have hfin_ae : ∀ᵐ ω ∂P, ∀ k : ℕ, strictAscTime Sm k ω < ⊤ := by
    refine ae_all_iff.2 fun k => ?_
    rw [ae_iff]
    have hmeas : MeasurableSet {ω | strictAscTime Sm k ω < ⊤} :=
      measurableSet_strictAscTime_lt_top hmSm k
    have hset : {ω | ¬ strictAscTime Sm k ω < ⊤} =
        {ω | strictAscTime Sm k ω < ⊤}ᶜ := by ext ω; simp
    rw [hset, measure_compl hmeas (measure_ne_top P _), hfin_k k, measure_univ, tsub_self]
  have hdecomp_ae : ∀ᵐ ω ∂P,
      (∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (Xm m ω)) = ∑' k, ∑' j, ∑' n, term k j n ω := by
    filter_upwards [hfin_ae] with ω hω
    have hτeq : ∀ k : ℕ, ladderTime (· < ·) (fun m => Xm m ω) k = strictAscTime Sm k ω := by
      intro k
      have h1 : ladderTime (· < ·) (fun m => Xm m ω) k =
          ladderTime (· < ·) (fun m => X0m ω + Sm m ω) k :=
        Kallenberg.Internal.RandomWalk.ladderTime_congr (r := (· < ·)) (r' := (· < ·))
          (x := fun m => Xm m ω) (x' := fun m => X0m ω + Sm m ω)
          (fun i j => by rw [hXm_decomp i ω, hXm_decomp j ω]) k
      rw [h1]
      exact node_strictAscTime_add_const Sm X0m k ω
    have hdec := node_tsum_ladder_decomp (x := fun m => Xm m ω)
      (fun k => by rw [hτeq k]; exact hω k) (B := B)
    refine hdec.trans ?_
    simp only [hτeq]
    refine tsum_congr fun k => tsum_congr fun j => tsum_congr fun n => ?_
    have hdiff : ∀ n' i : ℕ, Xm (n' + i) ω - Xm n' ω = Sm (n' + i) ω - Sm n' ω := by
      intro n' i
      rw [hXm_decomp (n' + i) ω, hXm_decomp n' ω]
      ring
    have hseteq : {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, Xm (n' + i) ω - Xm n' ω ≤ 0} =
        {n' : ℕ | ∀ i ∈ Finset.Icc 1 j, Sm (n' + i) ω - Sm n' ω ≤ 0} := by
      ext n'
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h i hi
      · have h2 := h i hi
        rwa [hdiff n' i] at h2
      · have h2 := h i hi
        rwa [hdiff n' i]
    rw [hseteq, hXm_decomp (n + j) ω]
    simp only [term]
    rw [node_indicator_apply_eq_preimage (g := fun ω' => X0m ω' + Sm (n + j) ω')]
    rw [node_indicator_ladder_nat_eq_omega Sm k n ω,
      node_indicator_cond_nat_eq_omega Sm j n ω]
    rfl
  have hInt1 : ∫⁻ ω, ∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (Xm m ω) ∂P =
      ∫⁻ ω, ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, term k j n ω ∂P :=
    lintegral_congr_ae hdecomp_ae
  have hInt2 : ∫⁻ ω, ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, term k j n ω ∂P =
      ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, ∫⁻ ω, term k j n ω ∂P := by
    have hmeas_n : ∀ k j : ℕ, Measurable (fun ω : Ω => ∑' n : ℕ, term k j n ω) :=
      fun k j => Measurable.tsum fun n => hmeasTerm k j n
    have hmeas_jn : ∀ k : ℕ, Measurable (fun ω : Ω => ∑' j : ℕ, ∑' n : ℕ, term k j n ω) :=
      fun k => Measurable.tsum fun j => hmeas_n k j
    rw [lintegral_tsum (fun k => (hmeas_jn k).aemeasurable)]
    refine tsum_congr fun k => ?_
    rw [lintegral_tsum (fun j => (hmeas_n k j).aemeasurable)]
    refine tsum_congr fun j => ?_
    rw [lintegral_tsum (fun n => (hmeasTerm k j n).aemeasurable)]
  have hstep2 : ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, ∫⁻ ω, term k j n ω ∂P =
      ∑' j : ℕ, ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappaJ P Sm j) := by
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun j => ?_
    have hinner : ∀ k n : ℕ, ∫⁻ ω, term k j n ω ∂P =
        ∫⁻ y, nodeNu P Sm X0m k n (nodeSub B y) ∂(nodeKappaJ P Sm j) := by
      intro k n
      simpa [term] using
        node_ladder_occupation_term hmSm hSm0 hSm_rw hmX0 hind k j n hB
    simp_rw [hinner]
    exact node_tsum_tsum_nodeNu_lintegral hmSm hmX0 hfin_k j hB
  have hInt3 : ∑' j : ℕ, ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappaJ P Sm j) =
      ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappa P Sm) := by
    rw [nodeKappa, lintegral_sum_measure]
  have hnodeKappa_ae : ∀ᵐ y ∂(nodeKappa P Sm), y ≤ 0 := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ≤ 0} = Set.Ioi (0 : ℝ) := by ext y; simp
    rw [hset]
    exact (nodeKappa_spec hmSm hSm0).1
  have hInt4 : ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappa P Sm) =
      ∫⁻ y, ((∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * volume B)
        ∂(nodeKappa P Sm) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hnodeKappa_ae] with y hy
    exact node_ladderIntensity_nodeSub_eq hY' hlamIio hνIio hlampos hYst hB hBnn hy
  have hInt5 : ∫⁻ y, ((∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * volume B)
        ∂(nodeKappa P Sm) =
      (∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * volume B * Eτ1 := by
    rw [lintegral_const, (nodeKappa_spec hmSm hSm0).2]
  have hA0 : ENNReal.ofReal (∫ x, x ∂μ) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hAf : ENNReal.ofReal (∫ x, x ∂μ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hE0 : Eτ1 ≠ 0 := ne_of_gt (by simpa [Eτ1] using hτpos)
  have hEtop : Eτ1 ≠ ⊤ := ne_of_lt (by simpa [Eτ1] using hτfin)
  have hcE : (∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * Eτ1 =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ := by
    have hmean : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
        ENNReal.ofReal (∫ x, x ∂μ) * Eτ1 := by
      simpa [Eτ1] using hlam_mean
    rw [hmean, ENNReal.mul_inv (Or.inl hA0) (Or.inl hAf), mul_assoc,
      ENNReal.inv_mul_cancel hE0 hEtop, mul_one]
  calc
    (occupationIntensity Xm P) B
        = ∫⁻ ω, ∑' m : ℕ, B.indicator (1 : ℝ → ℝ≥0∞) (Xm m ω) ∂P := hLHS
    _ = ∫⁻ ω, ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, term k j n ω ∂P := hInt1
    _ = ∑' k : ℕ, ∑' j : ℕ, ∑' n : ℕ, ∫⁻ ω, term k j n ω ∂P := hInt2
    _ = ∑' j : ℕ, ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappaJ P Sm j) :=
          hstep2
    _ = ∫⁻ y, (occupationIntensity Y' P) (nodeSub B y) ∂(nodeKappa P Sm) := hInt3
    _ = ∫⁻ y, ((∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * volume B)
          ∂(nodeKappa P Sm) := hInt4
    _ = (∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw)⁻¹ * volume B * Eτ1 := hInt5
    _ = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ * volume B := by
          rw [mul_assoc, mul_comm (volume B) Eτ1, ← mul_assoc, hcE]

/-- [kallenberg2021], Corollary 12.20: let `X` be a random walk in `ℝ` whose step law `μ` has mean
`m ∈ (0, ∞)`, and whose initial law is the delay law of 12.19 for the law of the first strict
ascending ladder height. Then its occupation measure is stationary on `[0, ∞)`, with intensity
`m⁻¹ λ`. The points in `(-∞, 0)` play no role. -/
public theorem isStationaryOnHalfLine_occupationMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : IsRandomWalkFrom X μ μ.ladderHeightLaw.equilibriumDelay P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    IsStationaryOnHalfLine (occupationMeasure X) P ∧
      (occupationIntensity X P).futureFrom 0 =
        (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • lebesgueNNReal := by
  refine ⟨isStationaryOnHalfLine_occupationMeasure_of_ladderDelay hX hint hpos, ?_⟩
  obtain ⟨Xm, Sm, X0m, hmXm, hmSm, hmX0, hXm, hSm_from, hSm0, hXm_decomp, hXm_eq, hind⟩ :=
    node_exists_measurable_walk_version hX
  letI nodeIsProbabilityMeasureμ : IsProbabilityMeasure μ :=
    hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  letI nodeIsProbabilityMeasureLam : IsProbabilityMeasure μ.ladderHeightLaw :=
    (ladderHeightLaw_spec hint hpos).1
  have hLawSm1 : HasLaw (Sm 1) μ P := by
    refine hSm_from.hasLaw_step.congr ?_
    filter_upwards with ω
    simp [hSm0 ω]
  have hSm_rw : IsRandomWalk Sm P := by
    refine (Kallenberg.Internal.Renewal.isRandomWalk_iff_isRandomWalkFrom_dirac
      (X := Sm) (P := P)).2 ?_
    simpa [hLawSm1.map_eq] using hSm_from
  have hfin_k : ∀ k : ℕ, P {ω | strictAscTime Sm k ω < ⊤} = 1 :=
    measure_strictAscTime_lt_top_eq_one hmSm hSm0 hSm_from
  have hApply : ∀ ⦃B : Set ℝ⦄, MeasurableSet B → B ⊆ Set.Ici 0 →
      (occupationIntensity Xm P) B = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ * volume B :=
    fun _ hB hBnn =>
      node_occupationIntensity_apply_of_mem_Ici hmXm hmSm hmX0 hXm hSm_rw hSm0 hXm_decomp
        hind hint hpos hfin_k hB hBnn
  have hXm_future : (occupationIntensity Xm P).futureFrom 0 =
      (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ • lebesgueNNReal := by
    apply Measure.ext
    intro D hD
    let B : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' D
    have hBmeas : MeasurableSet B :=
      (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hD
    have hBnn : B ⊆ Set.Ici 0 := by
      rintro _ ⟨x, -, rfl⟩
      exact x.coe_nonneg
    have hDimg : (fun x : ℝ≥0 => (x : ℝ) + 0) '' D = B := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simp⟩
    rw [(futureFrom_apply _ 0 hD).1, hDimg, hApply hBmeas hBnn]
    rw [Measure.smul_apply, smul_eq_mul]
    congr 1
    have hlebesgue : lebesgueNNReal D = volume B := by
      have hf : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Ici
      rw [lebesgueNNReal, hf.comap_apply]
    exact hlebesgue.symm
  have hXA : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  have hXm_ae : ∀ n, AEMeasurable (Xm n) P := fun n => (hmXm n).aemeasurable
  have hocc_ae : ∀ᵐ ω ∂P, (occupationMeasure X ω).futureFrom 0 =
      (occupationMeasure Xm ω).futureFrom 0 := by
    filter_upwards [hXm_eq] with ω hω
    have hocc : occupationMeasure X ω = occupationMeasure Xm ω := by
      simp only [occupationMeasure]
      congr 1
      funext n
      rw [hω n]
    rw [hocc]
  have hint_eq := node_intensity_futureFrom_eq_of_ae_eq hXA hXm_ae hocc_ae
  rw [hint_eq, hXm_future]

end Kallenberg.Internal.Renewal
