/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.Internal.Renewal.LadderLaws
public import Kallenberg.Internal.Renewal.Delay
public import Kallenberg.RandomWalk.LadderTimes
public import Kallenberg.RandomWalk.RecurrenceCriteria
public import Kallenberg.RandomWalk.Fluctuations

/-! # Auxiliary results: ladder height law

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalBasic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.haveILetI false

namespace Kallenberg.Internal.Renewal

/-! ### Measurability of the ladder time and the stopped value -/

/-- The partial sums of a sequence of reals are measurable. -/
private lemma measurable_partialSum (n : ℕ) :
    Measurable (fun v : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, v k) :=
  Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k

/-- The stopped value at a finite ladder time given as a natural number. -/
private lemma stoppedValue_eq_of_eq_coe {Ω : Type*} (u : ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ} {ω : Ω} {n : ℕ}
    (h : τ ω = (n : WithTop ℕ)) : stoppedValue u τ ω = u n ω := by
  simp only [stoppedValue, h]
  change u ((n : WithTop ℕ).untopD (Classical.arbitrary ℕ)) ω = u n ω
  rfl

/-- The stopped value at an infinite ladder time. -/
private lemma stoppedValue_eq_of_eq_top {Ω : Type*} (u : ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ} {ω : Ω}
    (h : τ ω = ⊤) : stoppedValue u τ ω = u (Classical.arbitrary ℕ) ω := by
  simp [stoppedValue, h]

/-- For a measurable process and a ladder time with measurable fibers, the stopped value is
measurable. -/
private lemma measurable_stoppedValue_of_fibers {Ω : Type*} {m : MeasurableSpace Ω}
    {u : ℕ → Ω → ℝ} {τ : Ω → WithTop ℕ} (hu : ∀ n, Measurable (u n))
    (hτ : ∀ n : ℕ, MeasurableSet {ω | τ ω = (n : WithTop ℕ)})
    (hτtop : MeasurableSet {ω | τ ω = ⊤}) :
    Measurable (stoppedValue u τ) := by
  intro B hB
  have hpre : (stoppedValue u τ) ⁻¹' B =
      ({ω | τ ω = ⊤} ∩ (u (Classical.arbitrary ℕ)) ⁻¹' B) ∪
        ⋃ n : ℕ, ({ω | τ ω = (n : WithTop ℕ)} ∩ (u n) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases ht : τ ω = ⊤
      · left
        refine ⟨ht, ?_⟩
        rwa [stoppedValue_eq_of_eq_top u ht] at h
      · right
        obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
        refine ⟨n, hn.symm, ?_⟩
        rwa [stoppedValue_eq_of_eq_coe u hn.symm] at h
    · rintro (⟨ht, h⟩ | ⟨n, hn, h⟩)
      · rw [stoppedValue_eq_of_eq_top u ht]
        exact h
      · rw [stoppedValue_eq_of_eq_coe u hn]
        exact h
  rw [hpre]
  exact (hτtop.inter (hu _ hB)).union (MeasurableSet.iUnion fun n ↦ (hτ n).inter (hu n hB))

/-- On the path space of increments, the first strict ascending ladder time is measurable. -/
private lemma measurable_stoppedValue_partialSum :
    Measurable (stoppedValue (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k)
      (strictAscTime (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k) 1)) := by
  have hu : ∀ n, Measurable (fun v : ℕ → ℝ ↦ ∑ k ∈ Finset.range n, v k) := measurable_partialSum
  let u : ℕ → (ℕ → ℝ) → ℝ := fun n v ↦ ∑ k ∈ Finset.range n, v k
  let τ : (ℕ → ℝ) → WithTop ℕ := fun v ↦ strictAscTime u 1 v
  change Measurable (stoppedValue u τ)
  refine measurable_stoppedValue_of_fibers (u := u) (τ := τ) hu ?_ ?_
  · intro n
    change MeasurableSet {v : ℕ → ℝ | strictAscTime u 1 v = (n : WithTop ℕ)}
    exact measurableSet_ladderTime_one_eq measurableSet_lt' hu n
  · have heq : {v : ℕ → ℝ | τ v = ⊤} = {v : ℕ → ℝ | strictAscTime u 1 v < ⊤}ᶜ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, τ, lt_top_iff_ne_top]
      exact not_not.symm
    rw [heq]
    exact (measurableSet_ladderTime_one_lt_top measurableSet_lt' hu).compl

/-- On a process measurable only up to null sets, the event that the first strict ascending ladder
time is finite is null measurable. -/
private lemma nullMeasurableSet_strictAscTime_one_lt_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ n, AEMeasurable (u n) P) :
    NullMeasurableSet {ω | strictAscTime u 1 ω < ⊤} P := by
  let v : ℕ → Ω → ℝ := fun n ↦ (hu n).mk (u n)
  have hv : ∀ n, Measurable (v n) := fun n ↦ (hu n).measurable_mk
  have hueq : ∀ᵐ ω ∂P, ∀ n, u n ω = v n ω := ae_all_iff.mpr fun n ↦ (hu n).ae_eq_mk
  have hmeas : MeasurableSet {ω | strictAscTime v 1 ω < ⊤} :=
    measurableSet_ladderTime_one_lt_top measurableSet_lt' hv
  have hset_eq : {ω | strictAscTime u 1 ω < ⊤} =ᵐ[P] {ω | strictAscTime v 1 ω < ⊤} := by
    filter_upwards [hueq] with ω hω
    have hstrict : strictAscTime u 1 ω = strictAscTime v 1 ω := by
      simp only [strictAscTime]
      congr 1
      funext n
      exact hω n
    rw [hstrict]
  exact hmeas.nullMeasurableSet.congr hset_eq.symm

/-- On a process measurable only up to null sets, the value at the first strict ascending ladder
time, with the value at an infinite time replaced by the value at time `0`, is almost everywhere
measurable. -/
private lemma aemeasurable_toNat_ladderTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {u : ℕ → Ω → ℝ} (hu : ∀ n, AEMeasurable (u n) P) :
    AEMeasurable (fun ω ↦ u (strictAscTime u 1 ω).toNat ω) P := by
  let v : ℕ → Ω → ℝ := fun n ↦ (hu n).mk (u n)
  have hv : ∀ n, Measurable (v n) := fun n ↦ (hu n).measurable_mk
  have hmeas : Measurable (fun ω ↦ v (strictAscTime v 1 ω).toNat ω) :=
    measurable_apply_toNat_ladderTime_one measurableSet_lt' hv
  have hueq : ∀ᵐ ω ∂P, ∀ n, u n ω = v n ω := ae_all_iff.mpr fun n ↦ (hu n).ae_eq_mk
  have hae : (fun ω ↦ u (strictAscTime u 1 ω).toNat ω) =ᵐ[P]
      fun ω ↦ v (strictAscTime v 1 ω).toNat ω := by
    filter_upwards [hueq] with ω hω
    have hstrict : strictAscTime u 1 ω = strictAscTime v 1 ω := by
      simp only [strictAscTime]
      congr 1
      funext n
      exact hω n
    rw [hstrict]
    exact hω _
  exact hmeas.aemeasurable.congr hae.symm

/-- If some term at a positive index is strictly above the initial term, the first strict ascending
ladder time is finite. -/
private lemma ladderTime_one_lt_top_of_lt {x : ℕ → ℝ} {k : ℕ} (hk : 0 < k) (hxk : x 0 < x k) :
    ladderTime (· < ·) x 1 < ⊤ := by
  have hle : ladderTime (· < ·) x 1 ≤ (k : ℕ∞) := by
    by_contra hlt
    have hklt : (k : ℕ∞) < ladderTime (· < ·) x 1 := lt_of_not_ge hlt
    have hk_nat : k < ladderTime (· < ·) x 1 := by
      exact_mod_cast hklt
    have h := (Kallenberg.Internal.RandomWalk.lt_ladderTime_one_iff (· < ·) x k).1 hk_nat
    exact h k hk le_rfl hxk
  exact hle.trans_lt (WithTop.coe_lt_top k)

/-! ### Checks of `Measure.ladderHeightLaw` -/

/-- Check of `Measure.ladderHeightLaw`: it is the law of the first strict ascending ladder height of
any walk with step law `μ`, on the event where the ladder time is finite. -/
theorem ladderHeightLaw_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) :
    μ.ladderHeightLaw = (P.restrict {ω | strictAscTime (fun n ω ↦ X n ω - X 0 ω) 1 ω < ⊤}).map
      (stoppedValue (fun n ω ↦ X n ω - X 0 ω) (strictAscTime (fun n ω ↦ X n ω - X 0 ω) 1)) := by
  obtain ⟨-, ξ, hξi, hξlaw, -, hsum⟩ :=
    (isRandomWalkFrom_iff_exists_iid_sum (Ω := Ω) (P := P) (X := X) (μ := μ) (ν := ν)).1 hX
  let ξpath : Ω → (ℕ → ℝ) := fun ω k ↦ ξ k ω
  let u : ℕ → (ℕ → ℝ) → ℝ := fun n v ↦ ∑ k ∈ Finset.range n, v k
  let M : (ℕ → ℝ) → ℕ∞ := fun v ↦ strictAscTime u 1 v
  let A : Set (ℕ → ℝ) := {v | M v < ⊤}
  let g0 : (ℕ → ℝ) → ℝ := stoppedValue u (strictAscTime u 1)
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  let B : Set Ω := {ω | strictAscTime Y 1 ω < ⊤}
  let gY : Ω → ℝ := stoppedValue Y (strictAscTime Y 1)
  change μ.ladderHeightLaw = (P.restrict B).map gY
  have hξ_ae : AEMeasurable ξpath P :=
    aemeasurable_pi_iff.2 fun n ↦ (hξlaw n).aemeasurable
  have hmapξ : P.map ξpath = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
    have h := hξi.map_fun_eq_infinitePi_map₀ hξ_ae
    have hfun : (fun n : ℕ ↦ P.map (ξ n)) = fun _ : ℕ ↦ μ :=
      funext fun n ↦ (hξlaw n).map_eq
    rwa [hfun] at h
  have hY_eq : ∀ᵐ ω ∂P, ∀ n, Y n ω = u n (ξpath ω) := by
    filter_upwards [hsum] with ω hω n
    simp only [Y, u, ξpath]
    rw [hω n]
    abel
  have hM_eq : ∀ᵐ ω ∂P, strictAscTime Y 1 ω = strictAscTime u 1 (ξpath ω) := by
    filter_upwards [hY_eq] with ω hω
    simp only [strictAscTime]
    congr 1
    funext n
    exact hω n
  have hgY_eq : ∀ᵐ ω ∂P, gY ω = g0 (ξpath ω) := by
    filter_upwards [hY_eq, hM_eq] with ω hω hM
    simp only [gY, g0, stoppedValue, hM]
    exact hω _
  have hB_eq : B =ᵐ[P] ξpath ⁻¹' A := by
    filter_upwards [hM_eq] with ω hω
    simp only [B, A, M, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [hω]
  have hA_meas : MeasurableSet A := by
    change MeasurableSet {v : ℕ → ℝ | strictAscTime u 1 v < ⊤}
    exact measurableSet_ladderTime_one_lt_top measurableSet_lt' measurable_partialSum
  have hg0_meas : Measurable g0 := by
    change Measurable (stoppedValue (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k)
      (strictAscTime (fun n (v : ℕ → ℝ) ↦ ∑ k ∈ Finset.range n, v k) 1))
    exact measurable_stoppedValue_partialSum
  rw [Measure.restrict_congr_set hB_eq]
  rw [Measure.map_congr (ae_mono Measure.restrict_le_self hgY_eq)]
  have hξ_ae_restrict : AEMeasurable ξpath (P.restrict (ξpath ⁻¹' A)) :=
    hξ_ae.mono_measure Measure.restrict_le_self
  have hinv : (Measure.infinitePi fun _ : ℕ ↦ μ).restrict A =
      (P.restrict (ξpath ⁻¹' A)).map ξpath := by
    rw [← hmapξ]
    exact Measure.restrict_map_of_aemeasurable hξ_ae hA_meas
  have hcomp : (P.restrict (ξpath ⁻¹' A)).map (fun ω ↦ g0 (ξpath ω)) =
      ((P.restrict (ξpath ⁻¹' A)).map ξpath).map g0 :=
    (AEMeasurable.map_map_of_aemeasurable hg0_meas.aemeasurable hξ_ae_restrict).symm
  rw [hcomp, ← hinv]
  rfl

/-- Check of `Measure.ladderHeightLaw`: for a walk started at `0` with step law `μ`, it is the law
of the heights in the joint law `χ⁺` of the first strict ascending ladder time and height, see
12.16. -/
theorem ladderHeightLaw_eq_map_snd_strictAscLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ : Measure ℝ} (hX : IsRandomWalk X P) (hlaw : HasLaw (X 1) μ P) :
    μ.ladderHeightLaw = (strictAscLaw X P).map Prod.snd := by
  have hXfrom : IsRandomWalkFrom X μ (Measure.dirac 0) P := by
    have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := X) (P := P)).1 hX
    rwa [hlaw.map_eq] at h
  rw [ladderHeightLaw_eq hXfrom]
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  let T : Set Ω := {ω | strictAscTime X 1 ω < ⊤}
  let gY : Ω → ℝ := stoppedValue Y (strictAscTime Y 1)
  let gX : Ω → ℝ := fun ω ↦ X (strictAscTime X 1 ω).toNat ω
  change (P.restrict {ω | strictAscTime Y 1 ω < ⊤}).map gY = (strictAscLaw X P).map Prod.snd
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := hX.zero_ae
  have hY_eq : ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω := by
    filter_upwards [hX0] with ω h0 n
    simp [Y, h0]
  have hM_eq : ∀ᵐ ω ∂P, strictAscTime Y 1 ω = strictAscTime X 1 ω := by
    filter_upwards [hY_eq] with ω hω
    simp only [strictAscTime]
    congr 1
    funext n
    exact hω n
  have hB_eq : {ω | strictAscTime Y 1 ω < ⊤} =ᵐ[P] T := by
    filter_upwards [hM_eq] with ω hω
    rw [hω]
    dsimp [T]
  have hX_ae : ∀ n, AEMeasurable (X n) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  have hT_null : NullMeasurableSet T P := nullMeasurableSet_strictAscTime_one_lt_top hX_ae
  have hgX_ae : AEMeasurable gX P := aemeasurable_toNat_ladderTime hX_ae
  have hgY_eq : gY =ᵐ[P.restrict T] gX := by
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ hT_null]
    filter_upwards [hY_eq, hM_eq] with ω hω hM hT
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
    have hM' : strictAscTime Y 1 ω = (n : WithTop ℕ) := by
      rw [hM]
      exact hn.symm
    have hX'' : strictAscTime X 1 ω = (n : ℕ∞) := hn.symm
    have hgY_n : gY ω = Y n ω := stoppedValue_eq_of_eq_coe Y hM'
    have hgX_n : gX ω = X n ω := by
      simp [gX, hX'', ENat.toNat_natCast]
    rw [hgY_n, hgX_n, hω n]
  have hleft : (P.restrict T).map gX = (strictAscLaw X P).map Prod.snd := by
    ext B hB
    rw [Measure.map_apply_of_aemeasurable (hgX_ae.mono_measure Measure.restrict_le_self) hB]
    rw [Measure.restrict_apply₀' hT_null]
    rw [Measure.map_apply measurable_snd hB]
    have hpre : (Prod.snd : ℕ × ℝ → ℝ) ⁻¹' B = Set.univ ×ˢ B := by
      ext p
      simp
    rw [hpre, strictAscLaw]
    rw [ladderLaw_apply measurableSet_lt' hX_ae (MeasurableSet.univ.prod hB)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      true_and, T, gX]
    exact and_comm
  rw [Measure.restrict_congr_set hB_eq, Measure.map_congr hgY_eq]
  exact hleft

/-- Check of `Measure.ladderHeightLaw`: for a step law `μ` with mean in `(0, ∞)`, the first strict
ascending ladder height is almost surely finite and positive, with a finite mean. Its equilibrium
delay law is then a law on `[0, ∞)`. -/
theorem ladderHeightLaw_spec {μ : Measure ℝ} [IsProbabilityMeasure μ] (hint : Integrable (fun x : ℝ ↦ x) μ)
    (hpos : 0 < ∫ x, x ∂μ) :
    IsProbabilityMeasure μ.ladderHeightLaw ∧ μ.ladderHeightLaw (Set.Iic 0) = 0 ∧
      0 < ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw ∧ ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw < ∞ ∧
      IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay ∧
      μ.ladderHeightLaw.equilibriumDelay (Set.Iio 0) = 0 := by
  obtain ⟨Ω, m, P, X, hP, hX, hlaw⟩ := Kallenberg.exists_isRandomWalk_hasLaw μ
  haveI : IsProbabilityMeasure P := hP
  let T : Set Ω := {ω | strictAscTime X 1 ω < ⊤}
  let gStopped : Ω → ℝ := stoppedValue X (strictAscTime X 1)
  let gX : Ω → ℝ := fun ω ↦ X (strictAscTime X 1 ω).toNat ω
  have hX_ae : ∀ n, AEMeasurable (X n) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  have hint_X : Integrable (X 1) P := by
    simpa using hlaw.integrable hint
  have hpos_X : 0 < ∫ ω, X 1 ω ∂P := by
    rw [hlaw.integral_eq]
    exact hpos
  have hpos_lt : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P :=
    (Kallenberg.Internal.RandomWalk.lintegral_neg_lt_lintegral_pos_iff (hX_ae 1)).2 (Or.inl ⟨hint_X, hpos_X⟩)
  have hneg_fin : ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∞ := by
    simpa using hint_X.neg.lintegral_lt_top
  obtain ⟨hae_top, hτ_int, hH_eq⟩ :=
    Kallenberg.ae_tendsto_atTop_and_lintegral_ladderHeight hX hneg_fin hpos_lt
  have hae_lt_top : ∀ᵐ ω ∂P, strictAscTime X 1 ω < ⊤ := by
    filter_upwards [hae_top, hX.zero_ae] with ω htop h0
    have hgt : ∀ᶠ n in atTop, (0 : ℝ) < X n ω := htop.eventually (eventually_gt_atTop 0)
    obtain ⟨n, hn⟩ := hgt.exists
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · rw [h0] at hn
      linarith
    · refine ladderTime_one_lt_top_of_lt hnpos ?_
      rw [h0]
      exact hn
  have hprob : P T = 1 := by
    change P {ω | strictAscTime X 1 ω < ⊤} = 1
    exact (mem_ae_iff_prob_eq_one₀ (nullMeasurableSet_strictAscTime_one_lt_top hX_ae)).1 hae_lt_top
  have hstrict_univ : strictAscLaw X P Set.univ = 1 := by
    rw [strictAscLaw, ladderLaw_univ measurableSet_lt' hX_ae]
    exact hprob
  have hprob_lh : IsProbabilityMeasure μ.ladderHeightLaw := by
    rw [ladderHeightLaw_eq_map_snd_strictAscLaw hX hlaw]
    refine ⟨?_⟩
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ]
    exact hstrict_univ
  have hIic_zero : μ.ladderHeightLaw (Set.Iic 0) = 0 := by
    rw [ladderHeightLaw_eq_map_snd_strictAscLaw hX hlaw]
    rw [Measure.map_apply measurable_snd measurableSet_Iic]
    have hpre : (Prod.snd : ℕ × ℝ → ℝ) ⁻¹' Set.Iic 0 = Set.univ ×ˢ Set.Iic (0 : ℝ) := by
      ext p
      simp
    rw [hpre, strictAscLaw, ladderLaw_apply measurableSet_lt' hX_ae (MeasurableSet.univ.prod measurableSet_Iic)]
    have hset : {ω | strictAscTime X 1 ω < ⊤ ∧
        ((strictAscTime X 1 ω).toNat, X (strictAscTime X 1 ω).toNat ω) ∈
          Set.univ ×ˢ Set.Iic (0 : ℝ)} =
        {ω | strictAscTime X 1 ω < ⊤ ∧ X (strictAscTime X 1 ω).toNat ω ≤ 0} := by
      ext ω
      simp
    rw [hset]
    have hnull : P {ω | X 0 ω ≠ 0} = 0 := by
      simpa using (MeasureTheory.ae_iff.mp hX.zero_ae)
    refine measure_mono_null ?_ hnull
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    obtain ⟨hT, hle⟩ := hω
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hT.ne
    have hτ : strictAscTime X 1 ω = (n : ℕ∞) := hn.symm
    have hlt : X 0 ω < X n ω :=
      ((Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k ↦ X k ω) n).1 hτ).2.1
    have htoNat : (strictAscTime X 1 ω).toNat = n := by
      rw [hτ]
      simp
    rw [htoNat] at hle
    have hX0lt : X 0 ω < 0 := lt_of_lt_of_le hlt hle
    exact ne_of_lt hX0lt
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X n ω - X 0 ω
  let B : Set Ω := {ω | strictAscTime Y 1 ω < ⊤}
  let gY : Ω → ℝ := stoppedValue Y (strictAscTime Y 1)
  have hXfrom : IsRandomWalkFrom X μ (Measure.dirac 0) P := by
    have h := (isRandomWalk_iff_isRandomWalkFrom_dirac (X := X) (P := P)).1 hX
    rwa [hlaw.map_eq] at h
  have hY_eq : ∀ᵐ ω ∂P, ∀ n, Y n ω = X n ω := by
    filter_upwards [hX.zero_ae] with ω h0 n
    simp [Y, h0]
  have hM_eq : ∀ᵐ ω ∂P, strictAscTime Y 1 ω = strictAscTime X 1 ω := by
    filter_upwards [hY_eq] with ω hω
    simp only [strictAscTime]
    congr 1
    funext n
    exact hω n
  have hB_eq : B =ᵐ[P] T := by
    filter_upwards [hM_eq] with ω hω
    simp only [B, T, Set.mem_ofPred_eq]
    rw [hω]
  have hg_eq : gY =ᵐ[P] gStopped := by
    filter_upwards [hY_eq, hM_eq] with ω hω hM
    by_cases ht : strictAscTime X 1 ω = ⊤
    · have htY : strictAscTime Y 1 ω = ⊤ := by rw [hM, ht]
      have hgYn : gY ω = Y (Classical.arbitrary ℕ) ω := stoppedValue_eq_of_eq_top Y htY
      have hgXn : gStopped ω = X (Classical.arbitrary ℕ) ω := stoppedValue_eq_of_eq_top X ht
      rw [hgYn, hgXn, hω _]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
      have hXcoec : strictAscTime X 1 ω = (n : WithTop ℕ) := hn.symm
      have hYcoec : strictAscTime Y 1 ω = (n : WithTop ℕ) := by
        rw [hM, hXcoec]
      have hgYn : gY ω = Y n ω := stoppedValue_eq_of_eq_coe Y hYcoec
      have hgXn : gStopped ω = X n ω := stoppedValue_eq_of_eq_coe X hXcoec
      rw [hgYn, hgXn, hω n]
  have hLH_map : μ.ladderHeightLaw = (P.restrict T).map gStopped := by
    rw [ladderHeightLaw_eq hXfrom]
    change (P.restrict B).map gY = (P.restrict T).map gStopped
    rw [Measure.restrict_congr_set hB_eq]
    exact Measure.map_congr (ae_mono Measure.restrict_le_self hg_eq)
  have hgX_ae : AEMeasurable gX P := aemeasurable_toNat_ladderTime hX_ae
  have hstopped_toNat : ∀ᵐ ω ∂P, gStopped ω = gX ω := by
    filter_upwards [hae_lt_top] with ω hlt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hlt.ne
    have hcoec : strictAscTime X 1 ω = (n : WithTop ℕ) := hn.symm
    have hτnat : (strictAscTime X 1 ω).toNat = n := by
      rw [hn.symm]
      simp
    have hg_stop : gStopped ω = X n ω := stoppedValue_eq_of_eq_coe X hcoec
    have hg_X : gX ω = X n ω := by
      simp [gX, hτnat]
    rw [hg_stop, hg_X]
  have hgStopped_ae : AEMeasurable gStopped P := by
    refine hgX_ae.congr ?_
    filter_upwards [hstopped_toNat] with ω hω
    exact hω.symm
  have hlin : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
      ∫⁻ ω, ENNReal.ofReal (stoppedValue X (strictAscTime X 1) ω) ∂P := by
    rw [hLH_map]
    have h1 : ∫⁻ x, ENNReal.ofReal x ∂((P.restrict T).map gStopped) =
        ∫⁻ ω, ENNReal.ofReal (gStopped ω) ∂(P.restrict T) := by
      refine lintegral_map' ?_ (hgStopped_ae.mono_measure Measure.restrict_le_self)
      exact (ENNReal.measurable_ofReal.comp measurable_id).aemeasurable
    rw [h1]
    rw [show (P.restrict T) = P from Measure.restrict_eq_self_of_ae_mem hae_lt_top]
  have hlin_eq : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw =
      (∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P) *
        (∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P) :=
    hlin.trans hH_eq
  have hA_pos : 0 < ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P := by
    have hge : (1 : ℝ≥0∞) ≤ ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P := by
      calc (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂P := by simp
        _ ≤ _ := lintegral_mono fun ω => by
          have h3 : ((0 : ℕ) : ℕ∞) < strictAscTime X 1 ω :=
            (Kallenberg.Internal.RandomWalk.lt_ladderTime_one_iff (· < ·) (fun k => X k ω) 0).2
              fun k hk hk0 => by omega
          have h4 : (1 : ℕ∞) ≤ strictAscTime X 1 ω := Order.one_le_iff_ne_zero.2 h3.ne'
          rw [← ENat.toENNReal_one]
          exact ENat.toENNReal_le.2 h4
    exact lt_of_lt_of_le zero_lt_one hge
  have hB_lt_top : ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P < ∞ := hint_X.lintegral_lt_top
  have hD_pos : 0 < ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P :=
    tsub_pos_iff_lt.mpr hpos_lt
  have hD_lt_top : ∫⁻ ω, ENNReal.ofReal (X 1 ω) ∂P - ∫⁻ ω, ENNReal.ofReal (-X 1 ω) ∂P < ∞ :=
    lt_of_le_of_lt tsub_le_self hB_lt_top
  have hpos_lh : 0 < ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw := by
    rw [hlin_eq]
    exact ENNReal.mul_pos (ne_of_gt hA_pos) (ne_of_gt hD_pos)
  have hfin_lh : ∫⁻ x, ENNReal.ofReal x ∂μ.ladderHeightLaw < ∞ := by
    rw [hlin_eq]
    exact ENNReal.mul_lt_top hτ_int hD_lt_top
  have hIio_zero : μ.ladderHeightLaw (Set.Iio 0) = 0 :=
    measure_mono_null (fun x hx => le_of_lt hx) hIic_zero
  haveI : IsProbabilityMeasure μ.ladderHeightLaw := hprob_lh
  obtain ⟨hDelayProb, hDelayIio, -⟩ := equilibriumDelay_spec hIio_zero hpos_lh hfin_lh
  exact ⟨hprob_lh, hIic_zero, hpos_lh, hfin_lh, hDelayProb, hDelayIio⟩

end Kallenberg.Internal.Renewal
