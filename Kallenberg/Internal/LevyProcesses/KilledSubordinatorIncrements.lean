/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Internal.Feller.LevyProcess

/-! # The conditional laws of the increments of an extended subordinator

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`.

* `measure_inter_sub_mem_of_isExtendedSubordinator`: for an extended subordinator `X` and an event
  `A` in the induced σ-field at `s`, the events `{X_s < ∞} ∩ {X_{s+t} - X_s ∈ B}` and `{X_t ∈ B}`
  factor through `{X_s < ∞}`.
* `condExp_indicator_sub_eq_of_isExtendedSubordinator`: [kallenberg2021], Lemma 16.13, direct
  implication. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

section KilledSubordinator

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- For a subordinator killed at `ζ`, at each fixed time the extended process is `ofReal (Y t)`
before the killing time and `∞` after it, almost surely. -/
private lemma ae_X_eq_ite_of_isKilledSubordinator {X : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ}
    {ζ ζ' : Ω → ℝ≥0∞} {q : ℝ≥0} (hk : IsKilledSubordinator X Y ζ q P) (hζ' : ζ =ᵐ[P] ζ')
    {Y' : ℝ≥0 → Ω → ℝ} (hY' : ∀ r, Y r =ᵐ[P] Y' r) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, X r ω = if (r : ℝ≥0∞) < ζ' ω then ENNReal.ofReal (Y' r ω) else ∞ := by
  filter_upwards [hk.ae_eq, hζ', hY' r] with ω hX hζω hYω
  by_cases hr : (r : ℝ≥0∞) < ζ' ω
  · simp only [hr, ↓reduceIte]
    have hr' : (r : ℝ≥0∞) < ζ ω := by rwa [hζω]
    rw [(hX r).1 hr', hYω]
  · simp only [hr, ↓reduceIte]
    have hr' : ζ ω ≤ r := by rw [hζω]; exact not_lt.mp hr
    exact (hX r).2 hr'

/-- For a subordinator killed at `ζ`, at each fixed time finiteness of the extended process is
equivalent to not having been killed yet, almost surely. -/
private lemma ae_X_lt_top_iff_lt_of_isKilledSubordinator {X : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ}
    {ζ ζ' : Ω → ℝ≥0∞} {q : ℝ≥0} (hk : IsKilledSubordinator X Y ζ q P) (hζ' : ζ =ᵐ[P] ζ')
    {Y' : ℝ≥0 → Ω → ℝ} (hY' : ∀ r, Y r =ᵐ[P] Y' r) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, (X r ω < ∞ ↔ (r : ℝ≥0∞) < ζ' ω) := by
  filter_upwards [ae_X_eq_ite_of_isKilledSubordinator hk hζ' hY' r] with ω hω
  rw [hω]
  split_ifs with h
  · exact iff_of_true ENNReal.ofReal_lt_top h
  · refine iff_of_false ?_ h
    simp

/-- The law of the killed process at time `t` against a measurable set `B`: on `{t < ζ}` it is the
law of `ofReal (Y t)`, and on `{ζ ≤ t}` it is the point mass at `∞`. -/
private lemma measure_X_mem_of_isKilledSubordinator {X : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ}
    {ζ ζ' : Ω → ℝ≥0∞} {q : ℝ≥0} (hk : IsKilledSubordinator X Y ζ q P) (hζ' : ζ =ᵐ[P] ζ')
    (hζ'm : Measurable ζ') {Y' : ℝ≥0 → Ω → ℝ} (hY'm : ∀ r, Measurable (Y' r))
    (hY' : ∀ r, Y r =ᵐ[P] Y' r) {t : ℝ≥0} {B : Set ℝ≥0∞} (hB : MeasurableSet B)
    (hindep : IndepFun ζ' (fun ω ↦ ENNReal.ofReal (Y' t ω)) P) :
    P {ω | X t ω ∈ B} =
      P {ω | ENNReal.ofReal (Y' t ω) ∈ B} * P {ω | (t : ℝ≥0∞) < ζ' ω} +
        (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∞ * P {ω | ζ' ω ≤ (t : ℝ≥0∞)} := by
  classical
  let Yt : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Y' t ω)
  have hYtm : Measurable Yt := ENNReal.measurable_ofReal.comp (hY'm t)
  let Z : Set Ω := {ω | (t : ℝ≥0∞) < ζ' ω}
  let Zc : Set Ω := {ω | ζ' ω ≤ (t : ℝ≥0∞)}
  let ZB : Set Ω := {ω | Yt ω ∈ B}
  let Ztop : Set Ω := {ω | (∞ : ℝ≥0∞) ∈ B}
  have hZm : MeasurableSet Z := measurableSet_lt measurable_const hζ'm
  have hZcm : MeasurableSet Zc := hζ'm measurableSet_Iic
  have hZBm : MeasurableSet ZB := hYtm hB
  have hZtopm : MeasurableSet Ztop := by
    by_cases h : (∞ : ℝ≥0∞) ∈ B
    · simp [Ztop, h]
    · simp [Ztop, h]
  have hset : {ω | X t ω ∈ B} =ᵐ[P] (Z ∩ ZB) ∪ (Zc ∩ Ztop) := by
    filter_upwards [ae_X_eq_ite_of_isKilledSubordinator hk hζ' hY' t] with ω hω
    by_cases ht : (t : ℝ≥0∞) < ζ' ω
    · have hX : X t ω = ENNReal.ofReal (Y' t ω) := by simpa [ht] using hω
      simp [Z, Zc, ZB, Ztop, ht, hX, Yt]
    · have hX : X t ω = ∞ := by simpa [ht] using hω
      have hle : ζ' ω ≤ (t : ℝ≥0∞) := le_of_not_gt ht
      simp [Z, Zc, ZB, Ztop, ht, hle, hX]
  have hdisj : Disjoint (Z ∩ ZB) (Zc ∩ Ztop) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    rw [Set.mem_inter_iff] at h1 h2
    have hlt : (t : ℝ≥0∞) < ζ' ω := by simpa [Z] using h1.1
    have hle : ζ' ω ≤ (t : ℝ≥0∞) := by simpa [Zc] using h2.1
    exact not_lt_of_ge hle hlt
  have h1 : P (Z ∩ ZB) = P ZB * P Z := by
    have heq : Z ∩ ZB = ζ' ⁻¹' Set.Ioi (t : ℝ≥0∞) ∩ Yt ⁻¹' B := by
      ext ω
      simp [Z, ZB]
    rw [heq]
    have h := hindep.measure_inter_preimage_eq_mul (s := Set.Ioi (t : ℝ≥0∞)) (t := B)
      measurableSet_Ioi hB
    rw [h, mul_comm]
    congr 1
  have h2 : P (Zc ∩ Ztop) = (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∞ * P Zc := by
    by_cases h : (∞ : ℝ≥0∞) ∈ B
    · simp [Ztop, Zc, h, one_mul]
    · simp [Ztop, h]
  rw [measure_congr hset, measure_union hdisj (hZcm.inter hZtopm), h1, h2]
/-- For a killed subordinator, the law of `X_{s+t} - X_s` conditional on a cylinder event of the
past factored through `{X_s < ∞}` is the unconditional law of `X_t`. -/
private theorem measure_cylinder_inter_sub_mem_of_isKilledSubordinator [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ≥0∞} {Y : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {q : ℝ≥0}
    (hk : IsKilledSubordinator X Y ζ q P) {s t : ℝ≥0} {B : Set ℝ≥0∞} (hB : MeasurableSet B)
    {n : ℕ} {u : Fin n → ℝ≥0} (hu : ∀ i, u i ≤ s) {C : Fin n → Set ℝ≥0∞}
    (hC : ∀ i, MeasurableSet (C i)) :
    P ((⋂ i, X (u i) ⁻¹' C i) ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
      P ((⋂ i, X (u i) ⁻¹' C i) ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B} := by
  classical
  have hlevy : IsLevyProcess Y P := hk.isSubordinator.toIsLevyProcess
  have hYaem : ∀ r, AEMeasurable (Y r) P :=
    (Kallenberg.Internal.Feller.IsLevyProcess_isProbabilityMeasure_and_aemeasurable hlevy).2
  let Y' : ℝ≥0 → Ω → ℝ := fun r ↦ (hYaem r).mk (Y r)
  have hY'm : ∀ r, Measurable (Y' r) := fun r ↦ (hYaem r).measurable_mk
  have hY'ae : ∀ r, Y r =ᵐ[P] Y' r := fun r ↦ (hYaem r).ae_eq_mk
  have hY'zero : ∀ᵐ ω ∂P, Y' 0 ω = 0 := by
    filter_upwards [hY'ae 0, hk.isSubordinator.zero] with ω h1 h2
    exact h1.symm.trans h2
  have hY'indep : HasIndepIncrements Y' P := by
    intro k τ hτ
    refine (iIndepFun_congr ?_).mp (hk.isSubordinator.hasIndepIncrements k τ hτ)
    intro i
    filter_upwards [hY'ae (τ i.succ), hY'ae (τ i.castSucc)] with ω h1 h2
    rw [← h1, ← h2]
  have hDstat : IdentDistrib (fun ω ↦ Y' (s + t) ω - Y' s ω) (Y' t) P P := by
    have hstat : IdentDistrib (fun ω ↦ Y (s + t) ω - Y s ω)
        (fun ω ↦ Y (0 + t) ω - Y 0 ω) P P := hk.isSubordinator.hasStationaryIncrements s 0 t
    have hleft : IdentDistrib (fun ω ↦ Y' (s + t) ω - Y' s ω)
        (fun ω ↦ Y (s + t) ω - Y s ω) P P := by
      refine IdentDistrib.of_ae_eq ((hY'm (s + t)).sub (hY'm s)).aemeasurable ?_
      filter_upwards [hY'ae (s + t), hY'ae s] with ω h1 h2
      rw [← h1, ← h2]
    have hright : IdentDistrib (fun ω ↦ Y (0 + t) ω - Y 0 ω) (Y' t) P P := by
      refine IdentDistrib.of_ae_eq hstat.aemeasurable_snd ?_
      filter_upwards [hk.isSubordinator.zero, hY'ae t] with ω h0 ht
      simp [h0, ht]
    exact hleft.trans (hstat.trans hright)
  have hY'FI : HasIndepFutureIncrements Y' (Filtration.induced Y' hY'm) P :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements hY'm hY'zero hY'indep
  let ζ' : Ω → ℝ≥0∞ := hk.aemeasurable.mk ζ
  have hζ'm : Measurable ζ' := hk.aemeasurable.measurable_mk
  have hζ'ae : ζ =ᵐ[P] ζ' := hk.aemeasurable.ae_eq_mk
  have hζ'measure : ∀ r : ℝ≥0, P {ω | (r : ℝ≥0∞) < ζ' ω} =
      ENNReal.ofReal (Real.exp (-(q * r))) := by
    intro r
    rw [← hk.measure_lt r]
    apply measure_congr
    filter_upwards [hζ'ae] with ω hζω
    simp [hζω]
  let D : Ω → ℝ := fun ω ↦ Y' (s + t) ω - Y' s ω
  let Dtop : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (D ω)
  let past : Ω → Fin n → ℝ≥0∞ := fun ω i ↦ ENNReal.ofReal (Y' (u i) ω)
  have hD_meas : Measurable D := (hY'm (s + t)).sub (hY'm s)
  have hDtop_meas : Measurable Dtop := ENNReal.measurable_ofReal.comp hD_meas
  have hIndepD : Indep (MeasurableSpace.comap D inferInstance)
      (Filtration.induced Y' hY'm s) P := by
    have hcomp : D = (fun x : ℝ≥0 → ℝ ↦ x t) ∘ (fun ω (r : ℝ≥0) ↦ Y' (s + r) ω - Y' s ω) := by
      funext ω; simp [D]
    refine indep_of_indep_of_le_left (hY'FI.indep s) ?_
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply t).comap_le
  let 𝓘 : Filtration ℝ≥0 m := Filtration.induced Y' hY'm
  have hpast_comap_le : MeasurableSpace.comap past inferInstance ≤ 𝓘 s := by
    have h := MeasurableSpace.comap_process_pi (fun (i : Fin n) (ω : Ω) ↦ ENNReal.ofReal (Y' (u i) ω))
    have h' : past = fun ω (i : Fin n) ↦ ENNReal.ofReal (Y' (u i) ω) := rfl
    rw [h']
    rw [show MeasurableSpace.comap (fun ω (i : Fin n) ↦ ENNReal.ofReal (Y' (u i) ω)) inferInstance =
        ⨆ i, MeasurableSpace.comap (fun ω ↦ ENNReal.ofReal (Y' (u i) ω)) inferInstance from h]
    refine iSup_le fun i => ?_
    exact (ENNReal.measurable_ofReal.comp
      ((hY'FI.adapted (u i)).mono (𝓘.mono (hu i)) le_rfl)).comap_le
  have hpast_Dtop : IndepFun past Dtop P := by
    rw [IndepFun_iff_Indep]
    have h1 : Indep (MeasurableSpace.comap past inferInstance)
        (MeasurableSpace.comap D inferInstance) P :=
      (indep_of_indep_of_le_right hIndepD hpast_comap_le).symm
    have hDtop_comap : Measurable[MeasurableSpace.comap D inferInstance] Dtop :=
      ENNReal.measurable_ofReal.comp (comap_measurable D)
    exact indep_of_indep_of_le_right h1 hDtop_comap.comap_le
  have hζ_t : IndepFun ζ' (fun ω ↦ ENNReal.ofReal (Y' t ω)) P := by
    have hcomp : IndepFun ζ (fun ω ↦ ENNReal.ofReal (Y t ω)) P := by
      simpa [Function.comp_def] using
        hk.indepFun.comp (φ := id) (ψ := fun y : ℝ≥0 → ℝ ↦ ENNReal.ofReal (y t))
          measurable_id (by fun_prop)
    refine hcomp.congr hζ'ae ?_
    filter_upwards [hY'ae t] with ω h
    simp [h]
  let pair : Ω → (Fin n → ℝ≥0∞) × ℝ≥0∞ := fun ω ↦ (past ω, Dtop ω)
  have hζ_pair : IndepFun ζ' pair P := by
    let Φ : (ℝ≥0 → ℝ) → (Fin n → ℝ≥0∞) × ℝ≥0∞ := fun y ↦
      (fun i ↦ ENNReal.ofReal (y (u i)), ENNReal.ofReal (y (s + t) - y s))
    have hΦ : Measurable Φ := by fun_prop
    have hcomp : IndepFun ζ (fun ω ↦ Φ (fun r ↦ Y r ω)) P := by
      simpa [Function.comp_def] using hk.indepFun.comp measurable_id hΦ
    refine hcomp.congr hζ'ae ?_
    filter_upwards [Filter.eventually_all.2 (fun i : Fin n ↦ hY'ae (u i)),
      hY'ae s, hY'ae (s + t)] with ω hui hs hst
    simp [Φ, pair, past, Dtop, D, hui, hs, hst]
  have hζ_past : IndepFun ζ' past P := by
    have h := hζ_pair.comp (φ := id) (ψ := Prod.fst) measurable_id measurable_fst
    simpa [Function.comp_def, pair] using h
  let S : Set (Fin n → ℝ≥0∞) := {x | ∀ i, x i ∈ C i}
  have hS : MeasurableSet S := by
    have hSeq : S = ⋂ i : Fin n, (fun x : Fin n → ℝ≥0∞ ↦ x i) ⁻¹' C i := by
      ext x; simp [S]
    rw [hSeq]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hC i)
  let Ap : Set Ω := past ⁻¹' S
  let G : Set Ω := Dtop ⁻¹' B
  let Z : Set Ω := {ω | (s : ℝ≥0∞) < ζ' ω}
  let Z' : Set Ω := {ω | (s + t : ℝ≥0∞) < ζ' ω}
  let K : Set Ω := {ω | ζ' ω ≤ (s + t : ℝ≥0∞)}
  have hAp_comap : MeasurableSet[MeasurableSpace.comap past inferInstance] Ap := by
    change MeasurableSet[MeasurableSpace.comap past inferInstance] (past ⁻¹' S)
    exact MeasurableSpace.measurableSet_comap.2 ⟨S, hS, rfl⟩
  have hAp_ind : MeasurableSet[𝓘 s] Ap := hpast_comap_le Ap hAp_comap
  have hApm : MeasurableSet Ap := (𝓘.le s) Ap hAp_ind
  have hApG : P (Ap ∩ G) = P Ap * P G :=
    hpast_Dtop.measure_inter_preimage_eq_mul S B hS hB
  have hZAp : P (Z ∩ Ap) = P Z * P Ap := by
    have h := hζ_past.measure_inter_preimage_eq_mul (Set.Ioi (s : ℝ≥0∞)) S measurableSet_Ioi hS
    have hZeq : ζ' ⁻¹' Set.Ioi (s : ℝ≥0∞) = Z := by ext ω; simp [Z, Set.mem_Ioi]
    rw [hZeq, show past ⁻¹' S = Ap from rfl] at h
    exact h
  have hZ'ApG : P (Z' ∩ (Ap ∩ G)) = P Z' * P (Ap ∩ G) := by
    have h := hζ_pair.measure_inter_preimage_eq_mul (Set.Ioi ((s + t : ℝ≥0∞)))
      (S ×ˢ B) measurableSet_Ioi (hS.prod hB)
    have hpairpre : pair ⁻¹' (S ×ˢ B) = Ap ∩ G := by ext ω; simp [pair, Ap, G]
    have hZ'eq : ζ' ⁻¹' Set.Ioi ((s + t : ℝ≥0∞)) = Z' := by ext ω; simp [Z', Set.mem_Ioi]
    rw [hpairpre, hZ'eq] at h
    exact h
  have hZKA : P (Ap ∩ (Z ∩ K)) = P Ap * P (Z ∩ K) := by
    have h := hζ_past.measure_inter_preimage_eq_mul (Set.Ioc (s : ℝ≥0∞) (s + t : ℝ≥0∞))
      S measurableSet_Ioc hS
    have hZK : ζ' ⁻¹' Set.Ioc (s : ℝ≥0∞) (s + t : ℝ≥0∞) = Z ∩ K := by
      ext ω; simp [Z, K, Set.mem_Ioc]
    rw [hZK, show past ⁻¹' S = Ap from rfl] at h
    rw [Set.inter_comm (Z ∩ K) Ap, mul_comm] at h
    exact h
  let A : Set Ω := ⋂ i, X (u i) ⁻¹' C i
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ B}
  let H : Set Ω := {ω | (∞ : ℝ≥0∞) ∈ B}
  have hAF : A ∩ F =ᵐ[P] Ap ∩ Z := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Filter.eventually_all.2
        (fun i : Fin n ↦ ae_X_eq_ite_of_isKilledSubordinator hk hζ'ae hY'ae (u i)),
      ae_X_lt_top_iff_lt_of_isKilledSubordinator hk hζ'ae hY'ae s] with ω hui hFs
    constructor
    · rintro ⟨hA, hF⟩
      have hslt : (s : ℝ≥0∞) < ζ' ω := hFs.mp hF
      have hA' : ∀ i, X (u i) ω ∈ C i := by
        simpa [A, Set.mem_iInter] using hA
      refine ⟨?_, hslt⟩
      change ∀ i, past ω i ∈ C i
      intro i
      have hui_lt : (u i : ℝ≥0∞) < ζ' ω :=
        lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hu i)) hslt
      have hXi : X (u i) ω = ENNReal.ofReal (Y' (u i) ω) := by
        simpa [hui_lt] using hui i
      change ENNReal.ofReal (Y' (u i) ω) ∈ C i
      rw [← hXi]
      exact hA' i
    · rintro ⟨hAp, hslt⟩
      have hA' : ∀ i, X (u i) ω ∈ C i := by
        intro i
        have hui_lt : (u i : ℝ≥0∞) < ζ' ω :=
          lt_of_le_of_lt (ENNReal.coe_le_coe.mpr (hu i)) hslt
        have hXi : X (u i) ω = ENNReal.ofReal (Y' (u i) ω) := by
          simpa [hui_lt] using hui i
        rw [hXi]
        exact hAp i
      exact ⟨by simpa [A, Set.mem_iInter] using hA', hFs.mpr hslt⟩
  have hAE : A ∩ F ∩ E =ᵐ[P] (Ap ∩ Z' ∩ G) ∪ (Ap ∩ Z ∩ K ∩ H) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [Filter.eventuallyEqSet_iff.mp hAF,
      ae_X_eq_ite_of_isKilledSubordinator hk hζ'ae hY'ae s,
      ae_X_eq_ite_of_isKilledSubordinator hk hζ'ae hY'ae (s + t),
      hk.isSubordinator.nonneg s, hY'ae s] with ω hAFω hs hst hnonneg hY's
    have hnonneg' : 0 ≤ Y' s ω := by rw [← hY's]; exact hnonneg
    rw [Set.mem_inter_iff, hAFω]
    by_cases hZ : (s : ℝ≥0∞) < ζ' ω
    · have hs' : X s ω = ENNReal.ofReal (Y' s ω) := by simpa [hZ] using hs
      have hEiff : (ω ∈ E) ↔
          ((s + t : ℝ≥0∞) < ζ' ω ∧ Dtop ω ∈ B) ∨
            (ζ' ω ≤ (s + t : ℝ≥0∞) ∧ (∞ : ℝ≥0∞) ∈ B) := by
        by_cases hZ' : (s + t : ℝ≥0∞) < ζ' ω
        · have hst' : X (s + t) ω = ENNReal.ofReal (Y' (s + t) ω) := by simpa [hZ'] using hst
          have hdiff : X (s + t) ω - X s ω = Dtop ω := by
            rw [hst', hs', ← ENNReal.ofReal_sub _ hnonneg']
          simp only [E, Set.mem_ofPred_eq, hdiff]
          constructor
          · intro hB; exact Or.inl ⟨hZ', hB⟩
          · rintro (⟨-, hB⟩ | ⟨hle, -⟩)
            · exact hB
            · exact absurd hZ' (not_lt.mpr hle)
        · have hle : ζ' ω ≤ (s + t : ℝ≥0∞) := le_of_not_gt hZ'
          have hst' : X (s + t) ω = ∞ := by simpa [hZ'] using hst
          have hdiff : X (s + t) ω - X s ω = ∞ := by
            rw [hst', hs']
            exact ENNReal.top_sub ENNReal.ofReal_ne_top
          simp only [E, Set.mem_ofPred_eq, hdiff]
          constructor
          · intro hB; exact Or.inr ⟨hle, hB⟩
          · rintro (⟨hlt, -⟩ | ⟨-, hB⟩)
            · exact absurd hlt hZ'
            · exact hB
      by_cases hZ' : (s + t : ℝ≥0∞) < ζ' ω
      · have hK : ¬ ζ' ω ≤ (s + t : ℝ≥0∞) := not_le.mpr hZ'
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
          Ap, S, past, G, Dtop, D, Z, Z', K, H, hZ, hZ', hK, hEiff]
        tauto
      · have hK : ζ' ω ≤ (s + t : ℝ≥0∞) := le_of_not_gt hZ'
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
          Ap, S, past, G, Dtop, D, Z, Z', K, H, hZ, hZ', hK, hEiff]
        tauto
    · have hZ' : ¬ (s + t : ℝ≥0∞) < ζ' ω := fun h =>
        hZ (lt_of_le_of_lt (ENNReal.coe_le_coe.mpr le_self_add) h)
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq,
        Ap, S, past, G, Dtop, D, Z, Z', K, H, hZ, hZ']
      tauto
  have hZ_m : MeasurableSet Z := measurableSet_lt measurable_const hζ'm
  have hZ'_m : MeasurableSet Z' := measurableSet_lt measurable_const hζ'm
  have hK_m : MeasurableSet K := hζ'm measurableSet_Iic
  have hG_m : MeasurableSet G := hDtop_meas hB
  have hH_m : MeasurableSet H := by
    by_cases h : (∞ : ℝ≥0∞) ∈ B
    · simp [H, h]
    · simp [H, h]
  have hdisj : Disjoint (Ap ∩ Z' ∩ G) (Ap ∩ Z ∩ K ∩ H) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hlt : (s + t : ℝ≥0∞) < ζ' ω := by simpa [Z'] using h1.1.2
    have hle : ζ' ω ≤ (s + t : ℝ≥0∞) := by simpa [K] using h2.1.2
    exact not_lt_of_ge hle hlt
  have hAF_meas : P (A ∩ F) = P Z * P Ap := by
    rw [measure_congr hAF, Set.inter_comm, hZAp]
  have hterm1 : P (Ap ∩ Z' ∩ G) = P Z' * (P Ap * P G) := by
    have hset : Ap ∩ Z' ∩ G = Z' ∩ (Ap ∩ G) := by
      ext ω; simp only [Set.mem_inter_iff]; tauto
    rw [hset, hZ'ApG, hApG]
  have hterm2 : P (Ap ∩ Z ∩ K ∩ H) =
      (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∞ * (P Ap * P (Z ∩ K)) := by
    by_cases h : (∞ : ℝ≥0∞) ∈ B
    · have hH : H = Set.univ := by ext ω; simp [H, h]
      have hset : Ap ∩ Z ∩ K ∩ H = Ap ∩ (Z ∩ K) := by
        rw [hH]; ext ω; simp [Set.inter_assoc]
      rw [hset, hZKA]
      simp [h]
    · have hH : H = ∅ := by ext ω; simp [H, h]
      simp [hH, h]
  have hZ'le : Z' ⊆ Z := by
    intro ω hω
    have hle : (s : ℝ≥0∞) ≤ (s + t : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_self_add
    exact lt_of_le_of_lt hle (by simpa [Z'] using hω)
  have hZKdiff : Z ∩ K = Z \ Z' := by
    ext ω; simp [Z, K, Z', Set.mem_sdiff, not_lt]
  have hZK_meas : P (Z ∩ K) = P Z - P Z' := by
    rw [hZKdiff, measure_sdiff hZ'le hZ'_m.nullMeasurableSet (measure_ne_top P Z')]
  have hPZ'val : P Z' = ENNReal.ofReal (Real.exp (-(q * (s + t)))) := by
    simpa [Z', ENNReal.coe_add] using hζ'measure (s + t)
  have hPZval : P Z = ENNReal.ofReal (Real.exp (-(q * s))) := by
    simpa [Z] using hζ'measure s
  have hPTval : P {ω | (t : ℝ≥0∞) < ζ' ω} = ENNReal.ofReal (Real.exp (-(q * t))) :=
    hζ'measure t
  have hPZ'_eq : P Z' = P Z * P {ω | (t : ℝ≥0∞) < ζ' ω} := by
    rw [hPZ'val, hPZval, hPTval, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 1
    ring_nf
  have hsub : P Z - P Z * P {ω | (t : ℝ≥0∞) < ζ' ω} = P Z * (1 - P {ω | (t : ℝ≥0∞) < ζ' ω}) := by
    have h := ENNReal.mul_sub (a := P Z) (b := 1) (c := P {ω | (t : ℝ≥0∞) < ζ' ω})
      (fun _ _ => measure_ne_top P Z)
    rw [mul_one] at h
    exact h.symm
  have hPG : P G = P {ω | ENNReal.ofReal (Y' t ω) ∈ B} := by
    have h := (hDstat.comp ENNReal.measurable_ofReal).measure_mem_eq hB
    change P ((ENNReal.ofReal ∘ D) ⁻¹' B) = P ((ENNReal.ofReal ∘ Y' t) ⁻¹' B) at h
    exact h
  have hXt := measure_X_mem_of_isKilledSubordinator hk hζ'ae hζ'm hY'm hY'ae hB hζ_t
  have hZcompl : P {ω | ζ' ω ≤ (t : ℝ≥0∞)} = 1 - P {ω | (t : ℝ≥0∞) < ζ' ω} := by
    have hcompl : {ω | ζ' ω ≤ (t : ℝ≥0∞)} = {ω | (t : ℝ≥0∞) < ζ' ω}ᶜ := by
      ext ω; simp [not_lt]
    rw [hcompl, measure_compl (measurableSet_lt measurable_const hζ'm) (measure_ne_top P _)]
    simp
  have hunion_meas : MeasurableSet (Ap ∩ Z ∩ K ∩ H) :=
    ((hApm.inter hZ_m).inter hK_m).inter hH_m
  have hLHS : P (A ∩ F ∩ E) = P Z' * (P Ap * P G) +
      (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∞ * (P Ap * (P Z - P Z')) := by
    rw [measure_congr hAE, measure_union hdisj hunion_meas, hterm1, hterm2, hZK_meas]
  have hRHS : P (A ∩ F) * P {ω | X t ω ∈ B} =
      (P Z * P Ap) * (P {ω | ENNReal.ofReal (Y' t ω) ∈ B} * P {ω | (t : ℝ≥0∞) < ζ' ω} +
        (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) ∞ * P {ω | ζ' ω ≤ (t : ℝ≥0∞)}) := by
    rw [hAF_meas, hXt]
  rw [hLHS, hRHS]
  rw [hPZ'_eq, hsub, ← hPG, hZcompl]
  ring

/-- For an extended subordinator `X` and an event `A` of the induced σ-field at `s`, the events
`{X_s < ∞} ∩ {X_{s+t} - X_s ∈ B}` and `{X_t ∈ B}` factor through `{X_s < ∞}`. -/
theorem measure_inter_sub_mem_of_isExtendedSubordinator [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ≥0∞} (hXm : ∀ r, Measurable (X r)) (hX : IsExtendedSubordinator X P) {s t : ℝ≥0} {B : Set ℝ≥0∞}
    (hB : MeasurableSet B) {A : Set Ω} (hA : MeasurableSet[Filtration.induced X hXm s] A) :
    P (A ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
      P (A ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B} := by
  classical
  obtain ⟨Y, ζ, q, hk⟩ := hX
  let p : Set (Set Ω) := {A | ∃ (n : ℕ) (u : Fin n → ℝ≥0) (C : Fin n → Set ℝ≥0∞),
    (∀ i, u i ≤ s) ∧ (∀ i, MeasurableSet (C i)) ∧ A = ⋂ i, X (u i) ⁻¹' C i}
  have hp : IsPiSystem p := by
    rintro _ ⟨n, u, C, hu, hC, rfl⟩ _ ⟨k, v, D, hv, hD, rfl⟩ -
    refine ⟨n + k, Fin.append u v, Fin.append C D, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using hu j
      · simpa [Fin.append_right] using hv j
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa [Fin.append_left] using hC j
      · simpa [Fin.append_right] using hD j
    · ext ω
      constructor
      · intro h
        simp only [Set.mem_inter_iff, Set.mem_iInter] at h
        rw [Set.mem_iInter]
        intro i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simpa [Fin.append_left] using h.1 j
        · simpa [Fin.append_right] using h.2 j
      · intro h
        rw [Set.mem_iInter] at h
        constructor
        · rw [Set.mem_iInter]
          intro j
          simpa [Fin.append_left] using h (Fin.castAdd k j)
        · rw [Set.mem_iInter]
          intro j
          simpa [Fin.append_right] using h (Fin.natAdd n j)
  let gen : Set (Set Ω) := {A | ∃ (r : ℝ≥0), r ≤ s ∧ ∃ C, MeasurableSet C ∧ A = X r ⁻¹' C}
  have hgen : Filtration.induced X hXm s = MeasurableSpace.generateFrom gen := by
    have hstyle : Filtration.induced X hXm s =
        ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance := rfl
    rw [hstyle, iSup_subtype' (p := fun r : ℝ≥0 ↦ r ≤ s)
      (f := fun r _ ↦ MeasurableSpace.comap (X r) inferInstance)]
    simp only [MeasurableSpace.comap_eq_generateFrom]
    rw [MeasurableSpace.iSup_generateFrom]
    congr 1
    ext A
    simp [gen, Set.mem_iUnion, eq_comm]
  have hgen_p : MeasurableSpace.generateFrom gen = MeasurableSpace.generateFrom p := by
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨r, hr, C, hC, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨1, fun _ ↦ r, fun _ ↦ C, fun _ ↦ hr, fun _ ↦ hC, ?_⟩
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro h _
        exact h
      · intro h
        simpa using h 0
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨n, u, C, hu, hC, rfl⟩
      have hmem : ∀ i : Fin n,
          MeasurableSet[MeasurableSpace.generateFrom gen] (X (u i) ⁻¹' C i) := by
        intro i
        exact MeasurableSpace.measurableSet_generateFrom ⟨u i, hu i, C i, hC i, rfl⟩
      exact MeasurableSet.iInter hmem
  have hgen_eq : Filtration.induced X hXm s = MeasurableSpace.generateFrom p :=
    hgen.trans hgen_p
  have huniv : P ({ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
      P {ω | X s ω < ∞} * P {ω | X t ω ∈ B} := by
    have h := measure_cylinder_inter_sub_mem_of_isKilledSubordinator (P := P) (hk := hk) hB
      (s := s) (t := t) (n := 0) (u := Fin.elim0) (hu := fun i => i.elim0)
      (C := Fin.elim0) (hC := fun i => i.elim0)
    simpa using h
  have hFm : MeasurableSet {ω | X s ω < ∞} := measurableSet_lt (hXm s) measurable_const
  have hEm : MeasurableSet {ω | X (s + t) ω - X s ω ∈ B} :=
    ((hXm (s + t)).sub (hXm s)) hB
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ B}
  let c : ℝ≥0∞ := P {ω | X t ω ∈ B}
  induction A, hA using MeasurableSpace.induction_on_inter hgen_eq hp with
  | empty => simp
  | basic A hA =>
    obtain ⟨n, u, C, hu, hC, rfl⟩ := hA
    simpa [F, E, c] using
      measure_cylinder_inter_sub_mem_of_isKilledSubordinator (P := P) (hk := hk) hB
        (s := s) (t := t) (n := n) (u := u) (hu := hu) (C := C) (hC := hC)
  | compl A hA ih =>
    have hAm : MeasurableSet A := (Filtration.induced X hXm).le s A hA
    have hAEm : MeasurableSet (A ∩ F ∩ E) := (hAm.inter hFm).inter hEm
    have hAFm : MeasurableSet (A ∩ F) := hAm.inter hFm
    have hset1 : Aᶜ ∩ F ∩ E = (F ∩ E) \ (A ∩ F ∩ E) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
      tauto
    have hFE_split : P (F ∩ E) = P (A ∩ F ∩ E) + P (Aᶜ ∩ F ∩ E) := by
      have hset : F ∩ E = (A ∩ F ∩ E) ∪ (Aᶜ ∩ F ∩ E) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        tauto
      have hdisj : Disjoint (A ∩ F ∩ E) (Aᶜ ∩ F ∩ E) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact h2.1.1 h1.1.1
      calc
        P (F ∩ E) = P ((A ∩ F ∩ E) ∪ (Aᶜ ∩ F ∩ E)) := by rw [hset]
        _ = P (A ∩ F ∩ E) + P (Aᶜ ∩ F ∩ E) :=
          measure_union hdisj ((hAm.compl.inter hFm).inter hEm)
    have hF_split : P F = P (A ∩ F) + P (Aᶜ ∩ F) := by
      have hset : F = (A ∩ F) ∪ (Aᶜ ∩ F) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
        tauto
      have hdisj : Disjoint (A ∩ F) (Aᶜ ∩ F) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact h2.1 h1.1
      calc
        P F = P ((A ∩ F) ∪ (Aᶜ ∩ F)) := by conv_lhs => rw [hset]
        _ = P (A ∩ F) + P (Aᶜ ∩ F) := measure_union hdisj (hAm.compl.inter hFm)
    have hsub2 : A ∩ F ∩ E ⊆ F ∩ E := by
      intro ω h
      exact ⟨h.1.2, h.2⟩
    have hAc_FE : P (Aᶜ ∩ F ∩ E) = P (F ∩ E) - P (A ∩ F ∩ E) := by
      rw [hset1, measure_sdiff hsub2 hAEm.nullMeasurableSet (measure_ne_top P (A ∩ F ∩ E))]
    rw [hAc_FE]
    have hthis : P (F ∩ E) = P F * c := by simpa [F, E, c] using huniv
    rw [hthis, ih]
    have hsub1 : P (A ∩ F) ≤ P F := measure_mono (Set.inter_subset_right)
    have hc_ne_top : c ≠ ∞ := measure_ne_top P {ω | X t ω ∈ B}
    calc
      P F * c - P (A ∩ F) * c = (P F - P (A ∩ F)) * c :=
        (ENNReal.sub_mul (fun _ _ => hc_ne_top)).symm
      _ = P (Aᶜ ∩ F) * c := by
        rw [hF_split, ENNReal.add_sub_cancel_left (measure_ne_top P (A ∩ F))]
  | iUnion f hd hfm ih =>
    have hfm' : ∀ i, MeasurableSet (f i) := fun i => (Filtration.induced X hXm).le s (f i) (hfm i)
    have hdisj : Pairwise (fun i j ↦ Disjoint (f i ∩ F ∩ E) (f j ∩ F ∩ E)) := by
      intro i j hij
      exact (hd hij).mono (Set.inter_subset_left.trans Set.inter_subset_left)
        (Set.inter_subset_left.trans Set.inter_subset_left)
    have hdisjF : Pairwise (fun i j ↦ Disjoint (f i ∩ F) (f j ∩ F)) := by
      intro i j hij
      exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
    have hsetE : (⋃ i, f i) ∩ F ∩ E = ⋃ i, f i ∩ F ∩ E := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      tauto
    have hsetF : (⋃ i, f i) ∩ F = ⋃ i, f i ∩ F := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_iUnion]
      tauto
    calc
      P ((⋃ i, f i) ∩ F ∩ E) = P (⋃ i, f i ∩ F ∩ E) := by rw [hsetE]
      _ = ∑' i, P (f i ∩ F ∩ E) := by
        rw [measure_iUnion hdisj (fun i => (hfm' i |>.inter hFm).inter hEm)]
      _ = ∑' i, P (f i ∩ F) * c := by
        exact tsum_congr ih
      _ = (∑' i, P (f i ∩ F)) * c := ENNReal.tsum_mul_right
      _ = P (⋃ i, f i ∩ F) * c := by
        rw [measure_iUnion hdisjF (fun i => (hfm' i).inter hFm)]
      _ = P ((⋃ i, f i) ∩ F) * c := by rw [hsetF]

/-- [kallenberg2021], Lemma 16.13, the direct implication on the given space: an extended
subordinator satisfies the condition (5) on the conditional laws of its increments. -/
theorem condExp_indicator_sub_eq_of_isExtendedSubordinator [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ≥0∞} (hXm : ∀ t, Measurable (X t)) (hX : IsExtendedSubordinator X P)
    {s t : ℝ≥0} {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, X s ω < ∞ →
      (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω =
        P.real {ω' | X t ω' ∈ B} := by
  classical
  let 𝓗 : Filtration ℝ≥0 m := Filtration.induced X hXm
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ B}
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  let f' : Ω → ℝ := (F ∩ E).indicator (fun _ ↦ (1 : ℝ))
  let c : ℝ := P.real {ω | X t ω ∈ B}
  let g : Ω → ℝ := F.indicator (fun _ ↦ c)
  have hFm : MeasurableSet F := measurableSet_lt (hXm s) measurable_const
  have hEm : MeasurableSet E := ((hXm (s + t)).sub (hXm s)) hB
  have hFEm : MeasurableSet (F ∩ E) := hFm.inter hEm
  have hXs_ind : Measurable[𝓗 s] (X s) := by
    have hle : MeasurableSpace.comap (X s) inferInstance ≤ 𝓗 s := by
      change MeasurableSpace.comap (X s) inferInstance ≤
        ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
      exact le_iSup₂_of_le s le_rfl le_rfl
    exact Measurable.of_comap_le hle
  have hF_ind : MeasurableSet[𝓗 s] F := by
    have hlt : MeasurableSet {x : ℝ≥0∞ | x < ∞} := measurableSet_lt measurable_id measurable_const
    exact hXs_ind hlt
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hEm
  have hf'_int : Integrable f' P := (integrable_const (1 : ℝ)).indicator hFEm
  have hg_int : Integrable g P := (integrable_const c).indicator hFm
  have hgm : AEStronglyMeasurable[𝓗 s] g P := by
    have hmeas : Measurable[𝓗 s] g :=
      (measurable_const (a := c)).indicator hF_ind
    exact hmeas.aestronglyMeasurable
  have hg_eq : ∀ A : Set Ω, MeasurableSet[𝓗 s] A → P A < ∞ →
      ∫ x in A, g x ∂P = ∫ x in A, f' x ∂P := by
    intro A hA _
    have hAamb : MeasurableSet A := (𝓗.le s) A hA
    have hpub := measure_inter_sub_mem_of_isExtendedSubordinator hXm hX hB (s := s) (t := t)
      (B := B) hA
    have hreal : P.real (A ∩ F ∩ E) = P.real (A ∩ F) * c := by
      change (P (A ∩ F ∩ E)).toReal = (P (A ∩ F)).toReal * (P {ω | X t ω ∈ B}).toReal
      rw [hpub, ENNReal.toReal_mul]
    calc
      ∫ x in A, g x ∂P = ∫ x in A ∩ F, c ∂P := by
        rw [show g = F.indicator (fun _ ↦ c) from rfl, setIntegral_indicator hFm]
      _ = P.real (A ∩ F) * c := by
        rw [setIntegral_const, smul_eq_mul]
      _ = P.real (A ∩ F ∩ E) := hreal.symm
      _ = P.real (A ∩ (F ∩ E)) := by rw [Set.inter_assoc]
      _ = ∫ x in A ∩ (F ∩ E), (1 : ℝ) ∂P := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = ∫ x in A, f' x ∂P := by
        rw [show f' = (F ∩ E).indicator (fun _ ↦ (1 : ℝ)) from rfl,
          setIntegral_indicator hFEm]
  have hae1 : g =ᵐ[P] condExp (𝓗 s) P f' :=
    ae_eq_condExp_of_forall_setIntegral_eq (𝓗.le s) hf'_int
      (fun A _ _ ↦ hg_int.integrableOn) hg_eq hgm
  have hae2 : condExp (𝓗 s) P f' =ᵐ[P] F.indicator (condExp (𝓗 s) P f) := by
    have hf'eq : f' = F.indicator f := (Set.indicator_indicator F E (fun _ ↦ (1 : ℝ))).symm
    rw [hf'eq]
    exact condExp_indicator hf_int hF_ind
  have hae : g =ᵐ[P] F.indicator (condExp (𝓗 s) P f) := hae1.trans hae2
  filter_upwards [hae] with ω hω hFmem
  have hω' : c = (F.indicator (condExp (𝓗 s) P f)) ω := by
    have hgω : g ω = c := by simp [g, F, hFmem]
    rw [← hgω]
    exact hω
  have hFmem' : ω ∈ F := hFmem
  simpa [F, f, E, c, hFmem'] using hω'.symm

end KilledSubordinator

end Kallenberg.Internal.LevyProcesses
