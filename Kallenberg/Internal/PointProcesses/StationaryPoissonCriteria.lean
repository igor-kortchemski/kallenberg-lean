/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.PoissonProcessCharacterization
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.Renewal.FutureMeasures

/-! # Auxiliary results ([kallenberg2021], 15.12, (i) to (iii))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### Auxiliary lemmas -/

/-- The measure of a singleton under `futureFrom t` of the image under `ℝ≥0 → ℝ` is the original
mass at the translated singleton. -/
private lemma futureFrom_map_coe_singleton (μ : Measure ℝ≥0) (t x : ℝ≥0) :
    ((μ.map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) {x} = μ {x + t} := by
  rw [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image]
  have himg : (fun y : ℝ≥0 ↦ (y : ℝ) + (t : ℝ)) '' ({x} : Set ℝ≥0) = {(↑(x + t) : ℝ)} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp [NNReal.coe_add]
    · intro hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨x, Set.mem_singleton x, by simp [NNReal.coe_add]⟩
  rw [himg, Measure.map_apply measurable_coe_nnreal_real (measurableSet_singleton _)]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact NNReal.coe_inj

/-- The zero measure seen from any time is zero. -/
private lemma futureFrom_zero_map_coe (t : ℝ) :
    (((0 : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ)).futureFrom t) = 0 := by
  rw [Measure.map_zero, Measure.futureFrom, Measure.comap_zero]

/-- Constant functions with value `0` in `[0, ∞]` are independent. -/
private lemma iIndepFun_const_zero {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    iIndepFun (fun (_ : ι) (_ : Ω) => (0 : ℝ≥0∞)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _hsets
  classical
  by_cases h : ∃ i ∈ S, (0 : ℝ≥0∞) ∉ sets i
  · obtain ⟨i, hi, hi0⟩ := h
    have hpre : (fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets i = ∅ :=
      Set.preimage_const_of_notMem hi0
    have hInter : (⋂ j ∈ S, (fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets j) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hxi : x ∈ (fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets i :=
        (Set.mem_iInter₂.1 hx) i hi
      rw [hpre] at hxi
      exact hxi
    have hprod : (∏ j ∈ S, P ((fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets j)) = 0 := by
      exact Finset.prod_eq_zero hi (by rw [hpre, measure_empty])
    rw [hInter, hprod, measure_empty]
  · push Not at h
    have hpre : ∀ j ∈ S, (fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets j = Set.univ := by
      intro j hj
      exact Set.preimage_const_of_mem (h j hj)
    have hInter : (⋂ j ∈ S, (fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets j) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true, Set.mem_iInter, Set.mem_preimage]
      intro j hj
      exact h j hj
    have hprod : (∏ j ∈ S, P ((fun (_ : Ω) => (0 : ℝ≥0∞)) ⁻¹' sets j)) = 1 := by
      exact Finset.prod_eq_one fun j hj => by rw [hpre j hj, measure_univ]
    rw [hInter, hprod, measure_univ]

/-- The constant `0` has the Poisson law with parameter `0`. -/
private lemma hasPoissonLaw_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    HasLaw (fun _ : Ω => (0 : ℝ≥0∞)) ((poissonMeasure (0 : ℝ≥0)).map fun n : ℕ => (n : ℝ≥0∞)) P := by
  have hspec := (hasPoissonLaw_spec (Ω := Ω) (P := P)).1 (fun _ : Ω => (0 : ℝ≥0∞))
  have h0 : HasPoissonLaw (fun _ : Ω => (0 : ℝ≥0∞)) P :=
    (hasPoissonLaw_spec (Ω := Ω) (P := P)).2.1
  have h1 := hspec.mp h0
  have hlin : ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P = 0 := by simp
  rw [hlin] at h1
  simpa using h1.2

/-- The first point of the zero measure is `⊤`. -/
private lemma pointTime_zero_one : pointTime (0 : Measure ℝ≥0) 1 = ⊤ := by
  unfold pointTime
  have hset : {t : ℝ≥0 | ((1 : ℕ) : ℝ≥0∞) ≤ (0 : Measure ℝ≥0) (Set.Iic t)} = ∅ := by
    ext t
    simp
  rw [hset, Set.image_empty, WithTop.sInf_empty]

/-! ### Poisson criteria -/

section PoissonCriteria

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Corollary 15.12, (i) to (iii): let `ξ` be a simple point process on `S` with
`E ξ {s} = 0` for all `s`. Then `ξ` is a Poisson process (i) iff its increments are independent
(ii), iff the law of `ξ B` is a Poisson distribution for each bounded measurable set `B` (iii). -/
theorem poissonCriteria_tfae {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (h0 : ∀ s, P.bind ξ {s} = 0) :
    [∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P,
      HasIndepMasses ξ P,
      ∀ B, MeasurableSet B → Bornology.IsBounded B → HasPoissonLaw (fun ω ↦ ξ ω B) P].TFAE := by
  let C : Set (Set S) := {U | MeasurableSet U ∧ Bornology.IsBounded U}
  have hC : IsDissectingRing C := (isDissectingRing_isBounded_and_supClosure (S := S)).1
  have h13 := isPoissonProcess_tfae_hasPoissonLaw hξ.toIsRandomMeasure h0 hC
  have h13base := h13.out 1 3
  have h13' : (∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B → HasPoissonLaw (fun ω ↦ ξ ω B) P) := by
    constructor
    · intro h1 B hB hBb
      exact h13base.mp h1 B ⟨hB, hBb⟩
    · intro h3
      refine h13base.mpr fun U hU => ?_
      exact h3 U hU.1 hU.2
  tfae_have 1 → 2 := by
    rintro ⟨μ, hμbf, hproc⟩
    intro n B hB hBb hdisj
    exact hproc.iIndepFun_apply n B hB
      (fun i => (hμbf.measure_lt_top_of_isBounded (hBb i)).ne) hdisj
  tfae_have 2 → 1 := by
    intro h2
    obtain ⟨hbf, hproc⟩ := isPoissonProcess_of_hasIndepMasses hξ hs h2 h0
    exact ⟨P.bind ξ, hbf, hproc⟩
  tfae_have 1 → 3 := fun h1 => h13'.mp h1
  tfae_have 3 → 1 := fun h3 => h13'.mpr h3
  tfae_finish

/-! ### Fixed atoms of stationary random measures -/

/-- A stationary random measure on `ℝ₊` has zero probability of a mass larger than `ε` at any fixed
point. -/
private lemma prob_singleton_gt_eq_zero_of_isStationaryOnHalfLine {ξ : Ω → Measure ℝ≥0}
    (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (s : ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    P {ω | (ε : ℝ≥0∞) < ξ ω {s}} = 0 := by
  have hdist_add : ∀ t u : ℝ≥0, IdentDistrib (fun ω ↦ ξ ω {u + t}) (fun ω ↦ ξ ω {u}) P P := by
    intro t u
    let f : Measure ℝ≥0 → ℝ≥0∞ := fun η => η {u}
    have hf : Measurable f := Measure.measurable_coe (measurableSet_singleton u)
    have hcomp := (hst t).comp hf
    have h1 : (f ∘ fun ω => ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) =
        fun ω => ξ ω {u + t} := by
      funext ω
      exact futureFrom_map_coe_singleton (ξ ω) t u
    have h2 : (f ∘ fun ω => ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (0 : ℝ)) =
        fun ω => ξ ω {u + 0} := by
      funext ω
      exact futureFrom_map_coe_singleton (ξ ω) 0 u
    rw [h1, h2, add_zero] at hcomp
    exact hcomp
  have hP_const : ∀ u : ℝ≥0, P {ω | (ε : ℝ≥0∞) < ξ ω {u}} = P {ω | (ε : ℝ≥0∞) < ξ ω {0}} := by
    intro u
    have hd := hdist_add u 0
    have h := hd.measure_mem_eq (s := Set.Ioi (ε : ℝ≥0∞)) measurableSet_Ioi
    change P {ω | ξ ω {0 + u} ∈ Set.Ioi (ε : ℝ≥0∞)} = P {ω | ξ ω {0} ∈ Set.Ioi (ε : ℝ≥0∞)} at h
    simpa only [Set.mem_Ioi, zero_add] using h
  let r : ℕ → ℝ≥0 := fun j => (((j + 1 : ℕ) : ℝ≥0))⁻¹
  have hr_inj : Function.Injective r := by
    intro j k hjk
    have h : ((((j + 1 : ℕ) : ℝ≥0)⁻¹)⁻¹) = ((((k + 1 : ℕ) : ℝ≥0)⁻¹)⁻¹) := by
      exact congrArg (fun x : ℝ≥0 => x⁻¹) hjk
    rw [inv_inv, inv_inv] at h
    have h' : j + 1 = k + 1 := Nat.cast_injective h
    omega
  have hr_mem : ∀ j, r j ∈ Set.Icc (0 : ℝ≥0) 1 := by
    intro j
    constructor
    · exact zero_le
    · refine inv_le_one_of_one_le₀ ?_
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
  let A : ℕ → Set Ω := fun j => {ω | (ε : ℝ≥0∞) < ξ ω {r j}}
  have hA_meas : ∀ j, MeasurableSet (A j) := by
    intro j
    exact measurableSet_Ioi.preimage
      ((Measure.measurable_coe (measurableSet_singleton (r j))).comp hξ.measurable)
  have hA_prob : ∀ j, P (A j) = P {ω | (ε : ℝ≥0∞) < ξ ω {0}} := fun j => hP_const (r j)
  let B : ℕ → Set Ω := fun n => ⋃ j ∈ Set.Ici n, A j
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hA_meas j
  have hB_anti : Antitone B := by
    intro m n hmn ω hω
    simp only [B, Set.mem_iUnion, exists_prop, Set.mem_Ici] at hω ⊢
    obtain ⟨j, hj, hjA⟩ := hω
    exact ⟨j, hmn.trans hj, hjA⟩
  have hB_ge : ∀ n, P {ω | (ε : ℝ≥0∞) < ξ ω {0}} ≤ P (B n) := by
    intro n
    rw [← hA_prob n]
    refine measure_mono ?_
    intro ω hω
    simp only [B, Set.mem_iUnion, exists_prop, Set.mem_Ici]
    exact ⟨n, le_rfl, hω⟩
  have hlim : Tendsto (fun n => P (B n)) atTop (𝓝 (P (⋂ n, B n))) :=
    tendsto_measure_iInter_atTop (μ := P) (s := B)
      (fun n => (hB_meas n).nullMeasurableSet) hB_anti ⟨0, measure_ne_top P (B 0)⟩
  have hInter_ge : P {ω | (ε : ℝ≥0∞) < ξ ω {0}} ≤ P (⋂ n, B n) :=
    ge_of_tendsto' hlim hB_ge
  have hbad_zero : P {ω | ξ ω (Set.Icc (0 : ℝ≥0) 1) = ∞} = 0 := by
    have hfin_ae : ∀ᵐ ω ∂P, ξ ω (Set.Icc (0 : ℝ≥0) 1) ≠ ∞ := by
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hbf
      exact (hbf.measure_lt_top_of_isBounded (Metric.isBounded_Icc (0 : ℝ≥0) 1)).ne
    rw [ae_iff] at hfin_ae
    simpa using hfin_ae
  have hInter_subset : (⋂ n, B n) ⊆ {ω | ξ ω (Set.Icc (0 : ℝ≥0) 1) = ∞} := by
    intro ω hω
    by_contra hfin
    have hdisj : Pairwise (Function.onFun Disjoint (fun j : ℕ => ({r j} : Set ℝ≥0))) := by
      intro i j hij
      exact Set.disjoint_left.2 fun x hx hy => hij (hr_inj (hx.symm.trans hy))
    have htsum_le : ∑' j : ℕ, ξ ω {r j} ≤ ξ ω (Set.Icc (0 : ℝ≥0) 1) := by
      rw [← measure_iUnion hdisj (fun j => measurableSet_singleton (r j))]
      exact measure_mono (Set.iUnion_subset fun j => Set.singleton_subset_iff.2 (hr_mem j))
    have htsum_ne_top : ∑' j : ℕ, ξ ω {r j} ≠ ∞ :=
      ne_top_of_le_ne_top hfin htsum_le
    have hfinite : {j : ℕ | (ε : ℝ≥0∞) ≤ ξ ω {r j}}.Finite :=
      ENNReal.finite_const_le_of_tsum_ne_top htsum_ne_top (ENNReal.coe_ne_zero.2 hε.ne')
    let M := hfinite.toFinset.sup id
    have hN : ∀ j ≥ M + 1, ¬ (ε : ℝ≥0∞) ≤ ξ ω {r j} := by
      intro j hj hjmem
      have hle : j ≤ M := Finset.le_sup (f := id) (hfinite.mem_toFinset.2 hjmem)
      omega
    have hωN : ω ∈ B (M + 1) := Set.mem_iInter.1 hω (M + 1)
    simp only [B, Set.mem_iUnion, exists_prop, Set.mem_Ici] at hωN
    obtain ⟨j, hj, hωj⟩ := hωN
    exact hN j hj (le_of_lt hωj)
  have hInter_zero : P (⋂ n, B n) = 0 :=
    le_antisymm (hbad_zero ▸ measure_mono hInter_subset) zero_le
  rw [hP_const s]
  exact le_antisymm (hInter_zero ▸ hInter_ge) zero_le

variable {ξ : Ω → Measure ℝ≥0}

/-- [kallenberg2021], Corollary 15.12: a stationary random measure on `ℝ₊` has no fixed atom. So the
hypothesis `E ξ {s} = 0` holds automatically in the second half of the corollary, also for `s = 0`.
Stationary means that the measure seen from any time `t ≥ 0` has the law of `ξ`; the existing notion
for measures on `ℝ` is applied to the image of `ξ`. -/
theorem bind_singleton_eq_zero_of_isStationaryOnHalfLine (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) (s : ℝ≥0) : P.bind ξ {s} = 0 := by
  rw [Measure.bind_apply (measurableSet_singleton s) hξ.measurable.aemeasurable]
  have hmeas : Measurable (fun ω => ξ ω {s}) :=
    (Measure.measurable_coe (measurableSet_singleton s)).comp hξ.measurable
  rw [lintegral_eq_zero_iff hmeas]
  rw [Filter.EventuallyEq, ae_iff]
  have hnull_each : ∀ n : ℕ,
      P {ω | (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) < ξ ω {s}} = 0 :=
    fun n => prob_singleton_gt_eq_zero_of_isStationaryOnHalfLine hξ hst s (pow_pos (by norm_num) n)
  refine le_antisymm ?_ zero_le
  have hsub : {ω | ¬ ξ ω {s} = 0} ⊆
      ⋃ n : ℕ, {ω | (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) < ξ ω {s}} := by
    intro ω hω
    have hpos : (0 : ℝ≥0∞) < ξ ω {s} := by
      refine lt_of_le_of_ne zero_le ?_
      intro h0
      exact hω h0.symm
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hpos.ne'
    refine Set.mem_iUnion.2 ⟨n, ?_⟩
    have hpow : (((2⁻¹ : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.coe_pow]
      congr 1
      exact ENNReal.coe_inv (by norm_num)
    rw [hpow]
    exact hn
  rw [← measure_iUnion_null hnull_each]
  exact measure_mono hsub

/-- [kallenberg2021], Corollary 15.12 (iv): the zero process on `ℝ₊` is a stationary Poisson process
of rate `0`, and it is not a renewal process: it has no first point. -/
theorem zero_isPoissonProcess_and_pointTime_eq_top :
    IsStationaryOnHalfLine (fun _ : Ω ↦ (0 : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ)) P ∧
      IsPoissonProcess (fun _ : Ω ↦ (0 : Measure ℝ≥0)) ((0 : ℝ≥0) • lebesgueNNReal) P ∧
        pointTime (0 : Measure ℝ≥0) 1 = ⊤ := by
  refine ⟨?_, ?_, pointTime_zero_one⟩
  · intro t
    have hf : (fun _ : Ω => ((0 : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) =
        fun _ : Ω => (0 : Measure ℝ≥0) := by
      funext ω
      exact futureFrom_zero_map_coe (t : ℝ)
    have hg : (fun _ : Ω => ((0 : Measure ℝ≥0).map ((↑) : ℝ≥0 → ℝ)).futureFrom (0 : ℝ)) =
        fun _ : Ω => (0 : Measure ℝ≥0) := by
      funext ω
      exact futureFrom_zero_map_coe 0
    rw [hf, hg]
    exact ⟨aemeasurable_const, aemeasurable_const, rfl⟩
  · rw [zero_smul]
    refine ⟨measurable_const, inferInstance, ?_, ?_⟩
    · intro B _hB _hBfin
      have hBzero : (0 : Measure ℝ≥0) B = 0 := by simp
      rw [hBzero]
      simpa using hasPoissonLaw_zero (Ω := Ω) (P := P)
    · intro n B _hB _hfin _hdisj
      have hf : (fun (i : Fin n) (ω : Ω) => (0 : Measure ℝ≥0) (B i)) =
          fun (_ : Fin n) (_ : Ω) => (0 : ℝ≥0∞) := by
        funext i ω
        simp
      rw [hf]
      exact iIndepFun_const_zero

end PoissonCriteria

end Kallenberg.Internal.PointProcesses
