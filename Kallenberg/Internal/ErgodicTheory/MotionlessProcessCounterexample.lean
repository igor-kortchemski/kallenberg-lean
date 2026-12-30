/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.SamplingUnitInterval
public import Kallenberg.Internal.ErgodicTheory.ShiftTailFields
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results

Averaged laws at integer times; the motionless process on the space of all paths.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeakErgodicity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

private noncomputable def constPathKernel (S : Type*) [MeasurableSpace S] : Kernel S (ℝ≥0 → S) :=
  Kernel.deterministic (fun x : S ↦ fun _ : ℝ≥0 ↦ x) (Measurable.of_eval fun _ ↦ measurable_id)

private lemma constPathKernel_apply {S : Type*} [MeasurableSpace S] (x : S) :
    constPathKernel S x = Measure.dirac (fun _ : ℝ≥0 ↦ x) :=
  Kernel.deterministic_apply _ x

private lemma bind_constPathKernel_eq_map {S : Type*} [MeasurableSpace S] (μ : Measure S) :
    μ.bind (constPathKernel S) = μ.map (fun x : S ↦ fun _ : ℝ≥0 ↦ x) := by
  change μ.bind (fun x ↦ constPathKernel S x) = _
  simp_rw [constPathKernel_apply]
  exact Measure.bind_dirac_eq_map μ (Measurable.of_eval fun _ ↦ measurable_id)

private lemma bind_constPathKernel_apply_zero {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {B : Set S} (hB : MeasurableSet B) :
    (μ.bind (constPathKernel S)) {x | x 0 ∈ B} = μ B := by
  have hc : Measurable (fun x : S ↦ fun _ : ℝ≥0 ↦ x) := Measurable.of_eval fun _ ↦ measurable_id
  rw [bind_constPathKernel_eq_map]
  change (μ.map (fun x : S ↦ fun _ : ℝ≥0 ↦ x)) ((fun x : ℝ≥0 → S ↦ x 0) ⁻¹' B) = μ B
  rw [Measure.map_apply hc ((measurable_pi_apply 0) hB)]
  rfl

private lemma timeAveragedMap_shiftPath_bind_constPathKernel {S : Type*} [MeasurableSpace S]
    (μ : Measure S) (t : ℝ≥0) :
    (μ.bind (constPathKernel S)).timeAveragedMap
        (fun r : ℝ≥0 ↦ shiftPath (S := S) r) t = μ.bind (constPathKernel S) := by
  unfold Measure.timeAveragedMap
  have hshift (u : ℝ≥0) :
      (μ.bind (constPathKernel S)).map (shiftPath (S := S) u) = μ.bind (constPathKernel S) := by
    rw [Measure.map_bind (constPathKernel S).measurable.aemeasurable
      (measurable_shiftPath (S := S) u).aemeasurable]
    congr 1
    funext x
    rw [constPathKernel_apply, Measure.map_dirac' (measurable_shiftPath (S := S) u)]
    rfl
  have hconst : (fun s : ℝ≥0 ↦ (μ.bind (constPathKernel S)).map
      (shiftPath (S := S) (s * t))) = fun _ ↦ μ.bind (constPathKernel S) := by
    funext s
    exact hshift (s * t)
  rw [hconst, Measure.bind_const, Measure.restrict_apply_univ]
  rw [lebesgueNNReal_Icc_zero_one, one_smul]

private lemma isPathLaw_constPathKernel (x : Bool) :
    IsPathLaw (fun _ _ : ℝ≥0 ↦ (Kernel.id : Kernel Bool Bool)) (Measure.dirac x)
      (constPathKernel Bool x) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [constPathKernel_apply]
    infer_instance
  · rw [constPathKernel_apply, Measure.map_dirac' (measurable_pi_apply ⊥)]
  · have hadapted : Adapted (Filtration.piLE (X := fun _ : ℝ≥0 ↦ Bool))
        (fun t (x : ℝ≥0 → Bool) ↦ x t) := fun t ↦
      (measurable_pi_apply (⟨t, le_rfl⟩ : Set.Iic t)).comp
        (comap_measurable (Preorder.restrictLe (π := fun _ : ℝ≥0 ↦ Bool) t))
    refine ⟨hadapted, fun _ _ _ ↦ inferInstance, fun s t _ B hB ↦ ?_⟩
    have heq : ((fun ω : ℝ≥0 → Bool ↦ ω t) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[
        Measure.dirac (fun _ : ℝ≥0 ↦ x)]
        fun _ ↦ B.indicator (fun _ ↦ (1 : ℝ)) x := by
      filter_upwards [ae_eq_dirac' (measurable_pi_apply t)] with ω hω
      change (if ω t ∈ B then (1 : ℝ) else 0) = if x ∈ B then 1 else 0
      rw [show ω t = x from hω]
    rw [constPathKernel_apply]
    change (Measure.dirac (fun _ : ℝ≥0 ↦ x))[
      ((fun ω : ℝ≥0 → Bool ↦ ω t) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) |
        Filtration.piLE (X := fun _ : ℝ≥0 ↦ Bool) s] =ᵐ[_] _
    refine (condExp_congr_ae heq).trans ?_
    rw [condExp_const (Filtration.piLE.le s)]
    filter_upwards [ae_eq_dirac' (measurable_pi_apply s)] with ω hω
    by_cases hx : x ∈ B <;>
      simp [Kernel.id_apply, Measure.real, Measure.dirac_apply' _ hB, hω, Set.indicator, hx]

/-- The motionless Boolean process has trivial exactly invariant path events, but satisfies none of
weak mixing, constancy of harmonic functions, or weak ergodicity. -/
theorem exists_jointInvariants_trivial_and_not_isWeaklyErgodic :
    ∃ (κ : ℝ≥0 → Kernel Bool Bool) (P : Kernel Bool (ℝ≥0 → Bool)), Kernel.IsTransitionSemigroup κ ∧
      (∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (P x)) ∧
      (∀ (μ : Measure Bool) (A : Set (ℝ≥0 → Bool)), IsProbabilityMeasure μ →
        MeasurableSet[MeasurableSpace.jointInvariants (shiftPath : ℝ≥0 → (ℝ≥0 → Bool) → ℝ≥0 → Bool)] A →
          (μ.bind P) A = 0 ∨ (μ.bind P) A = 1) ∧
      (∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ¬ IsWeaklyShiftMixing shiftPath (μ.bind P)) ∧
      (∃ f : Bool → ℝ, (∀ t x, f x = (κ t).transitionOp f x) ∧ ¬ ∃ c, ∀ x, f x = c) ∧
        ¬ IsWeaklyErgodic shiftPath P := by
  classical
  let κ : ℝ≥0 → Kernel Bool Bool := fun _ ↦ Kernel.id
  let P : Kernel Bool (ℝ≥0 → Bool) := constPathKernel Bool
  let _ : IsMarkovKernel P := by
    dsimp [P, constPathKernel]
    infer_instance
  let B : Set (ℝ≥0 → Bool) := {x | x 0 = true}
  have hB : MeasurableSet B :=
    measurableSet_eq_fun (measurable_pi_apply (0 : ℝ≥0)) measurable_const
  have hc : Measurable (fun x : Bool ↦ fun _ : ℝ≥0 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hbind (μ : Measure Bool) : μ.bind P = μ.map (fun x : Bool ↦ fun _ : ℝ≥0 ↦ x) :=
    bind_constPathKernel_eq_map μ
  have hBset : B = {x | x 0 ∈ ({true} : Set Bool)} := by
    ext x
    simp [B]
  have hbind_apply (μ : Measure Bool) : (μ.bind P) B = μ ({true} : Set Bool) := by
    rw [hBset]
    exact bind_constPathKernel_apply_zero μ (measurableSet_singleton true)
  have hbind_dirac (b : Bool) :
      (Measure.dirac b).bind P = Measure.dirac (fun _ : ℝ≥0 ↦ b) := by
    rw [hbind, Measure.map_dirac' hc]
  have havg (μ : Measure Bool) (t : ℝ≥0) :
      (μ.bind P).timeAveragedMap shiftPath t = μ.bind P := by
    exact timeAveragedMap_shiftPath_bind_constPathKernel μ t
  refine ⟨κ, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ inferInstance, rfl, fun _ _ ↦ by simp [κ]⟩
  · intro x
    simpa [κ, P] using isPathLaw_constPathKernel x
  · intro μ A hμ hA
    rw [jointInvariants_shiftPath_nnreal_eq_bot (S := Bool)] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · let _ : IsProbabilityMeasure μ := hμ
      let _ : IsProbabilityMeasure (μ.bind P) := inferInstance
      simp
  · let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
    have hμprob : IsProbabilityMeasure μ := by
      constructor
      simpa [μ] using ENNReal.inv_two_add_inv_two
    refine ⟨μ, hμprob, ?_⟩
    let _ : IsProbabilityMeasure μ := hμprob
    let _ : IsProbabilityMeasure (μ.bind P) := inferInstance
    have hμB : (μ.bind P) B = 2⁻¹ := by
      rw [hbind_apply]
      simp [μ, Measure.smul_apply, Measure.add_apply]
    have hB0 : (μ.bind P) B ≠ 0 := by simp [hμB]
    have hμmeasure : μ.bind P = (2⁻¹ : ℝ≥0∞) •
        (Measure.dirac (fun _ : ℝ≥0 ↦ true) + Measure.dirac (fun _ : ℝ≥0 ↦ false)) := by
      rw [hbind]
      simp only [μ, Measure.map_add _ _ hc, Measure.map_smul _ hc.aemeasurable,
        Measure.map_dirac' hc]
    have hrestrict : (μ.bind P).restrict B =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (fun _ : ℝ≥0 ↦ true) := by
      rw [hμmeasure, Measure.restrict_smul, Measure.restrict_add]
      have htrue : (fun _ : ℝ≥0 ↦ true) ∈ B := by simp [B]
      have hfalse : (fun _ : ℝ≥0 ↦ false) ∉ B := by simp [B]
      rw [restrict_dirac' hB, restrict_dirac' hB, ite_eq_left htrue,
        ite_eq_right hfalse, add_zero]
    have hcond : (μ.bind P)[|B] = Measure.dirac (fun _ : ℝ≥0 ↦ true) := by
      rw [ProbabilityTheory.cond, hrestrict, hμB, smul_smul,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]
    intro hmix
    have hlim := hmix hB hB0
    have hlim' : Tendsto (fun _ : ℝ≥0 ↦ etvDist (μ.bind P)
        (Measure.dirac (fun _ : ℝ≥0 ↦ true))) atTop (𝓝 0) := by
      refine hlim.congr fun t ↦ ?_
      rw [havg, hcond, ← hbind_dirac, havg]
    have hzero : etvDist (μ.bind P) (Measure.dirac (fun _ : ℝ≥0 ↦ true)) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := etvDist (μ.bind P)
        (Measure.dirac (fun _ : ℝ≥0 ↦ true)))) hlim'
    have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist
      (μ := Measure.dirac (fun _ : ℝ≥0 ↦ true)) (ν := μ.bind P) hB
    rw [Measure.dirac_apply_of_mem (by simp [B]), hμB, etvDist_comm, hzero] at hle
    norm_num at hle
  · let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    refine ⟨f, ?_, ?_⟩
    · intro t x
      change f x = (Kernel.id : Kernel Bool Bool).transitionOp f x
      change f x = ∫ y, f y ∂(Kernel.id : Kernel Bool Bool) x
      rw [Kernel.id_apply, integral_dirac' f x (measurable_of_countable f).stronglyMeasurable]
    · rintro ⟨c, hc⟩
      have h := (hc true).trans (hc false).symm
      norm_num [f] at h
  · intro hE
    have hlim := hE (Measure.dirac true) (Measure.dirac false)
    have hlim' : Tendsto (fun _ : ℝ≥0 ↦ etvDist
        (Measure.dirac (fun _ : ℝ≥0 ↦ true)) (Measure.dirac (fun _ : ℝ≥0 ↦ false))) atTop (𝓝 0) := by
      refine hlim.congr fun t ↦ ?_
      rw [havg, havg, hbind_dirac, hbind_dirac]
    have hzero : etvDist (Measure.dirac (fun _ : ℝ≥0 ↦ true))
        (Measure.dirac (fun _ : ℝ≥0 ↦ false)) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds (x := etvDist
        (Measure.dirac (fun _ : ℝ≥0 ↦ true)) (Measure.dirac (fun _ : ℝ≥0 ↦ false)))) hlim'
    have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist
      (μ := Measure.dirac (fun _ : ℝ≥0 ↦ true)) (ν := Measure.dirac (fun _ : ℝ≥0 ↦ false)) hB
    rw [Measure.dirac_apply_of_mem (by simp [B]), Measure.dirac_apply' _ hB,
      Set.indicator_of_notMem (by simp [B]), hzero] at hle
    norm_num at hle

private lemma floor_mul_natCast_eq_of_mem_Ico {n k : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs : s ∈ Set.Ico ((k : ℝ≥0) / (n : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))) :
    ⌊s * (n : ℝ≥0)⌋₊ = k := by
  have hnpos : (0 : ℝ≥0) < n := by exact_mod_cast hn
  apply (Nat.floor_eq_iff zero_le).2
  constructor
  · exact (div_le_iff₀ hnpos).1 hs.1
  · simpa only [Nat.cast_add_one] using (lt_div_iff₀ hnpos).1 hs.2

private lemma mem_Ico_floor_mul_natCast {n : ℕ} (hn : 0 < n) (s : ℝ≥0) :
    s ∈ Set.Ico ((⌊s * (n : ℝ≥0)⌋₊ : ℝ≥0) / (n : ℝ≥0))
      (((⌊s * (n : ℝ≥0)⌋₊ + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) := by
  have hnpos : (0 : ℝ≥0) < n := by exact_mod_cast hn
  constructor
  · exact (div_le_iff₀ hnpos).2 (Nat.floor_le zero_le)
  · rw [lt_div_iff₀ hnpos, Nat.cast_add_one]
    exact Nat.lt_floor_add_one (s * (n : ℝ≥0))

private lemma floor_mul_natCast_lt {n : ℕ} (hn : 0 < n) {s : ℝ≥0}
    (hs : s ∈ Set.Ico 0 1) : ⌊s * (n : ℝ≥0)⌋₊ < n := by
  have hnpos : (0 : ℝ≥0) < n := by exact_mod_cast hn
  apply (Nat.floor_lt zero_le).2
  calc
    s * (n : ℝ≥0) < 1 * (n : ℝ≥0) := mul_lt_mul_of_pos_right hs.2 hnpos
    _ = n := one_mul _

private lemma grid_Ico_subset_unit {n k : ℕ} (hk : k < n) :
    Set.Ico ((k : ℝ≥0) / (n : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ⊆
      Set.Ico 0 1 := by
  have hnpos : (0 : ℝ≥0) < n := by
    have hn : 0 < n := Nat.zero_lt_of_lt hk
    exact_mod_cast hn
  apply Set.Ico_subset_Ico zero_le
  rw [div_le_iff₀ hnpos, one_mul]
  exact_mod_cast Nat.succ_le_of_lt hk

private lemma lebesgueNNReal_grid_Ico {n : ℕ} (hn : 0 < n) (k : ℕ) :
    lebesgueNNReal (Set.Ico ((k : ℝ≥0) / (n : ℝ≥0))
      (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))) = (n : ℝ≥0∞)⁻¹ := by
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
  rw [← ENNReal.coe_sub]
  have hlen : (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0) - (k : ℝ≥0) / (n : ℝ≥0)) =
      (n : ℝ≥0)⁻¹ := by
    rw [← tsub_div, Nat.cast_add_one, add_tsub_cancel_left, one_div]
  rw [hlen, ENNReal.coe_inv (by exact_mod_cast hn.ne'), ENNReal.coe_natCast]

private lemma sum_indicator_floor_mul_natCast {n : ℕ} (hn : 0 < n) (F : ℕ → ℝ≥0∞)
    {s : ℝ≥0} (hs : s ∈ Set.Ico 0 1) :
    F ⌊s * (n : ℝ≥0)⌋₊ = ∑ k ∈ Finset.range n,
      (Set.Ico ((k : ℝ≥0) / (n : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))).indicator
        (fun _ ↦ F k) s := by
  classical
  let k := ⌊s * (n : ℝ≥0)⌋₊
  have hk : k < n := floor_mul_natCast_lt hn hs
  have hmem : s ∈ Set.Ico ((k : ℝ≥0) / (n : ℝ≥0))
      (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) := mem_Ico_floor_mul_natCast hn s
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem hmem]
  · intro b hb hbk
    apply Set.indicator_of_notMem
    intro hsb
    have hfloor := floor_mul_natCast_eq_of_mem_Ico hn hsb
    exact hbk hfloor.symm
  · intro hk'
    exact (hk' (Finset.mem_range.2 hk)).elim

/-- At a positive integer time, the time-averaged law of a discrete-time family is the equally
weighted sum of its laws at the preceding integer times. -/
theorem timeAveragedMap_natFloor_natCast {Ω : Type*} {m : MeasurableSpace Ω} {θ : ℕ → Ω → Ω}
    (hθ : ∀ k, Measurable (θ k)) (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) :
    P.timeAveragedMap (fun s ↦ θ ⌊s⌋₊) n = (n : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range n, P.map (θ k) := by
  classical
  have hfloor : Measurable fun s : ℝ≥0 ↦ ⌊s * (n : ℝ≥0)⌋₊ :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  have hmeas : Measurable fun s : ℝ≥0 ↦ P.map (θ ⌊s * (n : ℝ≥0)⌋₊) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp only [Measure.map_apply (hθ _) hA]
    have hnat : Measurable (fun k : ℕ ↦ P (θ k ⁻¹' A)) := measurable_from_nat
    exact hnat.comp hfloor
  refine Measure.ext fun A hA ↦ ?_
  unfold Measure.timeAveragedMap
  rw [Measure.bind_apply hA hmeas.aemeasurable]
  simp only [Measure.map_apply (hθ _) hA, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  let F : ℕ → ℝ≥0∞ := fun k ↦ P (θ k ⁻¹' A)
  change (∫⁻ s in Set.Icc 0 1, F ⌊s * (n : ℝ≥0)⌋₊ ∂lebesgueNNReal) =
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, F k
  rw [setLIntegral_congr (Ico_ae_eq_Icc'
    (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton (1 : ℝ≥0))).symm]
  have hcongr : (fun s : ℝ≥0 ↦ F ⌊s * (n : ℝ≥0)⌋₊) =ᵐ[lebesgueNNReal.restrict (Set.Ico 0 1)]
      fun s ↦ ∑ k ∈ Finset.range n,
        (Set.Ico ((k : ℝ≥0) / (n : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))).indicator
          (fun _ ↦ F k) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with s hs
    exact sum_indicator_floor_mul_natCast hn F hs
  rw [lintegral_congr_ae hcongr, lintegral_finsetSum _
    (fun k _ ↦ measurable_const.indicator measurableSet_Ico)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range n) :
      (∫⁻ s in Set.Ico 0 1,
        (Set.Ico ((k : ℝ≥0) / (n : ℝ≥0)) (((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0))).indicator
          (fun _ ↦ F k) s ∂lebesgueNNReal) = (n : ℝ≥0∞)⁻¹ * F k := by
    rw [setLIntegral_indicator measurableSet_Ico,
      Set.inter_eq_left.2 (grid_Ico_subset_unit (Finset.mem_range.1 hk)), setLIntegral_const,
      lebesgueNNReal_grid_Ico hn, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum]

end Kallenberg.Internal.ErgodicTheory

