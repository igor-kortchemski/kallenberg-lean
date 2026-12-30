/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.ParticleSystems.ClusterMarks
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.JumpProcess.BranchingKernel
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Counting offspring with multiplicities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

/-- Check of `clusterStepKernel`: from a point measure with `k` points, the size of the next
generation has the law `bienaymeKernel β k`. -/
theorem map_clusterStepKernel_eq_bienaymeKernel {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ν : Kernel S (Measure S)}
    [IsMarkovKernel ν] {β : Measure ℕ} (hβ : ∀ s, (ν s).map (fun μ ↦ μ Set.univ) = β.map fun k : ℕ ↦ (k : ℝ≥0∞)) {μ : Measure S} (hμ : μ.IsPointMeasure)
    {k : ℕ} (hk : μ Set.univ = k) :
    (clusterStepKernel ν μ).map (fun μ' ↦ μ' Set.univ) = (bienaymeKernel β k).map fun j : ℕ ↦ (j : ℝ≥0∞) := by
  -- Decompose the point measure as a countable sum of Dirac masses.
  obtain ⟨ι, hι, s, hs⟩ :=
    Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure
      (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hμ) hμ
  have : Countable ι := hι
  -- Count the points: the total mass `k` is the cardinality of `ι`.
  have hk_sum : (Measure.sum fun i ↦ Measure.dirac (s i)) Set.univ = (k : ℝ≥0∞) := by
    rw [hs]
    exact hk
  have hcard_enn : ((Set.univ : Set ι).encard : ℝ≥0∞) = (k : ℝ≥0∞) := by
    have h := Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard (S := S) s (B := Set.univ)
      MeasurableSet.univ
    rw [hk_sum] at h
    simpa using h.symm
  have hne_top : (Set.univ : Set ι).encard ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top] at hcard_enn
    exact (by simp : (k : ℝ≥0∞) ≠ ⊤) hcard_enn.symm
  have hfin : (Set.univ : Set ι).Finite := Set.encard_ne_top_iff.mp hne_top
  have : Finite ι := Set.finite_univ_iff.mp hfin
  let : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = k := by
    have h := hcard_enn
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  -- Apply the decomposition to the cluster step kernel.
  have hsbf : (Measure.sum fun i ↦ Measure.dirac (s i)).IsBoundedlyFinite := by
    rw [hs]
    exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hμ
  have hstep := clusterStepKernel_sum_dirac (ν := ν) (s := s) hsbf
  rw [← hs, hstep]
  let P : Measure (ι → Measure S) := Measure.infinitePi fun i ↦ ν (s i)
  let c : ℕ → ℝ≥0∞ := fun j ↦ (j : ℝ≥0∞)
  let g : ℝ≥0∞ → ℕ := fun x ↦ ⌊x.toReal⌋₊
  let e : Measure S → ℝ≥0∞ := fun m ↦ m Set.univ
  let ξ : ι → (ι → Measure S) → ℕ := fun i χ ↦ g (e (χ i))
  change ((P.map fun χ : ι → Measure S ↦ Measure.sum χ).map fun μ' : Measure S ↦ μ' Set.univ)
    = (bienaymeKernel β k).map c
  -- Measurability of the various maps.
  have he_meas : Measurable e := Measure.measurable_coe MeasurableSet.univ
  have hc_meas : Measurable c := measurable_of_countable c
  have hg_meas : Measurable g := Nat.measurable_floor.comp ENNReal.measurable_toReal
  have hS_meas : Measurable (fun χ : ι → Measure S ↦ Measure.sum χ) :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum fun i => measurable_pi_apply i
  -- The decoding floor inverts the natural-number cast.
  have hgc : ∀ j : ℕ, g (c j) = j := by
    intro j
    simp [g, c, ENNReal.toReal_natCast, Nat.floor_natCast]
  have hrange_meas : MeasurableSet (Set.range c) :=
    (Set.countable_range c).measurableSet
  have hpre : ∀ m : Measure S, c (g (e m)) = e m ↔ e m ∈ Set.range c := by
    intro m
    constructor
    · intro h
      exact ⟨g (e m), h⟩
    · rintro ⟨j, hj⟩
      rw [← hj, hgc j]
  have hset_eq : {m : Measure S | c (g (e m)) = e m} = e ⁻¹' Set.range c := by
    ext m
    exact hpre m
  have hset_ne : {m : Measure S | c (g (e m)) ≠ e m} = e ⁻¹' (Set.range c)ᶜ := by
    ext m
    simp [Set.mem_preimage, hpre m]
  have heq_meas : MeasurableSet {m : Measure S | c (g (e m)) = e m} := by
    rw [hset_eq]
    exact he_meas hrange_meas
  have hne_meas : MeasurableSet {m : Measure S | c (g (e m)) ≠ e m} := by
    rw [hset_ne]
    exact he_meas hrange_meas.compl
  -- Under each `ν (s i)`, the decoded mass casts back almost surely.
  have hzero_i (i : ι) : (ν (s i)) {m : Measure S | c (g (e m)) ≠ e m} = 0 := by
    rw [hset_ne]
    calc (ν (s i)) (e ⁻¹' (Set.range c)ᶜ)
        = ((ν (s i)).map e) (Set.range c)ᶜ :=
            (Measure.map_apply he_meas hrange_meas.compl).symm
      _ = (β.map c) (Set.range c)ᶜ := by
            rw [show (ν (s i)).map e = β.map c from hβ (s i)]
      _ = β (c ⁻¹' (Set.range c)ᶜ) := Measure.map_apply hc_meas hrange_meas.compl
      _ = 0 := by
            have hpre_range : c ⁻¹' (Set.range c)ᶜ = ∅ := by
              ext j
              simp
            rw [hpre_range, measure_empty]
  have hae_i (i : ι) : ∀ᵐ χ ∂P, c (g (e (χ i))) = e (χ i) := by
    have h : ∀ᵐ m ∂(ν (s i)), c (g (e m)) = e m := by
      rw [ae_iff]
      exact hzero_i i
    rw [← Measure.infinitePi_map_eval (fun i ↦ ν (s i)) i] at h
    exact (ae_map_iff (μ := P) (f := fun χ : ι → Measure S ↦ χ i)
      (measurable_pi_apply i).aemeasurable heq_meas).1 h
  have hae : ∀ᵐ χ ∂P, ∀ i : ι, c (g (e (χ i))) = e (χ i) :=
    Filter.eventually_all.2 hae_i
  have hae_sum : ∀ᵐ χ ∂P, (∑ i, χ i Set.univ) = ((∑ i, ξ i χ : ℕ) : ℝ≥0∞) := by
    filter_upwards [hae] with χ hχ
    calc ∑ i, χ i Set.univ = ∑ i, ((ξ i χ : ℕ) : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (hχ i).symm
      _ = ((∑ i, ξ i χ : ℕ) : ℝ≥0∞) :=
          (Nat.cast_sum Finset.univ (fun i ↦ ξ i χ)).symm
  have hξ_meas (i : ι) : Measurable (ξ i) :=
    hg_meas.comp (he_meas.comp (measurable_pi_apply i))
  -- Each decoded coordinate has law `β`.
  have hξ_law (i : ι) : P.map (ξ i) = β := by
    have h1 : P.map (ξ i) = (ν (s i)).map (g ∘ e) := by
      calc P.map (ξ i)
          = (P.map (fun χ : ι → Measure S ↦ χ i)).map (g ∘ e) := by
              rw [Measure.map_map (hg_meas.comp he_meas) (measurable_pi_apply i)]
              rfl
        _ = (ν (s i)).map (g ∘ e) := by
              rw [Measure.infinitePi_map_eval (fun i ↦ ν (s i)) i]
    calc P.map (ξ i)
        = (ν (s i)).map (g ∘ e) := h1
      _ = ((ν (s i)).map e).map g := (Measure.map_map hg_meas he_meas).symm
      _ = (β.map c).map g := by
            rw [show (ν (s i)).map e = β.map c from hβ (s i)]
      _ = β.map (g ∘ c) := Measure.map_map hg_meas hc_meas
      _ = β := by
            rw [show g ∘ c = id from funext hgc, Measure.map_id]
  -- The coordinates are independent under the infinite product.
  have hξ_ind : iIndepFun ξ P := by
    have h := iIndepFun_infinitePi (P := fun i ↦ ν (s i))
      (X := fun (i : ι) (m : Measure S) ↦ g (e m))
      (fun _ ↦ hg_meas.comp he_meas)
    simpa [ξ, P] using h
  -- The decoded total has the law of a sum of `k` independent copies of `β`.
  have hsum_law : P.map (fun χ : ι → Measure S ↦ ∑ i, ξ i χ) = β.convPower k := by
    have h := Kallenberg.Internal.JumpProcess.map_finsetSum_eq_convPower
      (ν := β) (P := P) (ξ := ξ)
      (fun i ↦ (hξ_meas i).aemeasurable) hξ_law hξ_ind Finset.univ
    simpa [Finset.card_univ, hcard] using h
  -- Assemble the pushforward identities.
  calc ((P.map fun χ : ι → Measure S ↦ Measure.sum χ).map fun μ' : Measure S ↦ μ' Set.univ)
      = P.map (fun χ : ι → Measure S ↦ (Measure.sum χ) Set.univ) := by
          rw [Measure.map_map he_meas hS_meas]
          rfl
    _ = P.map (fun χ : ι → Measure S ↦ ∑ i, χ i Set.univ) := by
          congr 1
          funext χ
          rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    _ = P.map (fun χ : ι → Measure S ↦ ((∑ i, ξ i χ : ℕ) : ℝ≥0∞)) :=
          Measure.map_congr hae_sum
    _ = (P.map (fun χ : ι → Measure S ↦ ∑ i, ξ i χ)).map c := by
          rw [Measure.map_map hc_meas
            (Finset.measurable_sum Finset.univ fun i _ ↦ hξ_meas i)]
          rfl
    _ = (β.convPower k).map c := by rw [hsum_law]
    _ = (bienaymeKernel β k).map c := by
          rw [Kallenberg.Internal.JumpProcess.bienaymeKernel_apply]

end Kallenberg.Internal.ParticleSystems
