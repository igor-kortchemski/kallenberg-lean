/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.MalliavinCalculus.OrderChambers
public import Kallenberg.Internal.WienerChaos.BoxTests
public import Kallenberg.Internal.WienerChaos.ProductKernels
-- `import all` for the private `measure_univ_pi_ne_top`
import all Kallenberg.Internal.WienerChaos.ProductKernels
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Bases

/-! # Auxiliary results: Density of disjoint boxes in the simplex

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

local notation "L" => lebesgueNNReal
local notation "πₗ" n:max => Measure.pi fun _ : Fin n ↦ lebesgueNNReal

/-- The sides of a nonempty box contained in the strictly ordered simplex are pairwise disjoint. -/
private theorem SimplexBoxes.disjoint_sides {n : ℕ} {D : Fin n → Set ℝ≥0} {x : Fin n → ℝ≥0}
    (hx : x ∈ Set.univ.pi D) (hD : Set.univ.pi D ⊆ {x | StrictMono x}) :
    Pairwise (fun i j ↦ Disjoint (D i) (D j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro c hci hcj
  have hmem : Function.update (Function.update x i c) j c ∈ Set.univ.pi D := by
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simpa using hcj
    · by_cases hki : k = i
      · subst hki
        simpa [Function.update_of_ne hkj] using hci
      · simpa [Function.update_of_ne hkj, Function.update_of_ne hki] using hx k (Set.mem_univ k)
  have hs : StrictMono (Function.update (Function.update x i c) j c) := hD hmem
  apply hij
  apply hs.injective
  simp [Function.update_of_ne hij]

/-- Every ordered tuple with coordinates in `A` lies in a box contained in the ordered simplex,
whose sides are the traces on `A` of a set of the countable basis and of a spanning set. -/
private theorem SimplexBoxes.exists_box {n : ℕ} {A : Set ℝ≥0} {x : Fin n → ℝ≥0}
    (hx : StrictMono x) (hA : ∀ i, x i ∈ A) :
    ∃ k : Fin n → ↥(countableBasis ℝ≥0) × ℕ,
      x ∈ Set.univ.pi (fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) ∧
      Set.univ.pi (fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) ⊆
        {x | StrictMono x} := by
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp (OrderChambers.open_simplex n) x hx
  have hU : ∀ i, ∃ t ∈ countableBasis ℝ≥0, x i ∈ t ∧ t ⊆ u i := fun i ↦
    (isBasis_countableBasis ℝ≥0).mem_nhds_iff.mp ((hu i).1.mem_nhds (hu i).2)
  choose t ht hxt htu using hU
  have hm : ∀ i, ∃ m, x i ∈ spanningSets L m := fun i ↦ by
    have : x i ∈ ⋃ m, spanningSets L m := by
      rw [iUnion_spanningSets]
      exact Set.mem_univ _
    exact Set.mem_iUnion.mp this
  choose m hm using hm
  refine ⟨fun i ↦ (⟨t i, ht i⟩, m i), fun i _ ↦ ⟨⟨hxt i, hA i⟩, hm i⟩, ?_⟩
  exact fun y hy ↦ hsub fun i hi ↦ htu i (hy i hi).1.1

/-- A closed subspace of `L²` of the product Lebesgue measure on `ℝ≥0^n` contains every square
integrable function supported by the strictly ordered tuples with coordinates in `A`, as soon as it
contains the indicators of the boxes of finite measure that are contained in the ordered simplex and
have pairwise disjoint sides in `A`. -/
theorem SimplexBoxes.dense {n : ℕ} (A : Set ℝ≥0) (hA : MeasurableSet A)
    (K : Submodule ℝ (Lp ℝ 2 (πₗ n))) (hK : IsClosed (K : Set (Lp ℝ 2 (πₗ n))))
    (hb : ∀ (D : Fin n → Set ℝ≥0) (hm : ∀ i, MeasurableSet (D i))
      (_hf : ∀ i, L (D i) ≠ ∞) (hp : (πₗ n) (Set.univ.pi D) ≠ ∞), (∀ i, D i ⊆ A) →
      Pairwise (fun i j ↦ Disjoint (D i) (D j)) → Set.univ.pi D ⊆ {x | StrictMono x} →
      indicatorConstLp 2 (MeasurableSet.univ_pi hm) hp (1 : ℝ) ∈ K)
    {f : (Fin n → ℝ≥0) → ℝ} (hf : MemLp f 2 (πₗ n))
    (hs : ∀ᵐ x ∂πₗ n, f x ≠ 0 → StrictMono x ∧ ∀ i, x i ∈ A) : hf.toLp f ∈ K := by
  rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    Submodule.mem_orthogonal]
  intro z hz
  -- the integral of `z` vanishes on every box of the ordered simplex with sides in `A`
  have hint : ∀ D : Fin n → Set ℝ≥0, (∀ i, MeasurableSet (D i)) → (∀ i, L (D i) ≠ ∞) →
      (∀ i, D i ⊆ A) → Set.univ.pi D ⊆ {x | StrictMono x} →
      ∫ x in Set.univ.pi D, z x ∂πₗ n = 0 := by
    intro D hm hfin hDA hD
    rcases (Set.univ.pi D).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · rw [he, Measure.restrict_empty, integral_zero_measure]
    · have hp : (πₗ n) (Set.univ.pi D) ≠ ∞ :=
        Internal.WienerChaos.measure_univ_pi_ne_top D hfin
      rw [← L2.inner_indicatorConstLp_one (𝕜 := ℝ) (MeasurableSet.univ_pi hm) hp z]
      exact Submodule.inner_right_of_mem_orthogonal
        (hb D hm hfin hp hDA (SimplexBoxes.disjoint_sides hx hD) hD) hz
  -- hence `z` vanishes almost everywhere on each of the countably many candidate boxes
  have hbox : ∀ᵐ x ∂πₗ n, ∀ k : Fin n → ↥(countableBasis ℝ≥0) × ℕ,
      Set.univ.pi (fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) ⊆
        {x | StrictMono x} →
      x ∈ Set.univ.pi (fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) → z x = 0 := by
    rw [ae_all_iff]
    intro k
    by_cases hD : Set.univ.pi (fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) ⊆
        {x | StrictMono x}
    swap
    · exact Eventually.of_forall fun _ h ↦ absurd h hD
    have hm : ∀ i, MeasurableSet (((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) := fun i ↦
      ((isOpen_of_mem_countableBasis (k i).1.2).measurableSet.inter hA).inter
        (measurableSet_spanningSets L _)
    have hfin : ∀ i, L (((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2) ≠ ∞ := fun i ↦
      ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top L _)).ne
    have hfinite : IsFiniteMeasure ((πₗ n).restrict
        (Set.univ.pi fun i ↦ ((k i).1 : Set ℝ≥0) ∩ A ∩ spanningSets L (k i).2)) :=
      isFiniteMeasure_restrict.mpr (Internal.WienerChaos.measure_univ_pi_ne_top _ hfin)
    have hzero := WienerChaos.BoxTests.local_zero (μ := L) (f := z) _ hm
      (((Lp.memLp z).mono_measure Measure.restrict_le_self).integrable one_le_two)
      fun E hE hsub ↦ hint E hE
        (fun i ↦ ((measure_mono (hsub i)).trans_lt (hfin i).lt_top).ne)
        (fun i ↦ (hsub i).trans (Set.inter_subset_left.trans Set.inter_subset_right))
        ((Set.pi_mono fun i _ ↦ hsub i).trans hD)
    filter_upwards [(ae_restrict_iff' (MeasurableSet.univ_pi hm)).mp hzero] with x hx _ hxD
    exact hx hxD
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hbox, hs, hf.coeFn_toLp] with x hx hsx hfx
  by_cases h0 : f x = 0
  · simp [hfx, h0]
  · obtain ⟨hmono, hxA⟩ := hsx h0
    obtain ⟨k, hk, hD⟩ := SimplexBoxes.exists_box hmono hxA
    simp [hx k hD hk]

end Kallenberg.Internal.MalliavinCalculus
