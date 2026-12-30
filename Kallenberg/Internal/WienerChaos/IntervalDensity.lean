/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.WienerChaos.BoxTests
public import Kallenberg.Internal.WienerChaos.ProductKernels
import all Kallenberg.Internal.WienerChaos.ProductKernels
public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fin.SuccPred
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Hausdorff

/-! # Auxiliary results: Disjoint boxes cover almost all tuples

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal TensorProduct

namespace Kallenberg.Internal.WienerChaos

local instance intervalDensityIsFiniteMeasure : IsFiniteMeasure unitIntervalMeasure := by
  unfold unitIntervalMeasure
  infer_instance

local instance intervalDensityNullSingletonClass : NullSingletonClass unitIntervalMeasure := by
  unfold unitIntervalMeasure
  infer_instance

/-- Orthogonality to the elementary kernels gives zero integral over every box whose sides are
pairwise disjoint measurable subsets of `[0, 1]`. -/
private theorem integral_pi_eq_zero
    (n : ℕ) {Z : HilbertTensorPower (Lp ℝ 2 unitIntervalMeasure) n}
    (hZ : Z ∈ (elementaryKernelSubmodule n)ᗮ)
    (A : Fin n → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hsub : ∀ i, A i ⊆ Set.Icc (0 : ℝ) 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hfin : ∀ i, unitIntervalMeasure (A i) ≠ ∞) :
    ∫ x in Set.univ.pi A,
      (hilbertTensorPowerLinearIsometryEquivLp (μ := unitIntervalMeasure) n Z :
        (Fin n → ℝ) → ℝ) x
        ∂Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure) = 0 := by
  let ν := Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure)
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := unitIntervalMeasure) n
  let z := e Z
  let h : Fin n → Lp ℝ 2 unitIntervalMeasure :=
    fun i => indicatorConstLp 2 (hA i) (hfin i) (1 : ℝ)
  have hmem : pureTensor h ∈ elementaryKernelSubmodule n := by
    refine Submodule.subset_span ?_
    exact ⟨A, hA, hsub, hdisj, hfin, rfl⟩
  have horth : inner ℝ (pureTensor h) Z = 0 :=
    Submodule.inner_right_of_mem_orthogonal hmem hZ
  have horth_e : inner ℝ (e (pureTensor h)) z = 0 := by
    rw [e.inner_map_map]
    exact horth
  have hfin_pi : ν (Set.univ.pi A) ≠ ∞ :=
    measure_univ_pi_ne_top (μ := unitIntervalMeasure) A hfin
  have hcoe : e (pureTensor h) =ᵐ[ν] (Set.univ.pi A).indicator (fun _ => (1 : ℝ)) := by
    refine (hilbertTensorPowerLinearIsometryEquivLp_pureTensor
      (μ := unitIntervalMeasure) n h).trans ?_
    exact ProductKernels.indicators A hA hfin
  have hind_eq :
      e (pureTensor h) = indicatorConstLp 2 (MeasurableSet.univ_pi hA) hfin_pi (1 : ℝ) := by
    apply Lp.ext
    exact hcoe.trans (indicatorConstLp_coeFn (μ := ν) (p := 2)
      (hs := MeasurableSet.univ_pi hA) (hμs := hfin_pi) (c := (1 : ℝ))).symm
  calc
    (∫ x in Set.univ.pi A, (e Z : (Fin n → ℝ) → ℝ) x ∂ν)
        = inner ℝ (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hfin_pi (1 : ℝ)) z := by
          rw [L2.inner_indicatorConstLp_one]
    _ = inner ℝ (e (pureTensor h)) z := by rw [hind_eq]
    _ = 0 := horth_e

/-- A function orthogonal to the elementary kernels vanishes almost everywhere on every box whose
sides are pairwise disjoint measurable subsets of `[0, 1]`. -/
private theorem ae_eq_zero_on_disjoint_box
    (n : ℕ) {Z : HilbertTensorPower (Lp ℝ 2 unitIntervalMeasure) n}
    (hZ : Z ∈ (elementaryKernelSubmodule n)ᗮ)
    (C : Fin n → Set ℝ) (hC : ∀ i, MeasurableSet (C i))
    (hsub : ∀ i, C i ⊆ Set.Icc (0 : ℝ) 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hfin : ∀ i, unitIntervalMeasure (C i) ≠ ∞) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure),
      x ∈ Set.univ.pi C →
        (hilbertTensorPowerLinearIsometryEquivLp (μ := unitIntervalMeasure) n Z :
          (Fin n → ℝ) → ℝ) x = 0 := by
  let ν := Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure)
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := unitIntervalMeasure) n
  let z := e Z
  have hi : IntegrableOn (z : (Fin n → ℝ) → ℝ) (Set.univ.pi C) ν := by
    have hfin_pi : ν (Set.univ.pi C) ≠ ∞ :=
      measure_univ_pi_ne_top (μ := unitIntervalMeasure) C hfin
    have : IsFiniteMeasure (ν.restrict (Set.univ.pi C)) :=
      isFiniteMeasure_restrict.mpr hfin_pi
    have hmem : MemLp (z : (Fin n → ℝ) → ℝ) 2 (ν.restrict (Set.univ.pi C)) :=
      (Lp.memLp z).restrict (Set.univ.pi C)
    exact MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hmem
  have hzero : z =ᵐ[ν.restrict (Set.univ.pi C)] 0 := by
    refine BoxTests.local_zero (μ := unitIntervalMeasure) (n := n)
      (f := (z : (Fin n → ℝ) → ℝ)) C hC hi ?_
    intro A hA hsubA
    exact integral_pi_eq_zero n hZ A hA
      (fun i => (hsubA i).trans (hsub i))
      (fun i j hij => (hdisj i j hij).mono (hsubA i) (hsubA j))
      (fun i => ne_top_of_le_ne_top (hfin i) (measure_mono (hsubA i)))
  exact (ae_restrict_iff' (MeasurableSet.univ_pi hC)).mp hzero

/-- Almost every tuple in the product of Lebesgue measure on `[0, 1]` has all coordinates in
`[0, 1]`. -/
private theorem ae_mem_Icc (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure),
      ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : ∀ᵐ s ∂unitIntervalMeasure, s ∈ Set.Icc (0 : ℝ) 1 := by
    unfold unitIntervalMeasure
    exact ae_restrict_mem measurableSet_Icc
  refine Filter.eventually_all.mpr fun i => ?_
  exact (Measure.quasiMeasurePreserving_eval
    (μ := fun _ : Fin n ↦ unitIntervalMeasure) i).ae hmem

/-- For a measure without atoms on `ℝ`, distinct coordinates of a tuple are almost everywhere
distinct. -/
private theorem ae_eval_ne_eval_succ {n : ℕ} {μ : Measure ℝ}
    [NullSingletonClass μ] [SigmaFinite μ]
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∀ᵐ x : Fin (n + 1) → ℝ ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ), x i ≠ x j := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) ↦ μ) i
  have hmeas : MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1 ≠ z.2 k} := by
    have h1 : Measurable (fun z : ℝ × (Fin n → ℝ) => z.1) := measurable_fst
    have h2 : Measurable (fun z : ℝ × (Fin n → ℝ) => z.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact (measurableSet_eq_fun h1 h2).compl
  have hprod :
      ∀ᵐ z ∂(μ.prod (Measure.pi fun _ : Fin n => μ)), z.1 ≠ z.2 k := by
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards with s
    exact (Measure.ae_eval_ne (μ := fun _ : Fin n => μ) k s).mono fun y hy => Ne.symm hy
  filter_upwards [hmp.quasiMeasurePreserving.ae hprod] with x hx h
  have h1 : (e x).1 = x i := rfl
  have h2 : (e x).2 k = x j := by
    change x (i.succAbove k) = x j
    rw [hk]
  rw [h1, h2] at hx
  exact hx h

/-- For a measure without atoms on `ℝ`, distinct coordinates of a tuple are almost everywhere
distinct. -/
private theorem ae_eval_ne_eval {n : ℕ} {μ : Measure ℝ}
    [NullSingletonClass μ] [SigmaFinite μ]
    {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ μ), x i ≠ x j := by
  cases n with
  | zero => exact (hij (Subsingleton.elim i j)).elim
  | succ m => exact ae_eval_ne_eval_succ hij

/-- Almost every tuple in the product of Lebesgue measure on `[0, 1]` is injective. -/
private theorem ae_injective (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure),
      Function.Injective x := by
  have h : ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure),
      ∀ i j, i ≠ j → x i ≠ x j := by
    refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun x => by simp [hij]
    · exact (ae_eval_ne_eval (μ := unitIntervalMeasure) hij).mono fun _ hx _ => hx
  filter_upwards [h] with x hx
  exact Function.injective_iff_pairwise_ne.mpr hx

/-- [kallenberg2021], Lemma 14.23: finite linear combinations of pure tensors of disjoint indicator
sets are dense in every Hilbert tensor power of `L²([0, 1], λ)`. -/
theorem elementaryKernelSubmodule_dense (n : ℕ) :
    (elementaryKernelSubmodule n).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff]
  rw [Submodule.eq_bot_iff]
  intro Z hZ
  let ν := Measure.pi (fun _ : Fin n ↦ unitIntervalMeasure)
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := unitIntervalMeasure) n
  let ι := Fin n → ↥(TopologicalSpace.countableBasis ℝ)
  let C : ι → Fin n → Set ℝ := fun b i => (b i : Set ℝ) ∩ Set.Icc (0 : ℝ) 1
  have hCmeas : ∀ b i, MeasurableSet (C b i) := by
    intro b i
    exact ((isBasis_countableBasis ℝ).isOpen (b i).2).measurableSet.inter measurableSet_Icc
  have hCsub : ∀ b i, C b i ⊆ Set.Icc (0 : ℝ) 1 := fun _ _ => Set.inter_subset_right
  have hCfin : ∀ b i, unitIntervalMeasure (C b i) ≠ ∞ := fun b i =>
    measure_ne_top unitIntervalMeasure (C b i)
  have hbox_ae : ∀ b : ι,
      ∀ᵐ x : Fin n → ℝ ∂ν,
        (Pairwise fun i j => Disjoint (C b i) (C b j)) →
          x ∈ Set.univ.pi (C b) →
            (e Z : (Fin n → ℝ) → ℝ) x = 0 := by
    intro b
    by_cases hdisj : Pairwise fun i j => Disjoint (C b i) (C b j)
    · have hae := ae_eq_zero_on_disjoint_box n hZ (C b) (hCmeas b) (hCsub b)
        (fun i j hij => hdisj hij) (hCfin b)
      filter_upwards [hae] with x hx _ hmem
      exact hx hmem
    · exact Filter.Eventually.of_forall fun x hdisj' => (hdisj hdisj').elim
  have : Countable ↥(TopologicalSpace.countableBasis ℝ) :=
    TopologicalSpace.countable_countableBasis ℝ
  have hbox_all : ∀ᵐ x : Fin n → ℝ ∂ν, ∀ b : ι,
      (Pairwise fun i j => Disjoint (C b i) (C b j)) →
        x ∈ Set.univ.pi (C b) →
          (e Z : (Fin n → ℝ) → ℝ) x = 0 :=
    ae_all_iff.mpr hbox_ae
  have hgood : ∀ᵐ x : Fin n → ℝ ∂ν,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧ Function.Injective x ∧
        (∀ b : ι,
          (Pairwise fun i j => Disjoint (C b i) (C b j)) →
            x ∈ Set.univ.pi (C b) →
              (e Z : (Fin n → ℝ) → ℝ) x = 0) :=
    (ae_mem_Icc n).and ((ae_injective n).and hbox_all)
  have hzero_ae : (e Z : (Fin n → ℝ) → ℝ) =ᵐ[ν] 0 := by
    filter_upwards [hgood] with x hx
    obtain ⟨hxcoord, hxinj, hbox⟩ := hx
    have hnhds_disj : Pairwise fun i j : Fin n => Disjoint (nhds (x i)) (nhds (x j)) := by
      intro i j hij
      exact disjoint_nhds_nhds.mpr (fun h => hij (hxinj h))
    obtain ⟨s, hs_mem, hs_disj⟩ :=
      Pairwise.exists_mem_filter_of_disjoint (l := fun i : Fin n => nhds (x i)) hnhds_disj
    have hU : ∀ i : Fin n, ∃ t ∈ TopologicalSpace.countableBasis ℝ,
        x i ∈ t ∧ t ⊆ s i := fun i =>
      (isBasis_countableBasis ℝ).mem_nhds_iff.mp (hs_mem i)
    choose U hU_mem hU_x hU_sub using hU
    let b : ι := fun i => ⟨U i, hU_mem i⟩
    have hdisj_b : Pairwise fun i j => Disjoint (C b i) (C b j) := by
      intro i j hij
      have hdisj_s : Disjoint (s i) (s j) := hs_disj hij
      have hdisj_U : Disjoint (U i) (U j) := hdisj_s.mono (hU_sub i) (hU_sub j)
      exact hdisj_U.mono (fun _ h => h.1) (fun _ h => h.1)
    have hmem_b : x ∈ Set.univ.pi (C b) :=
      Set.mem_univ_pi.mpr fun i => ⟨hU_x i, hxcoord i⟩
    exact hbox b hdisj_b hmem_b
  have hz0 : e Z = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hzero_ae
  exact e.injective (by simpa using hz0)

end Kallenberg.Internal.WienerChaos
