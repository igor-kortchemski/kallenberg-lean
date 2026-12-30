/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Markov.Definitions
public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.Internal.MalliavinCalculus.SectionProjection
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
import Kallenberg.Internal.MalliavinCalculus.AmbientProjection
import Kallenberg.Internal.MalliavinCalculus.KernelSections
import Kallenberg.Internal.MalliavinCalculus.KernelPermutation
import Kallenberg.WienerChaos.ChaosExpansion
import Kallenberg.WienerChaos.WickIntegrals
import Kallenberg.WienerChaos.TensorKernels
import Kallenberg.Internal.WienerChaos.GramLift
import Kallenberg.Internal.WienerChaos.PureSpan
import Kallenberg.Internal.WienerChaos.KernelContraction
import Kallenberg.Internal.WienerChaos.SymmetricSeries
import Kallenberg.Internal.WienerChaos.WienerIsometry
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.OuterMeasure.AE

/-! # Auxiliary results: Past support of chaos kernels

These lemmas describe the past support of the kernels of adapted processes used in
`Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus.PastKernels

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {μ : Measure ℝ≥0} [SigmaFinite μ] {ζ : Lp ℝ 2 μ → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}

private noncomputable def pastSubmodule (μ : Measure ℝ≥0) (r : ℝ≥0) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {h | h =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0}
  zero_mem' := by
    change (0 : Lp ℝ 2 μ) =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0
    filter_upwards [(Lp.coeFn_zero (p := 2) (μ := μ) (E := ℝ)).restrict] with x hx
    exact hx
  add_mem' {a b} ha hb := by
    change ((a : Lp ℝ 2 μ) + (b : Lp ℝ 2 μ) : Lp ℝ 2 μ) =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0
    filter_upwards [(Lp.coeFn_add (a : Lp ℝ 2 μ) (b : Lp ℝ 2 μ)).restrict, ha, hb] with x hsum hx hy
    rw [hsum, Pi.add_apply, hx, hy]; simp
  smul_mem' c {a} ha := by
    change c • (a : Lp ℝ 2 μ) =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0
    filter_upwards [(Lp.coeFn_smul c (a : Lp ℝ 2 μ)).restrict, ha] with x hsum hx
    rw [hsum, Pi.smul_apply, hx]; simp

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private lemma iso_sub (hζ : IsIsonormal ζ P) (r : ℝ≥0) :
    IsIsonormal (fun h : pastSubmodule μ r ↦ ζ (h : Lp ℝ 2 μ)) P where
  isGaussianProcess := hζ.isGaussianProcess.comp_right Subtype.val
  integral_eval := fun h ↦ hζ.integral_eval h.1
  covariance_eval := fun h k ↦ by
    simpa only [Submodule.coe_inner] using hζ.covariance_eval h.1 k.1

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private lemma processMeasurableSpace_eq (r : ℝ≥0) :
    processMeasurableSpace (fun h : pastSubmodule μ r ↦ ζ (h : Lp ℝ 2 μ)) =
      supportedGaussianMeasurableSpace μ ζ (Set.Iic r) := by
  apply le_antisymm
  · refine iSup_le fun h ↦ ?_
    exact le_iSup₂ (f := fun (g : Lp ℝ 2 μ) (_ : g =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0) ↦
      MeasurableSpace.comap (ζ g) inferInstance) h.1 h.2
  · refine iSup_le fun h ↦ iSup_le fun hh ↦ ?_
    unfold processMeasurableSpace
    exact le_iSup (fun x : pastSubmodule μ r ↦
      MeasurableSpace.comap ((fun y : pastSubmodule μ r ↦ ζ (y : Lp ℝ 2 μ)) x) inferInstance)
      ⟨h, hh⟩

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private lemma wickProduct_subtype (k : ℕ) (r : ℝ≥0)
    (h : Fin k → pastSubmodule μ r) (ω : Ω) :
    wickProduct (fun x : pastSubmodule μ r ↦ ζ (x : Lp ℝ 2 μ)) h ω =
      wickProduct ζ (fun i ↦ (h i : Lp ℝ 2 μ)) ω := by
  simp only [wickProduct]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p * p = 1
  · rw [ite_eq_left hp, ite_eq_left hp]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hpi : p i = i
    · rw [ite_eq_left hpi, ite_eq_left hpi]
    · rw [ite_eq_right hpi, ite_eq_right hpi]
      by_cases hlt : i < p i
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        congr 1
      · rw [ite_eq_right hlt, ite_eq_right hlt]
  · rw [ite_eq_right hp, ite_eq_right hp]

private lemma measurableSet_past_compl (n : ℕ) (r : ℝ≥0) :
    MeasurableSet {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i} := by
  have hset : {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i} =
      ⋃ i : Fin n, {x : Fin n → ℝ≥0 | r < x i} := by ext x; simp
  rw [hset]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

private lemma pure_prod_ae_eq_zero (r : ℝ≥0) (n : ℕ) (h : Fin n → pastSubmodule μ r) :
    (fun x : Fin n → ℝ≥0 ↦ ∏ i, ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i)) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 := by
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let S : Set (Fin n → ℝ≥0) := {x | ∃ i : Fin n, r < x i}
  have hS_meas : MeasurableSet S := measurableSet_past_compl n r
  have hbad_i (i : Fin n) :
      μ {y : ℝ≥0 | r < y ∧ ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) y ≠ 0} = 0 := by
    have hh : ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) =ᵐ[μ.restrict (Set.Iic r)ᶜ] 0 := (h i).2
    have hae : ∀ᵐ y ∂μ, y ∈ (Set.Iic r)ᶜ → ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) y = 0 :=
      (ae_restrict_iff' measurableSet_Iic.compl).mp hh
    have := ae_iff.mp hae
    simpa [Set.mem_compl_iff, Set.mem_Iic, not_le, not_imp, not_not] using this
  have hnull_i (i : Fin n) :
      ν {x : Fin n → ℝ≥0 | r < x i ∧ ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0} = 0 := by
    simpa [ν, Set.preimage, Function.eval] using
      (Measure.pi_eval_preimage_null (μ := fun _ : Fin n ↦ μ) (i := i)
        (s := {y : ℝ≥0 | r < y ∧ ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) y ≠ 0}) (hbad_i i))
  have hnull : ν {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i ∧
      ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0} = 0 := by
    have hset : {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i ∧
        ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0} =
        ⋃ i : Fin n, {x : Fin n → ℝ≥0 | r < x i ∧
          ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0} := by ext x; simp
    rw [hset]
    exact measure_iUnion_null hnull_i
  have hnot : ∀ᵐ x ∂ν, ¬ (∃ i : Fin n, r < x i ∧
      ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0) := by
    have hnull' : ν {x : Fin n → ℝ≥0 | ¬ ¬ (∃ i : Fin n, r < x i ∧
        ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) ≠ 0)} = 0 := by simpa using hnull
    exact ae_iff.mpr hnull'
  have hzero : ∀ᵐ x ∂ν, x ∈ S → (fun x : Fin n → ℝ≥0 ↦
      ∏ i, ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i)) x = 0 := by
    filter_upwards [hnot] with x hx hmem
    obtain ⟨i, hi⟩ := hmem
    have hfactor : ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i) = 0 := by
      by_contra hne
      exact hx ⟨i, hi, hne⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) hfactor
  exact (ae_restrict_iff' hS_meas).mpr hzero

omit [IsProbabilityMeasure P] [SigmaFinite μ] in
private lemma exists_tensorIncl (r : ℝ≥0) (k : ℕ) :
    ∃ J : HilbertTensorPower (pastSubmodule μ r) k →L[ℝ] HilbertTensorPower (Lp ℝ 2 μ) k,
      ∀ h : Fin k → pastSubmodule μ r,
        J (pureTensor h) = pureTensor (fun i ↦ (h i : Lp ℝ 2 μ)) := by
  let x : (Fin k → pastSubmodule μ r) → HilbertTensorPower (pastSubmodule μ r) k :=
    fun h ↦ pureTensor h
  let y : (Fin k → pastSubmodule μ r) → HilbertTensorPower (Lp ℝ 2 μ) k :=
    fun h ↦ pureTensor (fun i ↦ (h i : Lp ℝ 2 μ))
  have hd : (Submodule.span ℝ (Set.range x)).topologicalClosure = ⊤ :=
    Kallenberg.Internal.WienerChaos.PureSpan.dense (pastSubmodule μ r) k
  have hgram : ∀ i j, inner ℝ (y i) (y j) = 1 * inner ℝ
      ((ContinuousLinearMap.id ℝ (HilbertTensorPower (pastSubmodule μ r) k)) (x i))
      ((ContinuousLinearMap.id ℝ (HilbertTensorPower (pastSubmodule μ r) k)) (x j)) := by
    intro i j
    simp only [ContinuousLinearMap.id_apply, one_mul]
    rw [Kallenberg.Internal.WienerChaos.PureSpan.inner_pure, Kallenberg.Internal.WienerChaos.PureSpan.inner_pure]
    exact Finset.prod_congr rfl fun l _ ↦ rfl
  obtain ⟨J, hJ, -⟩ := Kallenberg.Internal.WienerChaos.GramLift.extend x y
    (ContinuousLinearMap.id ℝ (HilbertTensorPower (pastSubmodule μ r) k)) 1 zero_le_one hd hgram
  exact ⟨J, hJ⟩

private lemma ae_eq_zero_on_of_tendsto_Lp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [SigmaFinite ν] {S : Set α} {u : ℕ → Lp ℝ 2 ν} {f : Lp ℝ 2 ν}
    (hu : Tendsto u atTop (𝓝 f)) (hzero : ∀ k, u k =ᵐ[ν.restrict S] 0) :
    f =ᵐ[ν.restrict S] 0 := by
  have h_eLp : Tendsto (fun k ↦ eLpNorm ((u k : α → ℝ) - (f : α → ℝ)) 2 ν) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (p := 2) u f).mp hu
  have h_eLp_S : Tendsto (fun k ↦ eLpNorm ((u k : α → ℝ) - (f : α → ℝ)) 2 (ν.restrict S))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_eLp
      (fun k ↦ zero_le) (fun k ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
  have h_bound (k : ℕ) : eLpNorm (f : α → ℝ) 2 (ν.restrict S) ≤
      eLpNorm ((u k : α → ℝ) - (f : α → ℝ)) 2 (ν.restrict S) +
        eLpNorm (u k : α → ℝ) 2 (ν.restrict S) := by
    have h_add : eLpNorm ((f : α → ℝ) - (u k : α → ℝ) + (u k : α → ℝ)) 2 (ν.restrict S) ≤
        eLpNorm ((f : α → ℝ) - (u k : α → ℝ)) 2 (ν.restrict S) +
          eLpNorm (u k : α → ℝ) 2 (ν.restrict S) :=
      eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have h_eq : (f : α → ℝ) - (u k : α → ℝ) + (u k : α → ℝ) = (f : α → ℝ) := by abel
    rw [h_eq, ← eLpNorm_neg ((f : α → ℝ) - (u k : α → ℝ))] at h_add
    have h_neg : -((f : α → ℝ) - (u k : α → ℝ)) = (u k : α → ℝ) - (f : α → ℝ) := by abel
    rwa [h_neg] at h_add
  have hzero_norm : ∀ k, eLpNorm (u k : α → ℝ) 2 (ν.restrict S) = 0 :=
    fun k ↦ eLpNorm_eq_zero_of_ae_zero (hzero k)
  have h_lim : Tendsto (fun k ↦ eLpNorm ((u k : α → ℝ) - (f : α → ℝ)) 2 (ν.restrict S) +
      eLpNorm (u k : α → ℝ) 2 (ν.restrict S)) atTop (𝓝 0) := by
    simpa [hzero_norm] using h_eLp_S
  have hle : eLpNorm (f : α → ℝ) 2 (ν.restrict S) ≤ 0 :=
    ge_of_tendsto h_lim (Eventually.of_forall h_bound)
  have h0 : eLpNorm (f : α → ℝ) 2 (ν.restrict S) = 0 := le_antisymm hle zero_le
  exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp h0

private lemma J_support (r : ℝ≥0) (n : ℕ)
    (J : HilbertTensorPower (pastSubmodule μ r) n →L[ℝ] HilbertTensorPower (Lp ℝ 2 μ) n)
    (hJ : ∀ h : Fin n → pastSubmodule μ r,
      J (pureTensor h) = pureTensor (fun i ↦ (h i : Lp ℝ 2 μ)))
    (g : HilbertTensorPower (pastSubmodule μ r) n) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (J g) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 := by
  let e := hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
  let ν := Measure.pi (fun _ : Fin n ↦ μ)
  let S : Set (Fin n → ℝ≥0) := {x | ∃ i : Fin n, r < x i}
  have hpure (h : Fin n → pastSubmodule μ r) : e (J (pureTensor h)) =ᵐ[ν.restrict S] 0 := by
    rw [hJ h]
    have hprod : e (pureTensor (fun i ↦ (h i : Lp ℝ 2 μ))) =ᵐ[ν.restrict S]
        (fun x : Fin n → ℝ≥0 ↦ ∏ i, ((h i : Lp ℝ 2 μ) : ℝ≥0 → ℝ) (x i)) :=
      (hilbertTensorPowerLinearIsometryEquivLp_pureTensor (μ := μ) n
        (fun i ↦ (h i : Lp ℝ 2 μ))).restrict
    exact hprod.trans (pure_prod_ae_eq_zero r n h)
  have hspan (u : HilbertTensorPower (pastSubmodule μ r) n)
      (hu : u ∈ Submodule.span ℝ (Set.range (pureTensor (H := pastSubmodule μ r) (n := n)))) :
      e (J u) =ᵐ[ν.restrict S] 0 := by
    refine Submodule.span_induction (p := fun v _ ↦ e (J v) =ᵐ[ν.restrict S] 0) ?_ ?_ ?_ ?_ hu
    · intro u hu
      rcases hu with ⟨h, rfl⟩
      exact hpure h
    · change e (J 0) =ᵐ[ν.restrict S] 0
      simp only [map_zero]
      simpa using (Lp.coeFn_zero (p := 2) (μ := ν) (E := ℝ)).restrict
    · intro x y _ _ hx' hy'
      have hsum : e (J (x + y)) = e (J x) + e (J y) := by simp
      rw [hsum]
      filter_upwards [(Lp.coeFn_add (e (J x)) (e (J y))).restrict, hx', hy'] with z hz h1 h2
      rw [hz, Pi.add_apply, h1, h2]; simp
    · intro c x _ hx'
      have hsm : e (J (c • x)) = c • e (J x) := by simp
      rw [hsm]
      filter_upwards [(Lp.coeFn_smul c (e (J x))).restrict, hx'] with z hz h1
      rw [hz, Pi.smul_apply, h1]; simp
  have hdense : Dense ((Submodule.span ℝ (Set.range (pureTensor (H := pastSubmodule μ r) (n := n)))) :
      Set (HilbertTensorPower (pastSubmodule μ r) n)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (Kallenberg.Internal.WienerChaos.PureSpan.dense (pastSubmodule μ r) n)
  have hg : g ∈ closure ((Submodule.span ℝ (Set.range (pureTensor (H := pastSubmodule μ r) (n := n)))) :
      Set (HilbertTensorPower (pastSubmodule μ r) n)) := by
    rw [hdense.closure_eq]; trivial
  obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hg
  have hU_tendsto : Tendsto (fun k ↦ e (J (u k))) atTop (𝓝 (e (J g))) := by
    exact ((e.continuous.comp J.continuous).tendsto g).comp hu_tendsto
  exact ae_eq_zero_on_of_tendsto_Lp hU_tendsto (fun k ↦ hspan (u k) (hu_mem k))

private lemma permLp_ae_eq_zero_on {n : ℕ} {r : ℝ≥0}
    {t : Lp ℝ 2 (Measure.pi (fun _ : Fin n ↦ μ))}
    (ht : t =ᵐ[(Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0)
    (p : Equiv.Perm (Fin n)) :
    Kallenberg.Internal.MalliavinCalculus.KernelPermutation.permLp μ p t =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 := by
  let S : Set (Fin n → ℝ≥0) := {x | ∃ i : Fin n, r < x i}
  have hS_meas : MeasurableSet S := measurableSet_past_compl n r
  have hS_perm : ∀ (q : Equiv.Perm (Fin n)) (x : Fin n → ℝ≥0), x ∈ S ↔ x ∘ q ∈ S := by
    intro q x
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨q.symm i, by simpa using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨q i, by simpa [Function.comp_apply] using hi⟩
  have ht_full : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n ↦ μ)), x ∈ S → t x = 0 :=
    (ae_restrict_iff' hS_meas).mp ht
  have hmp := Kallenberg.Internal.MalliavinCalculus.KernelPermutation.measurePreserving_perm μ p
  have ht_pull : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n ↦ μ)), x ∘ p ∈ S → t (x ∘ p) = 0 :=
    hmp.quasiMeasurePreserving.ae ht_full
  have hcomp_ae : Kallenberg.Internal.MalliavinCalculus.KernelPermutation.permLp μ p t =ᵐ[
      Measure.pi (fun _ : Fin n ↦ μ)] t ∘ (fun x : Fin n → ℝ≥0 ↦ x ∘ p) := by
    change Lp.compMeasurePreservingₗᵢ ℝ (fun x : Fin n → ℝ≥0 ↦ x ∘ p) hmp t =ᵐ[
      Measure.pi (fun _ : Fin n ↦ μ)] t ∘ (fun x : Fin n → ℝ≥0 ↦ x ∘ p)
    exact Lp.coeFn_compMeasurePreserving t hmp
  have heq_full : ∀ᵐ x ∂(Measure.pi (fun _ : Fin n ↦ μ)), x ∈ S →
      Kallenberg.Internal.MalliavinCalculus.KernelPermutation.permLp μ p t x = 0 := by
    filter_upwards [hcomp_ae, ht_pull] with x hx htp hmem
    rw [hx]
    exact htp ((hS_perm p x).mp hmem)
  exact (ae_restrict_iff' hS_meas).mpr heq_full

private lemma ae_eq_zero_finset_sum {α : Type*} [MeasurableSpace α] {ν : Measure α} {S : Set α}
    {ι : Type*} (s : Finset ι) {f : ι → Lp ℝ 2 ν}
    (hf : ∀ i ∈ s, f i =ᵐ[ν.restrict S] 0) :
    s.sum f =ᵐ[ν.restrict S] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero (p := 2) (μ := ν) (E := ℝ)).restrict
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : f a =ᵐ[ν.restrict S] 0 := hf a (Finset.mem_insert_self a s)
      have h2 : s.sum f =ᵐ[ν.restrict S] 0 :=
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      filter_upwards [(Lp.coeFn_add (f a) (s.sum f)).restrict, h1, h2] with x hsum hx hy
      rw [hsum, Pi.add_apply, hx, hy]; simp

private lemma times_scalar_ae_eq_zero_on {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {S : Set α} {f : Lp ℝ 2 ν} (c : ℝ) (hf : f =ᵐ[ν.restrict S] 0) :
    c • f =ᵐ[ν.restrict S] 0 := by
  filter_upwards [(Lp.coeFn_smul c f).restrict, hf] with x hsm hx
  rw [hsm, Pi.smul_apply, hx]; simp

private lemma symmetrization_ae_eq_zero_on {n : ℕ} {r : ℝ≥0}
    {t : HilbertTensorPower (Lp ℝ 2 μ) n}
    (ht : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n t =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0) :
    hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (symmetrization t) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 := by
  rw [Kallenberg.Internal.MalliavinCalculus.KernelPermutation.equiv_symmetrization (μ := μ) (n := n) t]
  refine times_scalar_ae_eq_zero_on _ ?_
  refine ae_eq_zero_finset_sum Finset.univ ?_
  intro p _
  exact permLp_ae_eq_zero_on ht p

omit [IsProbabilityMeasure P] in
private lemma section_support (hζ : IsIsonormal ζ P) (n : ℕ) (r : ℝ≥0)
    {Xr : Ω → ℝ} {fn : (Fin (n + 1) → ℝ≥0) → ℝ}
    (hXr_mem : MemLp Xr 2 P)
    (hXr_G : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ (Set.Iic r)] Xr P)
    (hXr_proj : chaosProjection hζ n (hXr_mem.toLp Xr) =
      hζ.kernelIntegral (fun x : Fin n → ℝ≥0 ↦ fn (Fin.snoc x r)))
    (hr_sec_mem : MemLp (fun x : Fin n → ℝ≥0 ↦ fn (Fin.snoc x r)) 2
      (Measure.pi (fun _ : Fin n ↦ μ)))
    (hr_sec_sym : IsSymmetricKernel μ (fun x : Fin n → ℝ≥0 ↦ fn (Fin.snoc x r))) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ μ),
      (∃ i : Fin n, r < x i) → fn (Fin.snoc x r) = 0 := by
  classical
  let E := pastSubmodule μ r
  let ζE : E → Ω → ℝ := fun h ↦ ζ (h : Lp ℝ 2 μ)
  have hζE : IsIsonormal ζE P := iso_sub hζ r
  have hG_eq : processMeasurableSpace ζE = supportedGaussianMeasurableSpace μ ζ (Set.Iic r) :=
    processMeasurableSpace_eq r
  have hXr_E : AEStronglyMeasurable[processMeasurableSpace ζE] Xr P := by
    rw [hG_eq]; exact hXr_G
  have hξ_mem : hXr_mem.toLp Xr ∈ lpMeas ℝ ℝ (processMeasurableSpace ζE) 2 P := by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    exact hXr_E.congr hXr_mem.coeFn_toLp.symm
  let ξ : IsonormalL2 ζE P := ⟨hXr_mem.toLp Xr, hξ_mem⟩
  obtain ⟨g, ⟨hg_sym, hg_sum⟩, -⟩ :=
    Kallenberg.existsUnique_symmetric_kernels_hasSum_multipleWienerItoIntegral hζE ξ
  have hJ_exists : ∀ k : ℕ, ∃ J : HilbertTensorPower (pastSubmodule μ r) k →L[ℝ]
      HilbertTensorPower (Lp ℝ 2 μ) k,
      ∀ h : Fin k → pastSubmodule μ r,
        J (pureTensor h) = pureTensor (fun i ↦ (h i : Lp ℝ 2 μ)) :=
    fun k ↦ exists_tensorIncl (μ := μ) r k
  choose J hJ using hJ_exists
  have hint_eq : ∀ (k : ℕ) (z : HilbertTensorPower E k),
      hζE.multipleWienerItoIntegral k z = hζ.multipleWienerItoIntegral k (J k z) := by
    intro k z
    refine Kallenberg.Internal.WienerChaos.PureSpan.induction
      (C := fun z ↦ hζE.multipleWienerItoIntegral k z =
        hζ.multipleWienerItoIntegral k (J k z)) ?_ ?_ ?_ ?_ ?_ z
    · exact isClosed_eq (hζE.multipleWienerItoIntegral k).continuous
        ((hζ.multipleWienerItoIntegral k).comp (J k)).continuous
    · intro h
      rw [hJ k h]
      apply Lp.ext
      filter_upwards [hζE.multipleWienerItoIntegral_pureTensor_wickProduct k h,
        hζ.multipleWienerItoIntegral_pureTensor_wickProduct k
          (fun i ↦ (h i : Lp ℝ 2 μ))] with ω h1 h2
      rw [h1, h2]
      exact wickProduct_subtype k r h ω
    · simp only [map_zero]
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro c x hx
      simp only [map_smul, hx]
  have hg_amb_sum : HasSum (fun k ↦ hζ.multipleWienerItoIntegral k (J k (g k)))
      (hXr_mem.toLp Xr) := by
    have hfun : (fun k ↦ hζE.multipleWienerItoIntegral k (g k)) =
        (fun k ↦ hζ.multipleWienerItoIntegral k (J k (g k))) := by
      funext k; exact hint_eq k (g k)
    have hsum := hg_sum
    rw [hfun] at hsum
    exact hsum
  have hproj_eq : chaosProjection hζ n (hXr_mem.toLp Xr) =
      hζ.multipleWienerItoIntegral n (J n (g n)) := by
    have hproj_sum : HasSum
        (fun k ↦ chaosProjection hζ n (hζ.multipleWienerItoIntegral k (J k (g k))))
        (chaosProjection hζ n (hXr_mem.toLp Xr)) := hg_amb_sum.mapL (chaosProjection hζ n)
    have hfun : (fun k ↦ chaosProjection hζ n (hζ.multipleWienerItoIntegral k (J k (g k)))) =
        (fun k ↦ if k = n then hζ.multipleWienerItoIntegral k (J k (g k)) else 0) := by
      funext k; exact AmbientProjection.action hζ n k (J k (g k))
    rw [hfun] at hproj_sum
    have hsingle : HasSum (fun k ↦ if k = n then hζ.multipleWienerItoIntegral k (J k (g k)) else 0)
        (hζ.multipleWienerItoIntegral n (J n (g n))) := by
      simpa using (hasSum_single n
        (f := fun k ↦ if k = n then hζ.multipleWienerItoIntegral k (J k (g k)) else 0)
        (fun k hk ↦ ite_eq_right hk))
    exact hproj_sum.unique hsingle
  have hsec_int_eq : hζ.kernelIntegral (fun x : Fin n → ℝ≥0 ↦ fn (Fin.snoc x r)) =
      hζ.multipleWienerItoIntegral n (J n (g n)) := hXr_proj.symm.trans hproj_eq
  let sec : (Fin n → ℝ≥0) → ℝ := fun x ↦ fn (Fin.snoc x r)
  have h_int_eq : hζ.multipleWienerItoIntegral n (tensorOfKernel μ sec) =
      hζ.multipleWienerItoIntegral n (symmetrization (J n (g n))) := by
    calc
      hζ.multipleWienerItoIntegral n (tensorOfKernel μ sec)
          = hζ.kernelIntegral sec := rfl
      _ = hζ.multipleWienerItoIntegral n (J n (g n)) := hsec_int_eq
      _ = hζ.multipleWienerItoIntegral n (symmetrization (J n (g n))) :=
        (Kallenberg.Internal.WienerChaos.WienerIsometry.symm hζ n (J n (g n))).symm
  have h_sec_sym_tensor : IsSymmetricTensor (tensorOfKernel μ sec) :=
    (isSymmetricTensor_tensorOfKernel_iff hr_sec_mem).mpr hr_sec_sym
  have h_sec_eq : tensorOfKernel μ sec = symmetrization (J n (g n)) :=
    Kallenberg.Internal.WienerChaos.SymmetricSeries.eq_of_integral_eq hζ h_sec_sym_tensor
      (Kallenberg.Internal.WienerChaos.isSymmetricTensor_symmetrization (J n (g n))) h_int_eq
  have hJ_supp : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (J n (g n)) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 :=
    J_support r n (J n) (hJ n) (g n)
  have hsymm_supp : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n
      (symmetrization (J n (g n))) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 :=
    symmetrization_ae_eq_zero_on hJ_supp
  have h_sec_ae : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ sec) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 := by
    rw [h_sec_eq]; exact hsymm_supp
  have h_recover : hilbertTensorPowerLinearIsometryEquivLp (μ := μ) n (tensorOfKernel μ sec) =ᵐ[
      (Measure.pi (fun _ : Fin n ↦ μ)).restrict {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] sec :=
    (KernelPermutation.recover hr_sec_mem).restrict
  have h_sec_zero : sec =ᵐ[(Measure.pi (fun _ : Fin n ↦ μ)).restrict
      {x : Fin n → ℝ≥0 | ∃ i : Fin n, r < x i}] 0 :=
    h_recover.symm.trans h_sec_ae
  exact (ae_restrict_iff' (measurableSet_past_compl n r)).mp h_sec_zero

/-- For an adapted square-integrable process with chaos expansion `f`, the order-`n` kernel `f n` is
supported on the past: for almost every tuple `x`, if `f n x ≠ 0` then every coordinate of `x` is at
most its last coordinate. -/
theorem support (hz : μ {0} = 0) (hζ : IsIsonormal ζ P)
    (hm : ∀ h, Measurable (ζ h)) (mb : ∀ t, Measurable (B t))
    (hb : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {X : ℝ≥0 → Ω → ℝ} {f : ∀ n : ℕ, (Fin (n + 1) → ℝ≥0) → ℝ}
    (ha : ∀ᵐ r ∂μ, AEStronglyMeasurable[Filtration.induced B mb r] (X r) P)
    (hf : HasProcessChaosExpansion hζ X f) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ),
      f n x ≠ 0 → ∀ i, x i ≤ x (Fin.last n) := by
  classical
  let νn := Measure.pi (fun _ : Fin n ↦ μ)
  let νnp1 := Measure.pi (fun _ : Fin (n + 1) ↦ μ)
  have hfn_mem : MemLp (f n) 2 νnp1 := (hf.2.2.choose_spec.1 n).1
  have hfn_sym : IsInitSymmetricKernel μ (f n) := hf.2.1 n
  obtain ⟨_, heSplit, -⟩ := KernelSections.split (μ := μ) n
  have hsec_mem_ae : ∀ᵐ r ∂μ, MemLp (fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x r)) 2 νn := by
    filter_upwards [heSplit (f n) hfn_mem] with r hr
    exact hr.1
  have hsec_sym_ae : ∀ᵐ r ∂μ,
      IsSymmetricKernel μ (fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x r)) :=
    (KernelSections.symmetry (μ := μ) hfn_mem).mp hfn_sym
  have hproj_ae := SectionProjection.project hζ hf
  have hmass : ∀ᵐ r ∂μ, ∃ h : MemLp (X r) 2 P,
      (∀ k : ℕ, chaosProjection hζ k (h.toLp (X r)) =
        hζ.kernelIntegral (fun x : Fin k → ℝ≥0 ↦ f k (Fin.snoc x r))) ∧
      AEStronglyMeasurable[Filtration.induced B mb r] (X r) P ∧
      MemLp (fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x r)) 2 νn ∧
      IsSymmetricKernel μ (fun x : Fin n → ℝ≥0 ↦ f n (Fin.snoc x r)) := by
    filter_upwards [hproj_ae, ha, hsec_mem_ae, hsec_sym_ae] with r hproj hmeas hmem hsym
    obtain ⟨h, hproj_eq⟩ := hproj
    exact ⟨h, hproj_eq, hmeas, hmem, hsym⟩
  have hlocal : ∀ᵐ r ∂μ, ∀ᵐ x ∂νn,
      (∃ i : Fin n, r < x i) → f n (Fin.snoc x r) = 0 := by
    filter_upwards [hmass] with r hr
    obtain ⟨hXr_mem, hXr_all, hr_meas, hsec_mem_r, hsec_sym_r⟩ := hr
    have hXr_G : AEStronglyMeasurable[supportedGaussianMeasurableSpace μ ζ (Set.Iic r)] (X r) P :=
      ((BrownianKernels.past hz mb hζ hm hb r (X r)).1).mp hr_meas
    exact section_support hζ n r hXr_mem hXr_G (hXr_all n) hsec_mem_r hsec_sym_r
  let fn' : (Fin (n + 1) → ℝ≥0) → ℝ := hfn_mem.aestronglyMeasurable.mk (f n)
  have hfn'_meas : Measurable fn' := hfn_mem.aestronglyMeasurable.measurable_mk
  have hfn'_ae : fn' =ᵐ[νnp1] f n := (hfn_mem.aestronglyMeasurable.ae_eq_mk).symm
  let eEquiv : (Fin (n + 1) → ℝ≥0) ≃ᵐ ℝ≥0 × (Fin n → ℝ≥0) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ≥0) (Fin.last n)
  have heEquiv_apply (y : Fin (n + 1) → ℝ≥0) :
      eEquiv y = (y (Fin.last n), Fin.init y) := by
    ext <;> simp [eEquiv, MeasurableEquiv.piFinSuccAbove]
  have hsnoc : (fun p : ℝ≥0 × (Fin n → ℝ≥0) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → ℝ≥0)) =
      eEquiv.symm := by
    funext p
    exact (Fin.insertNth_last' p.1 p.2).symm
  have hmp : MeasurePreserving
      (fun p : ℝ≥0 × (Fin n → ℝ≥0) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → ℝ≥0)) (μ.prod νn) νnp1 :=
    WienerChaos.KernelContraction.measurePreserving_snoc (μ := μ) n
  have hmp_equiv : MeasurePreserving eEquiv.symm (μ.prod νn) νnp1 := by
    rwa [hsnoc] at hmp
  have hinv : MeasurePreserving eEquiv νnp1 (μ.prod νn) := by
    simpa using MeasurePreserving.symm eEquiv.symm hmp_equiv
  have hsec_eq_ae : ∀ᵐ r ∂μ, ∀ᵐ x ∂νn, fn' (Fin.snoc x r) = f n (Fin.snoc x r) := by
    have hpull : ∀ᵐ p ∂(μ.prod νn), fn' (Fin.snoc p.2 p.1) = f n (Fin.snoc p.2 p.1) :=
      hmp.quasiMeasurePreserving.ae hfn'_ae
    exact Measure.ae_ae_of_ae_prod hpull
  have hlocal' : ∀ᵐ r ∂μ, ∀ᵐ x ∂νn,
      (∃ i : Fin n, r < x i) → fn' (Fin.snoc x r) = 0 := by
    filter_upwards [hlocal, hsec_eq_ae] with r hr hsec
    filter_upwards [hr, hsec] with x h1 h2 h3
    rw [h2]
    exact h1 h3
  let Bad : Set (ℝ≥0 × (Fin n → ℝ≥0)) :=
    {p | (∃ i : Fin n, p.1 < p.2 i) ∧ fn' (Fin.snoc p.2 p.1) ≠ 0}
  have hBad_meas : MeasurableSet Bad := by
    have h1 : MeasurableSet {p : ℝ≥0 × (Fin n → ℝ≥0) | ∃ i : Fin n, p.1 < p.2 i} := by
      have hset : {p : ℝ≥0 × (Fin n → ℝ≥0) | ∃ i : Fin n, p.1 < p.2 i} =
          ⋃ i : Fin n, {p | p.1 < p.2 i} := by ext p; simp
      rw [hset]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_fst
        ((measurable_pi_apply i).comp measurable_snd)
    have h2 : MeasurableSet {p : ℝ≥0 × (Fin n → ℝ≥0) | fn' (Fin.snoc p.2 p.1) ≠ 0} := by
      have hcomp : Measurable fun p : ℝ≥0 × (Fin n → ℝ≥0) ↦ fn' (Fin.snoc p.2 p.1) :=
        hfn'_meas.comp hmp.measurable
      exact hcomp (measurableSet_singleton 0).compl
    exact h1.inter h2
  have hBad_ae : ∀ᵐ p ∂(μ.prod νn), p ∉ Bad := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hBad_meas.compl).mpr ?_
    filter_upwards [hlocal'] with r hr
    filter_upwards [hr] with x hx
    intro hmem
    exact hmem.2 (hx hmem.1)
  have hBad_zero : (μ.prod νn) Bad = 0 := compl_mem_ae_iff.mp hBad_ae
  have hBad_preimage_zero : νnp1 (eEquiv ⁻¹' Bad) = 0 := hinv.preimage_null hBad_zero
  have hBad_preimage_eq : eEquiv ⁻¹' Bad =
      {y : Fin (n + 1) → ℝ≥0 |
        (∃ i : Fin n, y (Fin.last n) < y i.castSucc) ∧ fn' y ≠ 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad, heEquiv_apply, Fin.init,
      Fin.snoc_init_self]
  have hbad_fn' : ∀ᵐ y ∂νnp1,
      ¬ ((∃ i : Fin n, y (Fin.last n) < y i.castSucc) ∧ fn' y ≠ 0) := by
    have hnot := compl_mem_ae_iff.mpr hBad_preimage_zero
    filter_upwards [hnot] with y hy
    rwa [hBad_preimage_eq] at hy
  have hbad_fn : ∀ᵐ y ∂νnp1,
      ¬ ((∃ i : Fin n, y (Fin.last n) < y i.castSucc) ∧ f n y ≠ 0) := by
    filter_upwards [hbad_fn', hfn'_ae] with y hy hye
    intro h
    apply hy
    exact ⟨h.1, by rw [hye]; exact h.2⟩
  filter_upwards [hbad_fn] with y hy hne
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · exact le_rfl
  · exact not_lt.mp (fun hj ↦ hy ⟨⟨j, hj⟩, hne⟩)

end Kallenberg.Internal.MalliavinCalculus.PastKernels
