/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results ([kallenberg2021], 5.26, 5.27, 5.28, 5.29, 5.30)

Lemmas for the proofs of the statements of `Kallenberg.LimitTheorems.StrongLaws`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Function TopologicalSpace BoundedContinuousFunction
open scoped Topology ENNReal NNReal

namespace Kallenberg.Internal.LimitTheorems

/-- Sequential convergence along matching indices implies convergence on the product filter. -/
theorem tendsto_uncurry_of_diagonal {S T : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] [TopologicalSpace T]
    (f : ℕ → S → T) (z : S) (t : T)
    (h : ∀ s : ℕ → S, Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (s n)) atTop (𝓝 t)) :
    Tendsto (fun p : ℕ × S ↦ f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 t) := by
  classical
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨v, hv, hnv⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_fst.comp hu)
  let ns : ℕ → ℕ := fun k ↦ (u (v k)).1
  let xs : ℕ → S := fun k ↦ (u (v k)).2
  have hxs : Tendsto xs atTop (𝓝 z) :=
    (tendsto_snd.comp hu).comp hv.tendsto_atTop
  let s : ℕ → S := fun n ↦ if hn : ∃ k, ns k = n then xs hn.choose else z
  have hs : Tendsto s atTop (𝓝 z) := by
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hxs.eventually hU)
    filter_upwards [eventually_ge_atTop (ns K)] with n hn
    change s n ∈ U
    dsimp only [s]
    split_ifs with hn'
    · apply hK
      apply hnv.le_iff_le.mp
      change ns K ≤ ns hn'.choose
      rw [hn'.choose_spec]
      exact hn
    · exact mem_of_mem_nhds hU
  have heq (k : ℕ) : s (ns k) = xs k := by
    dsimp [s]
    split_ifs with hk
    · congr 1
      exact hnv.injective hk.choose_spec
    · exact (hk ⟨k, rfl⟩).elim
  refine ⟨v, ?_⟩
  have hh : Tendsto (fun k ↦ f (ns k) (s (ns k))) atTop (𝓝 t) :=
    (h s hs).comp hnv.tendsto_atTop
  simpa only [heq] using hh

/-- The sequential mapping hypothesis supplies a common neighborhood for every sufficiently
late map. -/
theorem mem_iUnion_interior_of_diagonal {S T : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] [TopologicalSpace T]
    (f : ℕ → S → T) (z : S) (t : T)
    (h : ∀ s : ℕ → S, Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (s n)) atTop (𝓝 t))
    {G : Set T} (hG : IsOpen G) (ht : t ∈ G) :
    z ∈ ⋃ m : ℕ, interior {x | ∀ n ≥ m, f n x ∈ G} := by
  have H := (tendsto_uncurry_of_diagonal f z t h).eventually (hG.mem_nhds ht)
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp H
  obtain ⟨m, hm⟩ := eventually_atTop.mp ha
  refine mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset hb fun x hx n hn ↦ hab (show (n, x) ∈ a ×ˢ b from ⟨hm n hn, hx⟩)

/-- Varying measurable maps preserve weak convergence if they preserve all convergent
sequences at almost every point of the limiting law. -/
theorem tendsto_map_of_diagonal {S T : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S)
    (f : ℕ → S → T) (g : S → T) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hμ : Tendsto μ atTop (𝓝 ν))
    (hseq : ∀ᵐ z ∂(ν : Measure S), ∀ s : ℕ → S, Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (s n)) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ (μ n).map (f n)) atTop
      (𝓝 (ν.map g)) := by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hf _) hG.measurableSet,
    Measure.map_apply hg hG.measurableSet]
  let D : ℕ → Set S := fun m ↦ interior {x | ∀ n ≥ m, f n x ∈ G}
  have hD : Monotone D := by
    intro i j hij
    exact interior_mono fun x hx n hn ↦ hx n (hij.trans hn)
  calc
    (ν : Measure S) (g ⁻¹' G) ≤ (ν : Measure S) (⋃ m, D m) := by
      apply measure_mono_ae
      filter_upwards [hseq] with z hz hzg
      exact mem_iUnion_interior_of_diagonal f z (g z) hz hG hzg
    _ = ⨆ m, (ν : Measure S) (D m) := hD.measure_iUnion
    _ ≤ atTop.liminf (fun n ↦ (μ n : Measure S) (f n ⁻¹' G)) := by
      apply iSup_le
      intro m
      apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans
      refine liminf_le_liminf ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact measure_mono fun x hx ↦ interior_subset hx n hn

/-- Uniformly bounded real functions satisfying the sequential mapping hypothesis have
convergent integrals against weakly convergent laws. -/
theorem tendsto_integral_of_diagonal_bounded {S : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    (μ : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S)
    (f : ℕ → S → ℝ) (g : S → ℝ) (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hμ : Tendsto μ atTop (𝓝 ν)) (M : ℝ) (hM : 0 ≤ M)
    (hbf : ∀ n x, |f n x| ≤ M) (hbg : ∀ x, |g x| ≤ M)
    (hseq : ∀ z (s : ℕ → S), Tendsto s atTop (𝓝 z) →
      Tendsto (fun n ↦ f n (s n)) atTop (𝓝 (g z))) :
    Tendsto (fun n ↦ ∫ x, f n x ∂(μ n : Measure S)) atTop
      (𝓝 (∫ x, g x ∂(ν : Measure S))) := by
  let c : ℝ →ᵇ ℝ :=
    { toFun := fun x ↦ max (-M) (min M x)
      continuous_toFun := by fun_prop
      map_bounded' := ⟨2 * M, fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx₁ := le_max_left (-M) (min M x)
        have hy₁ := le_max_left (-M) (min M y)
        have hx₂ : max (-M) (min M x) ≤ M := max_le (by linarith) (min_le_left _ _)
        have hy₂ : max (-M) (min M y) ≤ M := max_le (by linarith) (min_le_left _ _)
        constructor <;> linarith⟩ }
  have hc {x : ℝ} (hx : |x| ≤ M) : c x = x := by
    change max (-M) (min M x) = x
    rw [min_eq_right (abs_le.mp hx).2, max_eq_right (abs_le.mp hx).1]
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_map_of_diagonal μ ν f g hf hg hμ (ae_of_all _ hseq))) c
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map (hf _).aemeasurable c.continuous.measurable.aestronglyMeasurable,
    integral_map hg.aemeasurable c.continuous.measurable.aestronglyMeasurable,
    hc (hbf _ _), hc (hbg _)] using H

/-- Integration against a kernel mixture is iterated integration. -/
theorem integral_bind_kernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure S) [IsProbabilityMeasure μ] (κ : Kernel S T) [IsMarkovKernel κ]
    (f : T → ℝ) (hf : Integrable f (μ.bind κ)) :
    ∫ y, f y ∂(μ.bind κ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [Measure.comp_eq_comp_const_apply]
  exact Kernel.integral_comp hf

/-- A real sequence converges when convergent approximations have vanishing iterated
upper limits of their bounded errors. -/
theorem tendsto_of_approximation_limsup (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) (z : ℝ) (e : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (he : ∀ k n, e k n ≤ 1) (huv : ∀ k n, dist (u n) (v k n) ≤ C * e k n)
    (hw : Tendsto w atTop (𝓝 z)) (hv : ∀ k, Tendsto (v k) atTop (𝓝 (w k)))
    (herr : Tendsto (fun k ↦ atTop.limsup (e k)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (3 * (C + 1)) := by positivity
  obtain ⟨k, hk₁, hk₂⟩ := ((hw.eventually (Metric.ball_mem_nhds z (by linarith : 0 < ε / 3))).and
    (herr.eventually_lt_const hδ)).exists
  have hevent : ∀ᶠ n in atTop, e k n < ε / (3 * (C + 1)) :=
    eventually_lt_of_limsup_lt hk₂ (isBoundedUnder_of ⟨1, he k⟩)
  have hvevent := (hv k).eventually (Metric.ball_mem_nhds (w k) (by linarith : 0 < ε / 3))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hevent.and hvevent)
  refine ⟨N, fun n hn ↦ ?_⟩
  have he' := (hN n hn).1
  have hv' : dist (v k n) (w k) < ε / 3 := (hN n hn).2
  have hw' : dist (w k) z < ε / 3 := hk₁
  have hbound : C * e k n < ε / 3 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 3 * (C + 1))).mp he'
    by_cases hen : 0 ≤ e k n
    · nlinarith
    · have : C * e k n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC (le_of_not_ge hen)
      linarith
  have htri := dist_triangle (u n) (v k n) z
  have htri' := dist_triangle (v k n) (w k) z
  linarith [huv k n]

/-- A bounded Lipschitz test is controlled by the distance truncated at one. -/
theorem dist_bounded_lipschitz_le_min {S : Type*} [MetricSpace S]
    (f : S →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) (x y : S) :
    dist (f x) (f y) ≤ max (L : ℝ) (2 * ‖f‖) * min (dist x y) 1 := by
  by_cases hxy : dist x y ≤ 1
  · rw [min_eq_left hxy]
    exact (hf.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · rw [min_eq_right (le_of_not_ge hxy), mul_one]
    apply le_trans _ (le_max_right _ _)
    calc
      dist (f x) (f y) ≤ ‖f x‖ + ‖f y‖ := dist_le_norm_add_norm _ _
      _ ≤ 2 * ‖f‖ := by linarith [f.norm_coe_le_norm x, f.norm_coe_le_norm y]

/-- Every open set in a countable product is an increasing union of open cylinders
based on initial segments. -/
theorem open_eq_iUnion_initial_cylinders {S : ℕ → Type*} [∀ k, TopologicalSpace (S k)]
    (G : Set ((k : ℕ) → S k)) (hG : IsOpen G) :
    ∃ V : (m : ℕ) → Set ((k : Fin m) → S k),
      (∀ m, IsOpen (V m)) ∧
      Monotone (fun m ↦ {x : (k : ℕ) → S k | (fun k : Fin m ↦ x k) ∈ V m}) ∧
      G = ⋃ m, {x : (k : ℕ) → S k | (fun k : Fin m ↦ x k) ∈ V m} := by
  classical
  let V : (m : ℕ) → Set ((k : Fin m) → S k) := fun m ↦
    interior {v | ∀ x : (k : ℕ) → S k, (fun k : Fin m ↦ x k) = v → x ∈ G}
  refine ⟨V, fun _ ↦ isOpen_interior, ?_, ?_⟩
  · intro m n hmn x hx
    let p : ((k : Fin n) → S k) → ((k : Fin m) → S k) :=
      fun v k ↦ v ⟨k, lt_of_lt_of_le k.isLt hmn⟩
    have hp : Continuous p := continuous_pi fun k ↦ continuous_apply _
    apply interior_maximal (t := p ⁻¹' V m) ?_ (isOpen_interior.preimage hp) hx
    intro v hv y hy
    apply interior_subset hv y
    funext k
    exact congrFun hy ⟨k, lt_of_lt_of_le k.isLt hmn⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨I, U, hU, hUG⟩ := isOpen_pi_iff.mp hG x hx
      let m := I.sup id + 1
      let B : Set ((k : Fin m) → S k) :=
        Set.univ.pi (fun k : Fin m ↦ if (k : ℕ) ∈ I then U k else Set.univ)
      have hB : IsOpen B := by
        apply isOpen_set_pi Set.finite_univ
        intro k _
        split_ifs with hk
        · exact (hU k hk).1
        · exact isOpen_univ
      refine mem_iUnion.mpr ⟨m, ?_⟩
      refine interior_maximal (t := B) ?_ hB ?_
      · intro v hv y hy
        apply hUG
        intro k hk
        have hk' : k ∈ I := hk
        have hkm : k < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
        have hvk := hv ⟨k, hkm⟩ (mem_univ _)
        simpa [hk', ← congrFun hy ⟨k, hkm⟩] using hvk
      · intro k _
        change x k ∈ if (k : ℕ) ∈ I then U k else Set.univ
        split_ifs with hk
        · exact (hU k hk).2
        · exact mem_univ _
    · intro x hx
      obtain ⟨m, hm⟩ := mem_iUnion.mp hx
      exact interior_subset hm x rfl

/-- Finite products of coordinate tests form a multiplicative family. -/
def tensorTests {ι : Type*} [Fintype ι] (S : ι → Type*) [∀ i, TopologicalSpace (S i)] :
    Submonoid (((i : ι) → S i) →ᵇ ℝ) where
  carrier := {b | ∃ f : (i : ι) → S i →ᵇ ℝ,
    b = ∏ i, (f i).compContinuous ⟨fun x ↦ x i, continuous_apply i⟩}
  one_mem' := ⟨fun _ ↦ 1, by ext x; simp⟩
  mul_mem' := by
    rintro a b ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨fun i ↦ f i * g i, ?_⟩
    ext x
    simp [Finset.prod_mul_distrib]

/-- Each single coordinate test belongs to the tensor family. -/
theorem coordinate_mem_tensorTests {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, TopologicalSpace (S i)] (i : ι) (b : S i →ᵇ ℝ) :
    b.compContinuous ⟨fun x : (j : ι) → S j ↦ x i, continuous_apply i⟩ ∈ tensorTests S := by
  classical
  refine ⟨Function.update (fun j ↦ (1 : S j →ᵇ ℝ)) i b, ?_⟩
  ext x
  simp only [BoundedContinuousFunction.prod_apply, BoundedContinuousFunction.compContinuous_apply,
    ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · simp

/-- On a finite product of compact metric spaces, products of continuous coordinate
tests determine weak convergence. -/
theorem tendsto_of_tensorTests_compact {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, MetricSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    (μ : ℕ → ProbabilityMeasure ((i : ι) → S i)) (ν : ProbabilityMeasure ((i : ι) → S i))
    (ht : ∀ f : (i : ι) → S i →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, ∏ i, f i (x i) ∂(μ n : Measure ((i : ι) → S i))) atTop
        (𝓝 (∫ x, ∏ i, f i (x i) ∂(ν : Measure ((i : ι) → S i))))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  let M := tensorTests S
  let A : StarSubalgebra ℝ (((i : ι) → S i) →ᵇ ℝ) :=
    { Algebra.adjoin ℝ (M : Set _) with
      star_mem' := by
        intro b hb
        have hs : star b = b := by ext x; simp
        simpa only [hs] using hb }
  have hsep : (A.map (toContinuousMapStarₐ ℝ)).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact hxy (funext hh)
    let b : S i →ᵇ ℝ := mkOfCompact ⟨fun z ↦ dist z (x i), by fun_prop⟩
    let c := b.compContinuous ⟨fun z : (j : ι) → S j ↦ z i, continuous_apply i⟩
    have hc : c ∈ A := Algebra.subset_adjoin (coordinate_mem_tensorTests i b)
    refine ⟨c, ⟨c.toContinuousMap, ⟨?_, rfl⟩⟩, ?_⟩
    · exact ⟨c, hc, rfl⟩
    · change dist (x i) (x i) ≠ dist (y i) (x i)
      simpa using (dist_ne_zero.mpr hi.symm).symm
  refine ProbabilityMeasure.tendsto_of_tight_of_separatesPoints ℝ (A := A) ?_ hsep ?_
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    exact ⟨univ, isCompact_univ, fun _ _ ↦ by simp⟩
  · intro b hb
    have hb' : b ∈ Submodule.span ℝ (M : Set _) := by
      change b ∈ (Algebra.adjoin ℝ (M : Set _)).toSubmodule at hb
      rwa [Algebra.adjoin_eq_span, M.closure_eq] at hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨f, rfl⟩ := hb
      simpa only [BoundedContinuousFunction.prod_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using ht f
    | zero => simp
    | add a b _ _ ha hb =>
      simpa only [BoundedContinuousFunction.add_apply, integral_add (a.integrable _) (b.integrable _)]
        using ha.add hb
    | smul c a _ ha =>
      simpa only [BoundedContinuousFunction.smul_apply, integral_smul] using ha.const_smul c

/-- Weak convergence is reflected by a topological inducing map between metric spaces. -/
theorem tendsto_of_isInducing_map {S T : Type*}
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    (μ : ℕ → ProbabilityMeasure S) (ν : ProbabilityMeasure S)
    (e : S → T) (he : Topology.IsInducing e)
    (h : Tendsto (fun n ↦ (μ n).map e) atTop (𝓝 (ν.map e))) :
    Tendsto μ atTop (𝓝 ν) := by
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  obtain ⟨U, hU, rfl⟩ := he.isOpen_iff.mp hG
  simpa only [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply he.continuous.measurable hU.measurableSet] using
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU

/-- On a finite product of separable metric spaces, products of bounded continuous
coordinate tests determine weak convergence. -/
theorem tendsto_of_tensorTests {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, MetricSpace (S i)] [∀ i, SeparableSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    (μ : ℕ → ProbabilityMeasure ((i : ι) → S i)) (ν : ProbabilityMeasure ((i : ι) → S i))
    (ht : ∀ f : (i : ι) → S i →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, ∏ i, f i (x i) ∂(μ n : Measure ((i : ι) → S i))) atTop
        (𝓝 (∫ x, ∏ i, f i (x i) ∂(ν : Measure ((i : ι) → S i))))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  let := PiCountable.metricSpace (F := fun _ : ℕ ↦ unitInterval)
  choose e he using fun i ↦ Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := S i)
  let E : ((i : ι) → S i) → (ι → ℕ → unitInterval) := fun x i ↦ e i (x i)
  have hE : Topology.IsEmbedding E := Topology.IsEmbedding.piMap he
  apply tendsto_of_isInducing_map μ ν E hE.isInducing
  apply tendsto_of_tensorTests_compact
  intro f
  have H := ht (fun i ↦ (f i).compContinuous ⟨e i, (he i).continuous⟩)
  have hfm : StronglyMeasurable (fun x : ι → ℕ → unitInterval ↦ ∏ i, f i (x i)) := by fun_prop
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map hE.continuous.measurable.aemeasurable hfm.aestronglyMeasurable,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using H

/-- Convergence of all initial marginal laws implies convergence on a countable product. -/
theorem tendsto_of_initial_marginals {S : ℕ → Type*}
    [∀ i, MetricSpace (S i)] [∀ i, SeparableSpace (S i)]
    [∀ i, MeasurableSpace (S i)] [∀ i, BorelSpace (S i)]
    (μ : ℕ → ProbabilityMeasure ((i : ℕ) → S i)) (ν : ProbabilityMeasure ((i : ℕ) → S i))
    (h : ∀ m : ℕ, Tendsto (fun n ↦ (μ n).map (fun x (k : Fin m) ↦ x k)) atTop
      (𝓝 (ν.map (fun x (k : Fin m) ↦ x k)))) :
    Tendsto μ atTop (𝓝 ν) := by
  let := PiCountable.metricSpace (F := S)
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  obtain ⟨V, hV, hmono, hcover⟩ := open_eq_iUnion_initial_cylinders G hG
  rw [hcover, hmono.measure_iUnion]
  apply iSup_le
  intro m
  have hp : Measurable (fun x : (i : ℕ) → S i ↦ fun k : Fin m ↦ x k) := by fun_prop
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto (h m) (hV m)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hp (hV m).measurableSet] at H
  apply H.trans
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ measure_mono (fun x hx ↦ mem_iUnion.mpr ⟨m, hx⟩))

end Kallenberg.Internal.LimitTheorems
