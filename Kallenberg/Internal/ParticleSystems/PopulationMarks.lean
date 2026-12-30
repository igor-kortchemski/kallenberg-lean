/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsPopulations
public import Kallenberg.Internal.ParticleSystems.PopulationChecks
-- `import all` for the private declarations of this module that are used here
-- `ae_life_pos` and `ae_aliveAt_finite`
import all Kallenberg.Internal.ParticleSystems.PopulationChecks
import Kallenberg.Internal.ParticleSystems.SurvivorMarks
-- `import all` for the private declarations of this module that are used here
-- `hasCondDistrib_branchingTree`, `branchingTree_eq_sum_descendantCluster_of_finite` and the instance
-- `descLawClusterKernelIsMarkovKernel`
import all Kallenberg.Internal.ParticleSystems.DescendantLaw
-- `import all` for the private `measurable_branchPosition`
import all Kallenberg.Internal.ParticleSystems.LabelPositions
import Kallenberg.Internal.ParticleSystems.ClusterMarks
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.ThinningProcesses
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Auxiliary results: Superposition of independent thinnings and markings

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BranchingPopulations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

/-! ### Kernels compatible with sums of point measures -/

section Superposition

variable {S T U : Type*} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [Bornology S]

/-- A kernel between spaces of measures is compatible with the sums of point measures: the image of
`0` is `0`, and the image of `μ + ν` is the sum of independent images of `μ` and `ν`. -/
structure PopulationMarks.IsSuperposable (K : Kernel (Measure S) (Measure T)) : Prop where
  zero : K 0 = Measure.dirac 0
  add : ∀ μ ν : Measure S, μ.IsPointMeasure → ν.IsPointMeasure → K (μ + ν) = ((K μ).prod (K ν)).map fun p ↦ p.1 + p.2

/-- The image of a superposable kernel under a measurable additive map is superposable. -/
theorem PopulationMarks.IsSuperposable.map {K : Kernel (Measure S) (Measure T)} [IsMarkovKernel K] (hK : PopulationMarks.IsSuperposable K)
    {g : Measure T → Measure U} (hg : Measurable g) (h0 : g 0 = 0) (hadd : ∀ a b, g (a + b) = g a + g b) :
    PopulationMarks.IsSuperposable (K.map g) := by
  refine ⟨?_, fun μ ν hμ hν ↦ ?_⟩
  · rw [Kernel.map_apply _ hg, hK.zero, Measure.map_dirac' hg, h0]
  · rw [Kernel.map_apply _ hg, Kernel.map_apply _ hg, Kernel.map_apply _ hg, hK.add μ ν hμ hν, Measure.map_map hg (by fun_prop),
      Measure.map_prod_map _ _ hg hg, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext p
    exact hadd _ _

/-- The product measure on a disjoint union of two index sets is the product of the two product
measures. -/
private lemma infinitePi_sum {ι κ X : Type*} [MeasurableSpace X] (μ : ι ⊕ κ → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.infinitePi fun i ↦ μ (Sum.inl i)).prod (Measure.infinitePi fun j ↦ μ (Sum.inr j))).map
      (fun p : (ι → X) × (κ → X) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → X)) = Measure.infinitePi μ := by
  have hm : Measurable fun p : (ι → X) × (κ → X) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → X) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    cases i with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr i => exact (measurable_pi_apply i).comp measurable_snd
  refine Measure.eq_infinitePi μ fun s t ht ↦ ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : (fun p : (ι → X) × (κ → X) ↦ (Sum.elim p.1 p.2 : ι ⊕ κ → X)) ⁻¹' (Set.pi s t) =
      (Set.pi (s.toLeft : Set ι) fun i ↦ t (Sum.inl i)) ×ˢ (Set.pi (s.toRight : Set κ) fun i ↦ t (Sum.inr i)) := by
    ext p
    simp [Set.mem_pi]
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦ ht _, Measure.infinitePi_pi _ fun i _ ↦ ht _,
    Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]

variable [StandardBorelSpace S] [LocalizedSpace S]

/-- The kernel of the `ν`-transforms is compatible with the sums of point measures. -/
theorem PopulationMarks.isSuperposable_transformKernel (ν : Kernel S T) [IsMarkovKernel ν] :
    PopulationMarks.IsSuperposable (transformKernel ν) := by
  have hTK : IsTransformKernel ν (transformKernel ν) := (Kallenberg.isTransformKernel_transformKernel ν).1
  refine ⟨?_, fun μ μ' hμ hμ' ↦ ?_⟩
  · have hs : (Measure.sum fun i : Empty ↦ Measure.dirac ((fun j : Empty ↦ (j.elim : S)) i)).IsBoundedlyFinite := by
      simpa using (inferInstance : (0 : Measure S).IsBoundedlyFinite)
    have h := hTK.apply_sum_dirac Empty (fun j ↦ j.elim) hs
    rw [show (Measure.sum fun i : Empty ↦ Measure.dirac ((fun j : Empty ↦ (j.elim : S)) i)) = (0 : Measure S) by simp] at h
    rw [h, transformLaw, show (fun t : Empty → T ↦ Measure.sum fun i ↦ Measure.dirac (t i)) = fun _ ↦ (0 : Measure T) by funext t; simp,
      Measure.map_const]
    simp
  · have hb := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hμ
    have hb' := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hμ'
    obtain ⟨ι, hι, s, rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb hμ
    obtain ⟨κ, hκ, s', rfl⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hb' hμ'
    have hsum : (Measure.sum fun i ↦ Measure.dirac (s i)) + (Measure.sum fun i ↦ Measure.dirac (s' i)) =
        Measure.sum fun i : ι ⊕ κ ↦ Measure.dirac (Sum.elim s s' i) := by
      ext B hB
      rw [Measure.add_apply, Measure.sum_apply _ hB, Measure.sum_apply _ hB, Measure.sum_apply _ hB,
        ENNReal.summable.tsum_sum ENNReal.summable]
      rfl
    have hbs : (Measure.sum fun i : ι ⊕ κ ↦ Measure.dirac (Sum.elim s s' i)).IsBoundedlyFinite := by
      rw [← hsum]
      refine ⟨fun B hB ↦ ?_⟩
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.2 ⟨hb.measure_lt_top_of_isBounded hB, hb'.measure_lt_top_of_isBounded hB⟩
    have hm (α : Type) [Countable α] : Measurable fun t : α → T ↦ Measure.sum fun i ↦ Measure.dirac (t i) :=
      Kallenberg.Internal.PointProcesses.measurable_sum_dirac
    rw [hsum, hTK.apply_sum_dirac _ _ hbs, hTK.apply_sum_dirac _ _ hb, hTK.apply_sum_dirac _ _ hb', transformLaw, transformLaw, transformLaw,
      Measure.map_prod_map _ _ (hm ι) (hm κ), Measure.map_map (by fun_prop) ((hm ι).prodMap (hm κ)),
      ← infinitePi_sum fun i ↦ ν (Sum.elim s s' i), Measure.map_map (hm _) ?_]
    · congr 1
      funext p
      ext B hB
      simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Measure.add_apply]
      rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ENNReal.summable.tsum_sum ENNReal.summable]
      rfl
    · refine measurable_pi_iff.2 fun i ↦ ?_
      cases i with
      | inl i => exact (measurable_pi_apply i).comp measurable_fst
      | inr i => exact (measurable_pi_apply i).comp measurable_snd

/-- The kernel of the `p`-thinnings is compatible with the sums of point measures. -/
theorem PopulationMarks.isSuperposable_thinningKernel {p : S → I} (hp : Measurable p) :
    PopulationMarks.IsSuperposable (thinningKernel p) := by
  have hmk : IsMarkovKernel (randomizationKernel (Kernel.const S (volume : Measure I))) := by
    rw [randomizationKernel]
    infer_instance
  have hT : IsMarkovKernel (transformKernel (randomizationKernel (Kernel.const S (volume : Measure I)))) :=
    (Kallenberg.isTransformKernel_transformKernel _).1.isMarkovKernel
  refine (PopulationMarks.isSuperposable_transformKernel (randomizationKernel (Kernel.const S (volume : Measure I)))).map
    (Kallenberg.Internal.PointProcesses.measurable_thinningMap hp) ?_ fun a b ↦ ?_
  · simp
  · rw [Measure.restrict_add, Measure.map_add _ _ measurable_fst]

/-- One generation of a branching process is compatible with the sums of point measures. -/
theorem PopulationMarks.isSuperposable_clusterStepKernel (ν : Kernel S (Measure S)) [IsMarkovKernel ν] :
    PopulationMarks.IsSuperposable (clusterStepKernel ν) := by
  have hT : IsMarkovKernel (transformKernel ν) := (Kallenberg.isTransformKernel_transformKernel ν).1.isMarkovKernel
  refine (PopulationMarks.isSuperposable_transformKernel ν).map Measure.measurable_join (by simp [Measure.join]) fun a b ↦ ?_
  ext B hB
  rw [Measure.add_apply, Measure.join_apply hB, Measure.join_apply hB, Measure.join_apply hB, lintegral_add_measure]

/-! ### Sums of independent pairs -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {K : Kernel (Measure S) (Measure T)} [IsMarkovKernel K]

/-- Two independent pairs `(ξ, ζ)`, `(ξ', ζ')`, where the second component has, given the first, the
law of one superposable kernel: the sum of the second components has the same conditional law, given
the sum of the first ones. -/
theorem PopulationMarks.IsSuperposable.hasCondDistrib_add (hK : PopulationMarks.IsSuperposable K) {ξ ξ' : Ω → Measure S} {ζ ζ' : Ω → Measure T}
    (hξ : Measurable ξ) (hξ' : Measurable ξ') (hζ : Measurable ζ) (hζ' : Measurable ζ')
    (hp : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure) (hp' : ∀ᵐ ω ∂P, (ξ' ω).IsPointMeasure)
    (h : HasCondDistrib ζ ξ K P) (h' : HasCondDistrib ζ' ξ' K P)
    (hind : IndepFun (fun ω ↦ (ξ ω, ζ ω)) (fun ω ↦ (ξ' ω, ζ' ω)) P) :
    HasCondDistrib (fun ω ↦ ζ ω + ζ' ω) (fun ω ↦ ξ ω + ξ' ω) K P := by
  have hQ : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hQ' : IsProbabilityMeasure (P.map ξ') := (Measure.isProbabilityMeasure_map_iff hξ'.aemeasurable).2 inferInstance
  have hpQ : ∀ᵐ x ∂P.map ξ, x.IsPointMeasure := (ae_map_iff hξ.aemeasurable Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure).2 hp
  have hpQ' : ∀ᵐ x ∂P.map ξ', x.IsPointMeasure := (ae_map_iff hξ'.aemeasurable Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure).2 hp'
  have hindξ : P.map (fun ω ↦ (ξ ω, ξ' ω)) = (P.map ξ).prod (P.map ξ') :=
    (hind.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map hξ.aemeasurable hξ'.aemeasurable
  have hpair := hind.map_prod_eq_prod_map_map (hξ.prodMk hζ).aemeasurable (hξ'.prodMk hζ').aemeasurable
  rw [h.map_eq, h'.map_eq] at hpair
  refine ⟨by fun_prop, Measure.ext fun C hC ↦ ?_⟩
  let g : (Measure S × Measure T) × (Measure S × Measure T) → ℝ≥0∞ :=
    fun q ↦ C.indicator (fun _ ↦ 1) (q.1.1 + q.2.1, q.1.2 + q.2.2)
  have hadd : Measurable fun q : (Measure S × Measure T) × (Measure S × Measure T) ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2) := by fun_prop
  have hg : Measurable g := (measurable_const.indicator hC).comp hadd
  have hR : Measurable fun x : Measure S ↦ K x (Prod.mk x ⁻¹' C) := Kernel.measurable_kernel_prodMk_left hC
  have hRadd : Measurable fun q : Measure S × Measure S ↦ K (q.1 + q.2) (Prod.mk (q.1 + q.2) ⁻¹' C) :=
    hR.comp (measurable_fst.add measurable_snd)
  have hinner : ∀ x x' : Measure S, x.IsPointMeasure → x'.IsPointMeasure →
      ∫⁻ z, ∫⁻ z', g ((x, z), (x', z')) ∂K x' ∂K x = K (x + x') (Prod.mk (x + x') ⁻¹' C) := by
    intro x x' hx hx'
    have hC' : MeasurableSet (Prod.mk (x + x') ⁻¹' C : Set (Measure T)) := measurable_prodMk_left hC
    have hm : Measurable fun a : Measure T × Measure T ↦ (Prod.mk (x + x') ⁻¹' C).indicator (1 : Measure T → ℝ≥0∞) (a.1 + a.2) :=
      (measurable_one.indicator hC').comp (measurable_fst.add measurable_snd)
    rw [hK.add x x' hx hx', ← lintegral_indicator_one hC', lintegral_map (measurable_one.indicator hC') (by fun_prop),
      lintegral_prod _ hm.aemeasurable]
    rfl
  calc P.map (fun ω ↦ (ξ ω + ξ' ω, ζ ω + ζ' ω)) C
      = ∫⁻ ω, g ((ξ ω, ζ ω), (ξ' ω, ζ' ω)) ∂P := by
        rw [Measure.map_apply (by fun_prop) hC, ← lintegral_indicator_one (by measurability)]
        rfl
    _ = ∫⁻ q, g q ∂((P.map ξ ⊗ₘ K).prod (P.map ξ' ⊗ₘ K)) := by
        rw [← hpair, lintegral_map hg (by fun_prop)]
    _ = ∫⁻ x, ∫⁻ z, ∫⁻ x', ∫⁻ z', g ((x, z), (x', z')) ∂K x' ∂P.map ξ' ∂K x ∂P.map ξ := by
        rw [lintegral_prod _ hg.aemeasurable, Measure.lintegral_compProd hg.lintegral_prod_right']
        refine lintegral_congr fun x ↦ lintegral_congr fun z ↦ ?_
        exact Measure.lintegral_compProd (hg.comp measurable_prodMk_left)
    _ = ∫⁻ x, ∫⁻ x', ∫⁻ z, ∫⁻ z', g ((x, z), (x', z')) ∂K x' ∂K x ∂P.map ξ' ∂P.map ξ := by
        refine lintegral_congr fun x ↦ lintegral_lintegral_swap ?_
        refine Measurable.aemeasurable ?_
        exact Measurable.lintegral_kernel_prod_right' (κ := K.comap (fun p : Measure T × Measure S ↦ p.2) measurable_snd)
          (f := fun q : (Measure T × Measure S) × Measure T ↦ g ((x, q.1.1), (q.1.2, q.2))) (hg.comp (by fun_prop))
    _ = ∫⁻ x, ∫⁻ x', K (x + x') (Prod.mk (x + x') ⁻¹' C) ∂P.map ξ' ∂P.map ξ := by
        refine lintegral_congr_ae (hpQ.mono fun x hx ↦ lintegral_congr_ae (hpQ'.mono fun x' hx' ↦ ?_))
        exact hinner x x' hx hx'
    _ = ∫⁻ q, K (q.1 + q.2) (Prod.mk (q.1 + q.2) ⁻¹' C) ∂(P.map ξ).prod (P.map ξ') :=
        (lintegral_prod _ hRadd.aemeasurable).symm
    _ = ∫⁻ ω, K (ξ ω + ξ' ω) (Prod.mk (ξ ω + ξ' ω) ⁻¹' C) ∂P := by
        rw [← hindξ, lintegral_map hRadd (hξ.prodMk hξ')]
    _ = ((P.map fun ω ↦ ξ ω + ξ' ω) ⊗ₘ K) C := by
        rw [Measure.compProd_apply hC, lintegral_map hR (by fun_prop)]

/-- A finite family of independent pairs `(ξ i, ζ i)`, where the second component has, given the
first, the law of one superposable kernel: the sum of the second components has the same conditional
law, given the sum of the first ones. -/
theorem PopulationMarks.IsSuperposable.hasCondDistrib_sum (hK : PopulationMarks.IsSuperposable K) {ι : Type*} {ξ : ι → Ω → Measure S}
    {ζ : ι → Ω → Measure T} (hξ : ∀ i, Measurable (ξ i)) (hζ : ∀ i, Measurable (ζ i)) (hp : ∀ i, ∀ᵐ ω ∂P, (ξ i ω).IsPointMeasure)
    (h : ∀ i, HasCondDistrib (ζ i) (ξ i) K P) (hind : iIndepFun (fun i ω ↦ (ξ i ω, ζ i ω)) P) (J : Finset ι) :
    HasCondDistrib (fun ω ↦ ∑ i ∈ J, ζ i ω) (fun ω ↦ ∑ i ∈ J, ξ i ω) K P := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨by fun_prop, Measure.ext fun C hC ↦ ?_⟩
    rw [Measure.map_const, Measure.map_const]
    simp only [measure_univ, one_smul]
    rw [Measure.compProd_apply hC, lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left hC), hK.zero, Measure.dirac_apply' _ hC,
      Measure.dirac_apply' _ (measurable_prodMk_left hC)]
    rfl
  | insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum := (hind.indepFun_finset {i} J (Finset.disjoint_singleton_left.2 hi) fun i ↦ (hξ i).prodMk (hζ i)).comp
      (φ := fun q ↦ q ⟨i, Finset.mem_singleton_self i⟩) (ψ := fun q ↦ (∑ j : J, (q j).1, ∑ j : J, (q j).2))
      (measurable_pi_apply (X := fun _ : ({i} : Finset ι) ↦ Measure S × Measure T) ⟨i, Finset.mem_singleton_self i⟩) (by fun_prop)
    have hpJ : ∀ᵐ ω ∂P, (∑ j ∈ J, ξ j ω).IsPointMeasure := by
      have hall : ∀ᵐ ω ∂P, ∀ j ∈ J, (ξ j ω).IsPointMeasure := (ae_ball_iff J.countable_toSet).2 fun j _ ↦ hp j
      filter_upwards [hall] with ω hω B hB hb
      choose! n hn using fun j (hj : j ∈ J) ↦ hω j hj B hB hb
      refine ⟨∑ j ∈ J, n j, ?_⟩
      rw [Measure.finsetSum_apply, Finset.sum_congr rfl hn]
      push_cast
      rfl
    refine hK.hasCondDistrib_add (hξ i) (Finset.measurable_sum _ fun j _ ↦ hξ j) (hζ i) (Finset.measurable_sum _ fun j _ ↦ hζ j) (hp i) hpJ (h i) ih ?_
    convert hsum using 1
    · rfl
    funext ω
    exact Prod.ext (Finset.sum_coe_sort J fun j ↦ ξ j ω).symm (Finset.sum_coe_sort J fun j ↦ ζ j ω).symm

end Superposition

/-! ### Integration over an independent variable -/

/-- If `X` is independent of `Z`, and if for every fixed `x` the variable `G (x, Z)` has, given
`F (x, Z)`, the law of one kernel `K`, then `G (X, Z)` has the same conditional law, given
`F (X, Z)`. -/
theorem PopulationMarks.hasCondDistrib_of_indepFun {Ω α β γ δ : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSpace δ] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P)
    {F : α × β → γ} {G : α × β → δ} (hF : Measurable F) (hG : Measurable G) {K : Kernel γ δ} [IsMarkovKernel K]
    (h : ∀ x, HasCondDistrib (fun ω ↦ G (x, Z ω)) (fun ω ↦ F (x, Z ω)) K P) :
    HasCondDistrib (fun ω ↦ G (X ω, Z ω)) (fun ω ↦ F (X ω, Z ω)) K P := by
  have hQ : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hQ' : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  have hpair := hind.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
  refine ⟨by fun_prop, Measure.ext fun C hC ↦ ?_⟩
  have hR : Measurable fun x : γ ↦ K x (Prod.mk x ⁻¹' C) := Kernel.measurable_kernel_prodMk_left hC
  have hRF : Measurable fun q : α × β ↦ K (F q) (Prod.mk (F q) ⁻¹' C) := hR.comp hF
  have hFG : Measurable fun q : α × β ↦ (F q, G q) := hF.prodMk hG
  have hL : Measurable fun q : α × β ↦ C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F q, G q) := (measurable_const.indicator hC).comp hFG
  have hslice : ∀ x, ∫⁻ z, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (x, z), G (x, z)) ∂P.map Z =
      ∫⁻ z, K (F (x, z)) (Prod.mk (F (x, z)) ⁻¹' C) ∂P.map Z := by
    intro x
    have hFx : Measurable fun ω ↦ F (x, Z ω) := by fun_prop
    have hGx : Measurable fun ω ↦ G (x, Z ω) := by fun_prop
    have hx := congrArg (fun μ : Measure (γ × δ) ↦ μ C) (h x).map_eq
    simp only at hx
    rw [Measure.compProd_apply hC, lintegral_map hR hFx, Measure.map_apply (hFx.prodMk hGx) hC,
      ← lintegral_indicator_one ((hFx.prodMk hGx) hC)] at hx
    have hLx : Measurable fun z ↦ C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (x, z), G (x, z)) := hL.comp measurable_prodMk_left
    have hRx : Measurable fun z ↦ K (F (x, z)) (Prod.mk (F (x, z)) ⁻¹' C) := hRF.comp measurable_prodMk_left
    rw [lintegral_map hLx hZ, lintegral_map hRx hZ]
    exact hx
  calc P.map (fun ω ↦ (F (X ω, Z ω), G (X ω, Z ω))) C
      = ∫⁻ ω, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (X ω, Z ω), G (X ω, Z ω)) ∂P := by
        have hc : Measurable fun ω ↦ (F (X ω, Z ω), G (X ω, Z ω)) := by fun_prop
        rw [Measure.map_apply hc hC, ← lintegral_indicator_one (hc hC)]
        rfl
    _ = ∫⁻ q, C.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F q, G q) ∂(P.map X).prod (P.map Z) := by
        rw [← hpair, lintegral_map hL (hX.prodMk hZ)]
    _ = ∫⁻ q, K (F q) (Prod.mk (F q) ⁻¹' C) ∂(P.map X).prod (P.map Z) := by
        rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hRF.aemeasurable]
        exact lintegral_congr hslice
    _ = ∫⁻ ω, K (F (X ω, Z ω)) (Prod.mk (F (X ω, Z ω)) ⁻¹' C) ∂P := by
        rw [← hpair, lintegral_map hRF (hX.prodMk hZ)]
    _ = ((P.map fun ω ↦ F (X ω, Z ω)) ⊗ₘ K) C := by
        rw [Measure.compProd_apply hC, lintegral_map hR (by fun_prop)]

/-! ### Measurability of sums over random index sets -/

/-- A sum of measures over a random subset of a countable set is measurable, if the events "the
index `v` belongs to the subset" and the terms are measurable. -/
theorem PopulationMarks.measurable_sum_subtype {α V T : Type*} [MeasurableSpace α] [Countable V] [MeasurableSpace T] {A : α → Set V}
    (hA : ∀ v, MeasurableSet {a | v ∈ A a}) {μ : V → α → Measure T} (hμ : ∀ v, Measurable (μ v)) :
    Measurable fun a ↦ Measure.sum fun v : A a ↦ μ v a := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have h : ∀ a, (Measure.sum fun v : A a ↦ μ v a) B = ∑' v, if v ∈ A a then μ v a B else 0 := by
    intro a
    rw [Measure.sum_apply _ hB, tsum_subtype (A a) fun v ↦ μ v a B]
    exact tsum_congr fun v ↦ by simp [Set.indicator]
  simp_rw [h]
  exact Measurable.tsum fun v ↦ Measurable.ite (hA v) ((Measure.measurable_coe hB).comp (hμ v)) measurable_const

section Forest

variable {Ω ι : Type*} [Countable ι] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → RootConfiguration ι d}
  {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool} {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => Kallenberg.Internal.JumpProcess.Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))

/-- For a jointly measurable functional `f` of a position and the coded input of a tree, the sum of
`f` over the members of a finite population is jointly measurable in the population and in the
inputs of all the labels. -/
theorem PopulationMarks.measurable_sum_roots {T : Type*} [MeasurableSpace T] {f : E × F → Measure T} (hf : Measurable f) :
    Measurable fun q : RootConfiguration ι d × (ι → F) ↦ ∑ i : q.1.1, f (q.1.2 i, q.2 i) := by
  have h : ∀ q : RootConfiguration ι d × (ι → F), ∑ i : q.1.1, f (q.1.2 i, q.2 i) =
      Measure.sum fun i : (q.1.1 : Set ι) ↦ f (rootAt (i : ι) q.1, q.2 i) := by
    intro q
    rw [← Measure.sum_fintype]
    congr 1
    funext i
    have hi : (i : ι) ∈ q.1.1 := i.2
    simp [rootAt, hi]
  simp_rw [h]
  exact PopulationMarks.measurable_sum_subtype (A := fun q : RootConfiguration ι d × (ι → F) ↦ (q.1.1 : Set ι))
    (μ := fun i q ↦ f (rootAt i q.1, q.2 i)) (fun i ↦ measurable_fst (measurableSet_rootConfiguration_mem i))
    fun i ↦ hf.comp (((measurable_rootAt i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))

/-- Superposition over a random finite population: let `f`, `g` be measurable functionals of the
position of a root and of the input of its tree, with values in the spaces of measures, such that
`f` is a point process. If, for every label and every fixed position of the root, `g` has, given
`f`, the law of one superposable kernel `K`, then the sum of `g` over the initial population of a
Brownian forest has, given the sum of `f`, the law of `K`. -/
theorem PopulationMarks.hasCondDistrib_forest (hF : IsBrownianForest X₀ L D W P) {T : Type*} [MeasurableSpace T] {K : Kernel (Measure E) (Measure T)}
    [IsMarkovKernel K] (hK : PopulationMarks.IsSuperposable K) {f : E × F → Measure E} {g : E × F → Measure T} (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ i x, ∀ᵐ ω ∂P, (f (x, PopulationChecks.codedInput hF i ω)).IsPointMeasure)
    (h : ∀ i x, HasCondDistrib (fun ω ↦ g (x, PopulationChecks.codedInput hF i ω)) (fun ω ↦ f (x, PopulationChecks.codedInput hF i ω)) K P) :
    HasCondDistrib (fun ω ↦ ∑ i : (X₀ ω).1, g ((X₀ ω).2 i, PopulationChecks.codedInput hF i ω))
      (fun ω ↦ ∑ i : (X₀ ω).1, f ((X₀ ω).2 i, PopulationChecks.codedInput hF i ω)) K P := by
  have hc := PopulationChecks.measurable_codedInput hF
  refine PopulationMarks.hasCondDistrib_of_indepFun (Z := fun ω i ↦ PopulationChecks.codedInput hF i ω) hF.measurable_roots (measurable_pi_iff.2 hc)
    (PopulationChecks.indepFun_roots_codedInputs hF) (PopulationMarks.measurable_sum_roots hf) (PopulationMarks.measurable_sum_roots hg) fun c ↦ ?_
  refine hK.hasCondDistrib_sum (ι := c.1) (ξ := fun i ω ↦ f (c.2 i, PopulationChecks.codedInput hF i ω))
    (ζ := fun i ω ↦ g (c.2 i, PopulationChecks.codedInput hF i ω)) (fun i ↦ hf.comp (measurable_const.prodMk (hc i)))
    (fun i ↦ hg.comp (measurable_const.prodMk (hc i))) (fun i ↦ hp i _) (fun i ↦ h i _) ?_ Finset.univ
  exact ((PopulationChecks.iIndepFun_codedInputs hF).precomp (g := fun i : c.1 ↦ (i : ι)) Subtype.val_injective).comp
    (fun i z ↦ (f (c.2 i, z), g (c.2 i, z))) fun i ↦ (hf.comp measurable_prodMk_left).prodMk (hg.comp measurable_prodMk_left)

/-- The marked point process of the ancestors at time `s` with their clusters at time `s + h`, as a
function of the position of the root and of the coded input of the tree. -/
private noncomputable def codedMarks (s h : ℝ≥0) (p : E × F) : Measure (E × Measure E) :=
  markedSum p.1 (fun u (_ : Unit) ↦ Kallenberg.Internal.JumpProcess.treeLife p.2.1 u) (fun u _ ↦ Kallenberg.Internal.JumpProcess.treeSplit p.2.1 u) (fun u r _ ↦ p.2.2 u r) s h ()

private lemma measurable_codedMarks (s h : ℝ≥0) : Measurable (codedMarks (d := d) s h) := by
  have halive : ∀ (t : ℝ≥0) (v : List Bool),
      MeasurableSet {p : E × F | v ∈ aliveAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) t} := fun t v ↦
    (measurable_const.prodMk (measurable_fst.comp measurable_snd) : Measurable fun p : E × F ↦ (t, p.2.1)) (LabelPositions.member v)
  have hpos : ∀ (t : ℝ≥0) (v : List Bool),
      Measurable fun p : E × F ↦ branchPosition p.1 (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (fun u r ↦ p.2.2 u r) v t := fun t v ↦
    (measurable_branchPosition v).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd) : Measurable fun p : E × F ↦ (p.1, t, p.2))
  refine PopulationMarks.measurable_sum_subtype
    (A := fun p : E × F ↦ ancestorsAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) s (s + h))
    (μ := fun v p ↦ Measure.dirac (branchPosition p.1 (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (fun u r ↦ p.2.2 u r) v s,
      descendantCluster p.1 (fun u (_ : Unit) ↦ Kallenberg.Internal.JumpProcess.treeLife p.2.1 u) (fun u _ ↦ Kallenberg.Internal.JumpProcess.treeSplit p.2.1 u)
        (fun u r _ ↦ p.2.2 u r) (s + h) v ())) (fun v ↦ ?_) fun v ↦ ?_
  · have hset : {p : E × F | v ∈ ancestorsAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) s (s + h)} =
        {p : E × F | v ∈ aliveAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) s} ∩
          ⋃ w : List Bool, {p : E × F | w ∈ aliveAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) (s + h)} ∩
            {_p | v <+: w} := by
      ext p
      simp [ancestorsAt]
    rw [hset]
    exact (halive s v).inter (MeasurableSet.iUnion fun w ↦ (halive (s + h) w).inter (.const _))
  · refine Measure.measurable_dirac.comp ((hpos s v).prodMk ?_)
    exact PopulationMarks.measurable_sum_subtype
      (A := fun p : E × F ↦ {w | w ∈ aliveAt (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (Kallenberg.Internal.JumpProcess.treeSplit p.2.1) (s + h) ∧ v <+: w})
      (μ := fun w p ↦ Measure.dirac (branchPosition p.1 (Kallenberg.Internal.JumpProcess.treeLife p.2.1) (fun u r ↦ p.2.2 u r) w (s + h)))
      (fun w ↦ (halive (s + h) w).inter (.const _)) fun w ↦ Measure.measurable_dirac.comp (hpos (s + h) w)

/-! ### The two conclusions for a random finite population -/

/-- [kallenberg2021], Corollary 13.17 (i), for a random finite initial population: in a critical,
unit rate Brownian branching tree in `ℝ^d`, for `t = s + h`, the ancestors at time `s` of `ξ_t` form
a `p_h`-thinning `ζ_s^t` of `ξ_s`, where `p_h = (1 + h)⁻¹`. The case of one root at a fixed point is
`isThinning_ancestralTree`. -/
theorem isThinning_ancestralForest (hF : IsBrownianForest X₀ L D W P) (s h : ℝ≥0) :
    IsThinning (ancestralForest X₀ L D W (s + h) s) (branchingForest X₀ L D W s) (fun _ ↦ splittingSurvivalProb h) P := by
  have hK : IsMarkovKernel (thinningKernel fun _ : E ↦ splittingSurvivalProb h) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_thinningKernel measurable_const
  refine ⟨(isPointProcess_branchingForest hF s s).1, measurable_const, PopulationChecks.measurable_ancestralForest hF (s + h) s, ?_⟩
  exact PopulationMarks.hasCondDistrib_forest hF (PopulationMarks.isSuperposable_thinningKernel measurable_const)
      (PopulationChecks.measurable_branchingTree_joint _ s)
      (PopulationChecks.measurable_ancestralTree_joint _ (s + h) s)
    (fun i x ↦ (isPointProcess_branchingTree (hF.isBrownianBranching i) x s s).1.ae_isPointMeasure)
    fun i x ↦ (isThinning_ancestralTree (hF.isBrownianBranching i) x s h).hasCondDistrib

/-- [kallenberg2021], Corollary 13.17 (ii), for a random finite initial population, with the
conditioning made explicit: for `t = s + h`, the process `ξ_t` is almost surely the sum, over the
ancestors `v` at time `s` in all the trees, of the clusters of the descendants of `v`. The point
process of the pairs (position of `v`, cluster of `v`) is, given the ancestral process `ζ_s^t`, an
independent marking of `ζ_s^t`: its points, counted with multiplicity, receive independent marks,
and the mark of a point at `x` has the law `κ x` of a critical, unit rate Brownian branching tree of
age `h` started from one particle at `x`, conditioned to survive up to time `h`. The marking is that
of the point process, without the labels: nothing is said about the clusters indexed by the labels
of the ancestors, given only `ζ_s^t`. The law `κ x` is written with the variables of any label `i`,
and it is the same for all of them; if there is no label, all the processes are `0`. The last
assertion is the consequence for the sum. The case of one root at a fixed point is
`hasCondDistrib_descendantClusters`. -/
theorem hasCondDistrib_descendantClusters_branchingForest (hF : IsBrownianForest X₀ L D W P) (s h : ℝ≥0) :
    ∃ κ : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))), IsClusterKernel κ ∧
      (∀ i x, κ x = (P[|{ω | 0 < population (L i) (D i) h ω}]).map (branchingTree x (L i) (D i) (W i) h)) ∧
      (∀ᵐ ω ∂P, branchingForest X₀ L D W (s + h) ω = ∑ i : (X₀ ω).1,
        Measure.sum fun v : ancestorsAt (fun u ↦ L i u ω) (fun u ↦ D i u ω) s (s + h) ↦ descendantCluster ((X₀ ω).2 i) (L i) (D i) (W i) (s + h) v ω) ∧
      HasCondDistrib (fun ω ↦ ∑ i : (X₀ ω).1, Measure.sum fun v : ancestorsAt (fun u ↦ L i u ω) (fun u ↦ D i u ω) s (s + h) ↦
          Measure.dirac (branchPosition ((X₀ ω).2 i) (fun u ↦ L i u ω) (fun u r ↦ W i u r ω) v s, descendantCluster ((X₀ ω).2 i) (L i) (D i) (W i) (s + h) v ω))
        (ancestralForest X₀ L D W (s + h) s) (transformKernel (randomizationKernel κ)) P ∧
      HasCondDistrib (branchingForest X₀ L D W (s + h)) (ancestralForest X₀ L D W (s + h) s) (clusterStepKernel κ) P := by
  have hR : IsMarkovKernel (randomizationKernel (clusterKernel (d := d) h)) := by
    rw [randomizationKernel]
    infer_instance
  have hT : IsMarkovKernel (transformKernel (randomizationKernel (clusterKernel (d := d) h))) :=
    (Kallenberg.isTransformKernel_transformKernel _).1.isMarkovKernel
  have hC : IsMarkovKernel (clusterStepKernel (clusterKernel (d := d) h)) := (isMarkovKernel_clusterStepKernel _).1
  have hp : ∀ i x, ∀ᵐ ω ∂P, (LabelPositions.A x (s + h) s (PopulationChecks.codedInput hF i ω)).IsPointMeasure := fun i x ↦
    (isPointProcess_branchingTree (hF.isBrownianBranching i) x s (s + h)).2.1.ae_isPointMeasure
  refine ⟨clusterKernel (d := d) h, isClusterKernel_clusterKernel (isBrownianBranching_H d) h,
    fun i x ↦ clusterKernel_apply_conditional (hF.isBrownianBranching i) x h, ?_, ?_, ?_⟩
  · have hall : ∀ᵐ ω ∂P, ∀ i, (∀ u, 0 < L i u ω) ∧ ∀ t, (aliveAt (fun u ↦ L i u ω) (fun u ↦ D i u ω) t).Finite :=
      ae_all_iff.2 fun i ↦ (ae_life_pos (hF.isBrownianBranching i)).and (ae_aliveAt_finite (hF.isBrownianBranching i))
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ branchingTree_eq_sum_descendantCluster_of_finite s h ω (hω i).1 ((hω i).2 _) ((hω i).2 _)
  · exact PopulationMarks.hasCondDistrib_forest hF (PopulationMarks.isSuperposable_transformKernel _)
      (PopulationChecks.measurable_ancestralTree_joint _ (s + h) s)
      (measurable_codedMarks s h) hp
      fun i x ↦ hasCondDistrib_markedSum (hF.isBrownianBranching i) x s h
  · exact PopulationMarks.hasCondDistrib_forest hF (PopulationMarks.isSuperposable_clusterStepKernel _)
      (PopulationChecks.measurable_ancestralTree_joint _ (s + h) s)
      (PopulationChecks.measurable_branchingTree_joint _ (s + h)) hp
      fun i x ↦ hasCondDistrib_branchingTree (hF.isBrownianBranching i) x s h

end Forest

end Kallenberg.Internal.ParticleSystems
