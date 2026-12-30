/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.ParticleSystems.ClusterMarks
public import Kallenberg.Internal.ParticleSystems.PalmCenter
public import Kallenberg.Internal.ParticleSystems.SpatialShift
-- `import all` for the private `ae_exists_translate_eq_sum_add_dirac`
import all Kallenberg.Internal.ParticleSystems.PalmCenter
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
import Kallenberg.Internal.PalmMeasures.PalmDiracShift
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! # Auxiliary results: Selection among finitely many parents

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PalmTrees`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.SelectedFamily

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Measure (EuclideanSpace ℝ (Fin d))

/-! ### Bounded finiteness of finite sums -/

/-- A finite sum of boundedly finite measures is boundedly finite. -/
private lemma isBoundedlyFinite_finset_sum {ι : Type*} (s : Finset ι) {m : ι → M}
    (h : ∀ i ∈ s, (m i).IsBoundedlyFinite) : (∑ i ∈ s, m i).IsBoundedlyFinite where
  measure_lt_top_of_isBounded B hB := by
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i hi => (h i hi).measure_lt_top_of_isBounded hB

/-- A finite sum of boundedly finite measures is boundedly finite. -/
private lemma isBoundedlyFinite_sum {ι : Type*} [Fintype ι] {m : ι → M}
    (h : ∀ i, (m i).IsBoundedlyFinite) : (Measure.sum m).IsBoundedlyFinite := by
  rw [Measure.sum_fintype]
  exact isBoundedlyFinite_finset_sum Finset.univ fun i _ => h i

/-! ### Measurability of integrals against a random measure -/

/-- If `ξ` is a measurable random measure which is almost surely boundedly finite, then for a
jointly measurable `F`, the function `ω ↦ ∫⁻ z, F (ω, z) ∂(ξ ω)` is almost everywhere
measurable. -/
private lemma aemeasurable_lintegral_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → M} (hξ : Measurable ξ) (hbf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite)
    {F : Ω × E → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω => ∫⁻ z, F (ω, z) ∂(ξ ω)) P := by
  have hmeas : Measurable
      (fun ω => ∫⁻ z, F (ω, z) ∂(Internal.PalmMeasures.evalKernelComap ξ hξ ω)) :=
    Internal.PalmMeasures.measurable_lintegral_evalKernelComap hξ hF
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hbf] with ω hω
  simp only [Internal.PalmMeasures.evalKernelComap, Kernel.comap_apply]
  rw [Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hω]

/-- A sum of two boundedly finite measures is boundedly finite. -/
private lemma isBoundedlyFinite_add {a b : M} (ha : a.IsBoundedlyFinite) (hb : b.IsBoundedlyFinite) :
    (a + b).IsBoundedlyFinite where
  measure_lt_top_of_isBounded B hB := by
    rw [Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨ha.measure_lt_top_of_isBounded hB, hb.measure_lt_top_of_isBounded hB⟩

/-! ### The measurable shift -/

/-- On boundedly finite measures, the measurable shift is additive. -/
private lemma shift_add {a b : M} (ha : a.IsBoundedlyFinite) (hb : b.IsBoundedlyFinite) (z : E) :
    PalmCenter.shift z (a + b) = PalmCenter.shift z a + PalmCenter.shift z b := by
  rw [PalmCenter.shift_of_isBoundedlyFinite (isBoundedlyFinite_add ha hb),
    PalmCenter.shift_of_isBoundedlyFinite ha, PalmCenter.shift_of_isBoundedlyFinite hb]
  unfold Measure.translate
  rw [Measure.map_add _ _ (measurable_add_const z)]

/-! ### s-finiteness of the reduced Palm pair -/

/-- The joint centered Palm law is s-finite when the measure is s-finite. -/
private lemma sfin_centeredPalmPair {Q : Measure M} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) : SFinite (centeredPalmPair Q) := by
  rw [PalmCenter.pair hQ]
  infer_instance

/-- The joint reduced Palm law is s-finite when the measure is s-finite. -/
private lemma sfin_reducedPalmPair {Q : Measure M} [SFinite Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) : SFinite (reducedPalmPair Q) := by
  rw [reducedPalmPair]
  exact @Measure.instSFiniteMap _ _ _ _ _ _ (sfin_centeredPalmPair hQ)

/-! ### The infinite product of a kernel family -/

/-- Almost everywhere in an infinite product measure, a property that holds almost everywhere
for each coordinate holds for all coordinates. -/
private lemma ae_all_infinitePi {ι : Type*} [Countable ι] {Y : Type*} [MeasurableSpace Y]
    {m : ι → Measure Y} [∀ i, IsProbabilityMeasure (m i)] {p : Y → Prop}
    (hp : MeasurableSet {y : Y | p y}) (h : ∀ i, ∀ᵐ y ∂(m i), p y) :
    ∀ᵐ χ ∂(Measure.infinitePi m), ∀ i, p (χ i) := by
  refine (ae_all_iff (p := fun (χ : ι → Y) (i : ι) => p (χ i))).2 fun i => ?_
  have hi := h i
  rw [← Measure.infinitePi_map_eval (μ := m) i] at hi
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hp).1 hi

/-- The law of a coordinate and of the other coordinates, under the infinite product of a kernel
family on a finite index type. -/
private lemma map_split_infinitePi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : Kernel E M} [IsMarkovKernel ν] (x : ι → E) (i : ι) :
    (Measure.infinitePi (fun j => ν (x j))).map
        (fun χ => (χ i, fun j : {j : ι // j ≠ i} => χ j.1)) =
      (ν (x i)).prod (Measure.infinitePi (fun j : {j : ι // j ≠ i} => ν (x j.1))) := by
  let P := Measure.infinitePi (fun j => ν (x j))
  have h_indep : iIndepFun (fun j (χ : ι → M) => χ j) P :=
    iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  have hset := h_indep.indepFun_set ({i} : Set ι) ({i}ᶜ : Set ι) disjoint_compl_right
      (fun _ => measurable_pi_apply _)
  have hcomp : IndepFun (fun χ : ι → M => χ i) (fun χ (j : {j : ι // j ≠ i}) => χ j.1) P :=
    hset.comp (φ := fun (f : {j : ι // j = i} → M) => f ⟨i, rfl⟩) (measurable_pi_apply _) measurable_id
  have hmeas1 : Measurable (fun χ : ι → M => χ i) := measurable_pi_apply i
  have hmeas2 : Measurable (fun χ : ι → M => fun j : {j : ι // j ≠ i} => χ j.1) :=
    Measurable.of_eval fun j => measurable_pi_apply j.1
  have hprod := IndepFun.map_prod_eq_prod_map_map hmeas1.aemeasurable hmeas2.aemeasurable hcomp
  rw [hprod]
  congr 1
  · exact Measure.infinitePi_map_eval (μ := fun j => ν (x j)) i
  · exact Measure.infinitePi_map_restrict' (μ := fun j => ν (x j)) (I := ({i}ᶜ : Set ι))

/-! ### Selection among finitely many parents -/

set_option linter.style.haveILetI false in
/-- Selecting a point in one generation of a finite family of clusters: the sum of independent
clusters rooted at `x j` is seen from a point of the cluster of the parent `i` through
`reducedPalmPair (ν 0)`, with the clusters of the other parents shifted by `-x i`. -/
private lemma select_term {ι : Type} [Fintype ι] [DecidableEq ι]
    {ν : Kernel E M} (hk : IsClusterKernel ν) (hf : ∀ s, ∀ᵐ μ ∂ν s, IsFiniteMeasure μ)
    (hi : IsShiftInvariantCluster ν) (x : ι → E) (i : ι)
    {f : E × M → ℝ≥0∞} (hm : Measurable f) :
    (∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0) ∂(χ i)
        ∂(Measure.infinitePi (fun j => ν (x j)))) =
      ∫⁻ p, ∫⁻ ρ, f (x i + p.1, PalmCenter.shift (-p.1) ρ + p.2)
        ∂clusterStepKernel ν (Measure.sum fun j : {j : ι // j ≠ i} => Measure.dirac (x j.1 - x i))
        ∂reducedPalmPair (ν 0) := by
  classical
  haveI : IsMarkovKernel ν := hk.isMarkovKernel
  haveI : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  let S := {j : ι // j ≠ i}
  let P : Measure (ι → M) := Measure.infinitePi (fun j => ν (x j))
  let PS : Measure (S → M) := Measure.infinitePi (fun j : S => ν (x j.1))
  let R : Measure (E × M) := reducedPalmPair (ν 0)
  let KS : M := Measure.sum fun j : S => Measure.dirac (x j.1 - x i)
  let K : Measure M := clusterStepKernel ν KS
  have hbf_P : ∀ᵐ χ ∂P, ∀ j, (χ j).IsBoundedlyFinite :=
    ae_all_infinitePi BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
      (fun j => (hf (x j)).mono fun m hm => by
        haveI : IsFiniteMeasure m := hm
        exact inferInstance)
  -- splitting of a sum of measures
  have hsum_split : ∀ χ : ι → M, Measure.sum χ = χ i + Measure.sum (fun j : S => χ j.1) := by
    intro χ
    have h1 := Measure.sum_add_sum_compl ({i} : Set ι) χ
    rw [← h1]
    congr 1
    · rw [Measure.sum_fintype]
      rw [Finset.sum_eq_single_of_mem (⟨i, by simp⟩ : {j : ι // j ∈ ({i} : Set ι)}) (Finset.mem_univ _)
        (fun b _ hb => absurd (Subtype.ext (show b.1 = i from b.2)) hb)]
  -- definition of Φ and its measurability
  let Φ : M × (S → M) × E → ℝ≥0∞ := fun q =>
    f (q.2.2, PalmCenter.shift (-q.2.2) q.1 + PalmCenter.shift (-q.2.2) (Measure.sum q.2.1) - Measure.dirac 0)
  have hΦ : Measurable Φ := by
    refine hm.comp ?_
    have h1 : Measurable (fun q : M × (S → M) × E => PalmCenter.shift (-q.2.2) q.1) :=
      PalmCenter.measurable_shift.comp
        ((by fun_prop : Measurable (fun q : M × (S → M) × E => (-q.2.2, q.1))))
    have h2 : Measurable (fun q : M × (S → M) × E => PalmCenter.shift (-q.2.2) (Measure.sum q.2.1)) :=
      PalmCenter.measurable_shift.comp
        ((measurable_neg.comp (measurable_snd.comp measurable_snd)).prodMk
          ((Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).comp (measurable_fst.comp measurable_snd)))
    exact (measurable_snd.comp measurable_snd).prodMk
      ((Internal.PalmMeasures.measurable_sub_dirac 0).comp (h1.add h2))
  -- functional G
  let G : M × (S → M) → ℝ≥0∞ := fun q => ∫⁻ z, Φ (q.1, q.2, z) ∂q.1
  have hG_ae : AEMeasurable G ((ν (x i)).prod PS) := by
    let F : (M × (S → M)) × E → ℝ≥0∞ := fun p => Φ (p.1.1, p.1.2, p.2)
    have hF : Measurable F := hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    let Geval : M × (S → M) → ℝ≥0∞ := fun q => ∫⁻ z, F (q, z) ∂(Internal.PalmMeasures.evalKernelVersion q.1)
    have hGeval_meas : Measurable Geval :=
      Internal.PalmMeasures.measurable_lintegral_evalKernelComap (ξ := fun q : M × (S → M) => q.1) measurable_fst hF
    have hbf_prod : ∀ᵐ q ∂((ν (x i)).prod PS), q.1.IsBoundedlyFinite :=
      (Measure.quasiMeasurePreserving_fst (μ := ν (x i)) (ν := PS)).ae (hk.ae_isBoundedlyFinite (x i))
    have heq : Geval =ᵐ[((ν (x i)).prod PS)] G := by
      filter_upwards [hbf_prod] with q hq
      simp only [Geval, G, F, Φ]
      rw [Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hq]
    exact hGeval_meas.aemeasurable.congr heq
  -- rewriting the inner shift
  have hstep1 : (∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0) ∂(χ i) ∂P) =
      ∫⁻ χ, G (χ i, fun j : S => χ j.1) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hbf_P] with χ hχ
    have hbf_i : (χ i).IsBoundedlyFinite := hχ i
    have hbf_S : (Measure.sum (fun j : S => χ j.1)).IsBoundedlyFinite :=
      isBoundedlyFinite_sum fun j => hχ j.1
    have hshift : ∀ z, PalmCenter.shift (-z) (Measure.sum χ) =
        PalmCenter.shift (-z) (χ i) + PalmCenter.shift (-z) (Measure.sum (fun j : S => χ j.1)) := by
      intro z
      rw [hsum_split χ]
      exact shift_add hbf_i hbf_S (-z)
    simp only [G, Φ]
    refine lintegral_congr fun z => ?_
    rw [hshift z]
  -- now push map g
  let g : (ι → M) → M × (S → M) := fun χ => (χ i, fun j : S => χ j.1)
  have hg_meas : Measurable g :=
    (measurable_pi_apply i).prodMk (Measurable.of_eval fun j => measurable_pi_apply j.1)
  have hsplit : P.map g = (ν (x i)).prod PS := by
    simpa only [P, PS, g] using map_split_infinitePi (ν := ν) x i
  have hstep2 : (∫⁻ χ, G (g χ) ∂P) = ∫⁻ q, G q ∂((ν (x i)).prod PS) := by
    have hG' : AEMeasurable G (P.map g) := by
      rw [hsplit]; exact hG_ae
    rw [← lintegral_map' (g := g) (μ := P) (f := G) hG' hg_meas.aemeasurable]
    rw [hsplit]
  rw [hstep1, hstep2]
  rw [lintegral_prod G hG_ae]
  -- change of variables by translation of the families
  let PS' : Measure (S → M) := Measure.infinitePi (fun j : S => ν (x j.1 - x i))
  let T : M × (S → M) → M × (S → M) :=
    fun q => (q.1.translate (x i), fun j : S => (q.2 j).translate (x i))
  have hT_meas : Measurable T := by
    have h1 : Measurable (fun q : M × (S → M) => q.1.translate (x i)) :=
      (Kallenberg.Internal.ErgodicTheory.measurable_translate (x i)).comp measurable_fst
    have h2 : Measurable (fun q : M × (S → M) => fun j : S => (q.2 j).translate (x i)) :=
      Measurable.of_eval fun j => (Kallenberg.Internal.ErgodicTheory.measurable_translate (x i)).comp
        ((measurable_pi_apply j).comp measurable_snd)
    exact h1.prodMk h2
  have hQ_eq : (ν (x i)).prod PS = ((ν 0).prod PS').map T := by
    have hν : (ν 0).map (Measure.translate (x i)) = ν (x i) := by
      simpa using (hi 0 (x i)).symm
    have hPS : PS'.map (fun b : S → M => fun j : S => (b j).translate (x i)) = PS := by
      have h := Measure.infinitePi_map_pi (μ := fun j : S => ν (x j.1 - x i))
        (f := fun _ : S => Measure.translate (x i)) (fun _ => (Kallenberg.Internal.ErgodicTheory.measurable_translate (x i)))
      simp only at h
      rw [h]
      congr 1
      funext j
      simpa [sub_add_cancel] using (hi (x j.1 - x i) (x i)).symm
    have hprod := Measure.map_prod_map (ν 0) PS' (Kallenberg.Internal.ErgodicTheory.measurable_translate (x i))
      (Measurable.of_eval fun j : S => (Kallenberg.Internal.ErgodicTheory.measurable_translate (x i)).comp (measurable_pi_apply j))
    simp only [Function.comp_apply] at hprod
    rw [hν, hPS] at hprod
    have hTeq : T = Prod.map (Measure.translate (x i)) (fun b : S → M => fun j : S => (b j).translate (x i)) := rfl
    rw [hTeq]
    exact hprod
  have hG_ae' : AEMeasurable G (((ν 0).prod PS').map T) := by
    rw [← hQ_eq]; exact hG_ae
  have hG_T_ae : AEMeasurable (fun q => G (T q)) ((ν 0).prod PS') :=
    hG_ae'.comp_measurable hT_meas
  rw [← lintegral_prod G hG_ae]
  rw [hQ_eq, lintegral_map' hG_ae' hT_meas.aemeasurable]
  let Q' : Measure (M × (S → M)) := (ν 0).prod PS'
  have hbf_Q' : ∀ᵐ q ∂Q', q.1.IsBoundedlyFinite ∧ ∀ j, (q.2 j).IsBoundedlyFinite := by
    have h1 : ∀ᵐ q ∂Q', q.1.IsBoundedlyFinite :=
      (Measure.quasiMeasurePreserving_fst (μ := ν 0) (ν := PS')).ae (hk.ae_isBoundedlyFinite 0)
    have h2 : ∀ᵐ b ∂PS', ∀ j, (b j).IsBoundedlyFinite :=
      ae_all_infinitePi BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
        (fun j => hk.ae_isBoundedlyFinite (x j.1 - x i))
    have h2' : ∀ᵐ q ∂Q', ∀ j, (q.2 j).IsBoundedlyFinite :=
      (Measure.quasiMeasurePreserving_snd (μ := ν 0) (ν := PS')).ae h2
    filter_upwards [h1, h2'] with q hq1 hq2
    exact ⟨hq1, hq2⟩
  let Kfun : M × (S → M) → ℝ≥0∞ := fun q =>
    ∫⁻ y, f (x i + y, PalmCenter.shift (-y) q.1 + PalmCenter.shift (-y) (Measure.sum q.2) - Measure.dirac 0) ∂q.1
  have hGT : ∀ᵐ q ∂Q', G (T q) = Kfun q := by
    filter_upwards [hbf_Q'] with q hq
    obtain ⟨hbf_a, hbf_b⟩ := hq
    have hbf_sum : (Measure.sum q.2).IsBoundedlyFinite := isBoundedlyFinite_sum hbf_b
    have hsum_trans : Measure.sum (fun j : S => (q.2 j).translate (x i)) = (Measure.sum q.2).translate (x i) := by
      unfold Measure.translate
      exact (Measure.map_sum (measurable_add_const (x i)).aemeasurable).symm
    have hG_unfold : G (T q) =
        ∫⁻ z, f (z, PalmCenter.shift (-z) (q.1.translate (x i)) +
          PalmCenter.shift (-z) ((Measure.sum q.2).translate (x i)) - Measure.dirac 0)
          ∂(q.1.translate (x i)) := by
      simp only [G, Φ, T]
      refine lintegral_congr fun z => ?_
      rw [hsum_trans]
    rw [hG_unfold]
    let H : E → ℝ≥0∞ := fun z => f (z, PalmCenter.shift (-z) (q.1.translate (x i)) +
      PalmCenter.shift (-z) ((Measure.sum q.2).translate (x i)) - Measure.dirac 0)
    have hH_meas : Measurable H := by
      have hsh1 : Measurable (fun z : E => PalmCenter.shift (-z) (q.1.translate (x i))) :=
        PalmCenter.measurable_shift.comp (measurable_neg.prodMk measurable_const)
      have hsh2 : Measurable (fun z : E => PalmCenter.shift (-z) ((Measure.sum q.2).translate (x i))) :=
        PalmCenter.measurable_shift.comp (measurable_neg.prodMk measurable_const)
      exact hm.comp (measurable_id.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp (hsh1.add hsh2)))
    change ∫⁻ z, H z ∂(q.1.translate (x i)) = Kfun q
    rw [show q.1.translate (x i) = Measure.map (fun y : E => y + x i) q.1 from rfl,
      lintegral_map hH_meas (measurable_add_const (x i))]
    refine lintegral_congr fun y => ?_
    have hshift1 : PalmCenter.shift (-(y + x i)) (q.1.translate (x i)) = PalmCenter.shift (-y) q.1 := by
      rw [PalmCenter.shift_of_isBoundedlyFinite
          (by simpa [Measure.translate, add_comm] using
            Kallenberg.Internal.PalmMeasures.isBoundedlyFinite_map_add_left hbf_a (x i)),
        PalmCenter.shift_of_isBoundedlyFinite hbf_a]
      rw [Kallenberg.Internal.ErgodicTheory.translate_translate]
      congr 1
      abel
    have hshift2 : PalmCenter.shift (-(y + x i)) ((Measure.sum q.2).translate (x i)) =
        PalmCenter.shift (-y) (Measure.sum q.2) := by
      rw [PalmCenter.shift_of_isBoundedlyFinite
          (by simpa [Measure.translate, add_comm] using
            Kallenberg.Internal.PalmMeasures.isBoundedlyFinite_map_add_left hbf_sum (x i)),
        PalmCenter.shift_of_isBoundedlyFinite hbf_sum]
      rw [Kallenberg.Internal.ErgodicTheory.translate_translate]
      congr 1
      abel
    simp only [H]
    rw [hshift1, hshift2, add_comm y (x i)]
  have hKfun_ae : AEMeasurable Kfun Q' := by
    have hbf : ∀ᵐ q ∂Q', q.1.IsBoundedlyFinite := hbf_Q'.mono fun q hq => hq.1
    have hF : Measurable (fun p : (M × (S → M)) × E =>
        f (x i + p.2, PalmCenter.shift (-p.2) p.1.1 + PalmCenter.shift (-p.2) (Measure.sum p.1.2) - Measure.dirac 0)) := by
      have hsh1 : Measurable (fun p : (M × (S → M)) × E => PalmCenter.shift (-p.2) p.1.1) :=
        PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk (measurable_fst.comp measurable_fst))
      have hsh2 : Measurable (fun p : (M × (S → M)) × E =>
          PalmCenter.shift (-p.2) (Measure.sum p.1.2)) :=
        PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk
          ((Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).comp (measurable_snd.comp measurable_fst)))
      have hx : Measurable (fun p : (M × (S → M)) × E => x i + p.2) :=
        measurable_const.add measurable_snd
      have hsub : Measurable (fun p : (M × (S → M)) × E =>
          PalmCenter.shift (-p.2) p.1.1 + PalmCenter.shift (-p.2) (Measure.sum p.1.2) - Measure.dirac 0) :=
        (Internal.PalmMeasures.measurable_sub_dirac 0).comp (hsh1.add hsh2)
      exact hm.comp (hx.prodMk hsub)
    exact aemeasurable_lintegral_apply measurable_fst hbf hF
  rw [lintegral_congr_ae hGT]
  let Kf : M × M → ℝ≥0∞ := fun p =>
    ∫⁻ y, f (x i + y, PalmCenter.shift (-y) p.1 + PalmCenter.shift (-y) p.2 - Measure.dirac 0) ∂p.1
  let U : M × (S → M) → M × M := fun q => (q.1, Measure.sum q.2)
  have hU_meas : Measurable U :=
    measurable_fst.prodMk ((Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).comp measurable_snd)
  have hK_eq : PS'.map Measure.sum = K := by
    have hbf_KS : KS.IsBoundedlyFinite :=
      isBoundedlyFinite_sum fun j => (inferInstance : (Measure.dirac (x j.1 - x i)).IsBoundedlyFinite)
    have h := clusterStepKernel_sum_dirac (ν := ν) (ι := S) (s := fun j : S => x j.1 - x i) hbf_KS
    exact h.symm
  have hQ'' : Q'.map U = (ν 0).prod K := by
    have hprod := Measure.map_prod_map (ν 0) PS' measurable_id (Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k))
    simp only [Measure.map_id] at hprod
    rw [hK_eq] at hprod
    have hUeq : Prod.map (id : M → M) Measure.sum = U := by
      funext q; rfl
    rw [hUeq] at hprod
    exact hprod.symm
  have hKf_ae : AEMeasurable Kf ((ν 0).prod K) := by
    let F : (M × M) × E → ℝ≥0∞ := fun p =>
      f (x i + p.2, PalmCenter.shift (-p.2) p.1.1 + PalmCenter.shift (-p.2) p.1.2 - Measure.dirac 0)
    have hF : Measurable F := by
      have hsh1 : Measurable (fun p : (M × M) × E => PalmCenter.shift (-p.2) p.1.1) :=
        PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk (measurable_fst.comp measurable_fst))
      have hsh2 : Measurable (fun p : (M × M) × E => PalmCenter.shift (-p.2) p.1.2) :=
        PalmCenter.measurable_shift.comp (measurable_snd.neg.prodMk (measurable_snd.comp measurable_fst))
      have hx : Measurable (fun p : (M × M) × E => x i + p.2) := measurable_const.add measurable_snd
      have hsub : Measurable (fun p : (M × M) × E =>
          PalmCenter.shift (-p.2) p.1.1 + PalmCenter.shift (-p.2) p.1.2 - Measure.dirac 0) :=
        (Internal.PalmMeasures.measurable_sub_dirac 0).comp (hsh1.add hsh2)
      exact hm.comp (hx.prodMk hsub)
    have hGeval : Measurable
        (fun p : M × M => ∫⁻ y, F (p, y) ∂(Internal.PalmMeasures.evalKernelComap (fun p : M × M => p.1) measurable_fst p)) :=
      Internal.PalmMeasures.measurable_lintegral_evalKernelComap measurable_fst hF
    have hbf_prod : ∀ᵐ p ∂((ν 0).prod K), p.1.IsBoundedlyFinite :=
      (Measure.quasiMeasurePreserving_fst (μ := ν 0) (ν := K)).ae (hk.ae_isBoundedlyFinite 0)
    have heq : (fun p : M × M => ∫⁻ y, F (p, y) ∂(Internal.PalmMeasures.evalKernelVersion p.1)) =ᵐ[((ν 0).prod K)] Kf := by
      filter_upwards [hbf_prod] with p hp
      simp only [Kf, F, Internal.PalmMeasures.evalKernelComap, Kernel.comap_apply] at *
      rw [Internal.PalmMeasures.evalKernelVersion_apply_of_isBoundedlyFinite hp]
    have hGeval' : Measurable (fun p : M × M => ∫⁻ y, F (p, y) ∂(Internal.PalmMeasures.evalKernelVersion p.1)) :=
      by simpa only [Internal.PalmMeasures.evalKernelComap, Kernel.comap_apply] using hGeval
    exact hGeval'.aemeasurable.congr heq
  -- apply the mapping to (a', sum b')
  change (∫⁻ q, Kf (U q) ∂Q') = _
  rw [← lintegral_map' (f := Kf) (g := U) (μ := Q') (by rwa [hQ'']) hU_meas.aemeasurable]
  rw [hQ'', lintegral_prod Kf hKf_ae]
  -- reduced Palm identity for each fixed ρ'
  have hred : ∀ ρ' : M,
      ∫⁻ a', Kf (a', ρ') ∂(ν 0) =
        ∫⁻ p, f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2) ∂R := by
    intro ρ'
    let Gp : E × M → ℝ≥0∞ := fun q => f (x i + q.1, PalmCenter.shift (-q.1) ρ' + q.2)
    have hGp : Measurable Gp := by
      have hsh : Measurable (fun q : E × M => PalmCenter.shift (-q.1) ρ') :=
        PalmCenter.measurable_shift.comp (measurable_fst.neg.prodMk measurable_const)
      exact hm.comp ((measurable_const.add measurable_fst).prodMk (hsh.add measurable_snd))
    have hQ0 : ∀ᵐ m ∂(ν 0), m.IsBoundedlyFinite ∧ m.IsPointMeasure :=
      (hk.ae_isBoundedlyFinite 0).and (hk.ae_isPointMeasure 0)
    have hlr := (lintegral_reducedPalmPair hQ0 hGp).1
    change ∫⁻ a', Kf (a', ρ') ∂(ν 0) = ∫⁻ p, Gp p ∂reducedPalmPair (ν 0)
    rw [hlr]
    refine lintegral_congr_ae ?_
    filter_upwards [hQ0] with a' ha'
    obtain ⟨hbf_a, hpt_a⟩ := ha'
    have hcongr : ∀ᵐ y ∂a',
        f (x i + y, PalmCenter.shift (-y) a' + PalmCenter.shift (-y) ρ' - Measure.dirac 0) =
        Gp (y, a'.translate (-y) - Measure.dirac 0) := by
      filter_upwards [ae_exists_translate_eq_sum_add_dirac hbf_a hpt_a] with y hy
      obtain ⟨κ, hκ, t, ht⟩ := hy
      letI : Countable κ := hκ
      have h1 : PalmCenter.shift (-y) a' = Measure.sum (fun j => Measure.dirac (t j)) + Measure.dirac 0 := by
        rw [PalmCenter.shift_of_isBoundedlyFinite hbf_a]
        exact ht
      have h2 : PalmCenter.shift (-y) a' + PalmCenter.shift (-y) ρ' - Measure.dirac 0 =
          PalmCenter.shift (-y) ρ' + (a'.translate (-y) - Measure.dirac 0) := by
        rw [h1, ht]
        rw [show (Measure.sum (fun j => Measure.dirac (t j)) + Measure.dirac 0) -
              Measure.dirac 0 = Measure.sum (fun j => Measure.dirac (t j)) from Measure.add_sub_cancel]
        rw [add_assoc, add_comm (Measure.dirac 0) (PalmCenter.shift (-y) ρ'), ← add_assoc,
          Measure.add_sub_cancel, add_comm]
      simp only [Gp]
      exact congrArg (fun q => f (x i + y, q)) h2
    change ∫⁻ y, f (x i + y, PalmCenter.shift (-y) a' + PalmCenter.shift (-y) ρ' - Measure.dirac 0) ∂a' =
      ∫⁻ y, Gp (y, a'.translate (-y) - Measure.dirac 0) ∂a'
    exact lintegral_congr_ae hcongr
  -- swap the integrals over ν 0 and K, then apply hred
  have hswap1 : (∫⁻ a', ∫⁻ ρ', Kf (a', ρ') ∂K ∂(ν 0)) =
      ∫⁻ ρ', ∫⁻ a', Kf (a', ρ') ∂(ν 0) ∂K := by
    refine lintegral_lintegral_swap (f := fun a' ρ' => Kf (a', ρ')) ?_
    have huncurry : Function.uncurry (fun a' ρ' => Kf (a', ρ')) = Kf := rfl
    rw [huncurry]
    exact hKf_ae
  rw [hswap1]
  have hcongr2 : (fun ρ' : M => ∫⁻ a', Kf (a', ρ') ∂(ν 0)) =
      fun ρ' : M => ∫⁻ p, f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2) ∂R := by
    funext ρ'
    exact hred ρ'
  rw [hcongr2]
  -- final swap of K and R
  have hswap2 : (∫⁻ ρ', ∫⁻ p, f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2) ∂R ∂K) =
      ∫⁻ p, ∫⁻ ρ', f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2) ∂K ∂R := by
    haveI : SFinite K := inferInstance
    haveI : SFinite R := sfin_reducedPalmPair (hk.ae_isBoundedlyFinite 0)
    refine lintegral_lintegral_swap (f := fun (ρ' : M) (p : E × M) =>
      f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2)) ?_
    -- measurability of uncurried
    have hsh : Measurable (fun q : M × (E × M) => PalmCenter.shift (-q.2.1) q.1) :=
      PalmCenter.measurable_shift.comp
        ((by fun_prop : Measurable (fun q : M × (E × M) => (-q.2.1, q.1))))
    have hfirst : Measurable (fun q : M × (E × M) => x i + q.2.1) := by fun_prop
    have hsum : Measurable (fun q : M × (E × M) => PalmCenter.shift (-q.2.1) q.1 + q.2.2) := by
      exact hsh.add (by fun_prop)
    have hpair : Measurable (fun q : M × (E × M) => (x i + q.2.1, PalmCenter.shift (-q.2.1) q.1 + q.2.2)) :=
      hfirst.prodMk hsum
    have huncurry : Function.uncurry (fun (ρ' : M) (p : E × M) =>
        f (x i + p.1, PalmCenter.shift (-p.1) ρ' + p.2)) =
        fun q : M × (E × M) => f (x i + q.2.1, PalmCenter.shift (-q.2.1) q.1 + q.2.2) := rfl
    rw [huncurry]
    exact (hm.comp hpair).aemeasurable
  rw [hswap2]

set_option linter.style.haveILetI false in
/-- Selection among the finitely many parents of a finite point measure `μ`: choosing a point `z`
of one generation and viewing the generation from `z` is the same as choosing a parent `x` of `μ`,
a point `w` of its cluster through `reducedPalmPair (ν 0)`, and an independent generation of the
other parents, then shifting the latter by `-w`. -/
theorem select {ν : Kernel E M} (hk : IsClusterKernel ν) (hf : ∀ s, ∀ᵐ μ ∂ν s, IsFiniteMeasure μ)
    (hi : IsShiftInvariantCluster ν) {μ : M} [IsFiniteMeasure μ] (hp : μ.IsPointMeasure)
    {f : E × M → ℝ≥0∞} (hm : Measurable f) :
 (∫⁻ ζ, ∫⁻ z, f (z, PalmCenter.shift (-z) ζ - Measure.dirac 0) ∂ζ ∂clusterStepKernel ν μ) =
 ∫⁻ x, ∫⁻ p, ∫⁻ Y, f (x + p.1, PalmCenter.shift (-p.1) Y + p.2)
   ∂clusterStepKernel ν (PalmCenter.shift (-x) μ - Measure.dirac 0) ∂reducedPalmPair (ν 0) ∂μ := by
  classical
  haveI : IsMarkovKernel ν := hk.isMarkovKernel
  haveI : IsMarkovKernel (clusterStepKernel ν) := (isMarkovKernel_clusterStepKernel ν).1
  have hbf_μ : μ.IsBoundedlyFinite := Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hp
  obtain ⟨ι, hcnt, x, hx⟩ := Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hbf_μ hp
  letI : Countable ι := hcnt
  have hfin_encard : ({i | x i ∈ (Set.univ : Set E)} : Set ι).encard < ⊤ := by
    rw [← ENat.toENNReal_lt_top, ← Internal.PointProcesses.sum_dirac_apply_eq_encard x MeasurableSet.univ, hx]
    exact measure_lt_top μ Set.univ
  have hfin_univ : (Set.univ : Set ι).Finite := by
    simpa using Set.encard_lt_top_iff.mp hfin_encard
  have hfin_type : Finite ι := Set.finite_univ_iff.mp hfin_univ
  letI : Fintype ι := Fintype.ofFinite ι
  -- the one-step kernel via the enumeration
  have hstep : clusterStepKernel ν μ = (Measure.infinitePi (fun j => ν (x j))).map Measure.sum := by
    rw [← hx]
    have hbf_sum : (Measure.sum fun i => Measure.dirac (x i)).IsBoundedlyFinite := by
      rw [hx]; exact hbf_μ
    exact clusterStepKernel_sum_dirac ν hbf_sum
  -- a.e. bounded finiteness of one generation
  have hbf_step : ∀ᵐ ζ ∂clusterStepKernel ν μ, ζ.IsBoundedlyFinite := by
    rw [hstep]
    rw [ae_map_iff (Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    filter_upwards [ae_all_infinitePi BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
      (fun j => hk.ae_isBoundedlyFinite (x j))] with χ hχ
    exact isBoundedlyFinite_sum hχ
  -- measurability of the left inner integral
  have hg_ae : AEMeasurable (fun ζ : M => ∫⁻ z, f (z, PalmCenter.shift (-z) ζ - Measure.dirac 0) ∂ζ)
      (clusterStepKernel ν μ) := by
    have hsh : Measurable (fun p : M × E => PalmCenter.shift (-p.2) p.1) :=
      PalmCenter.measurable_shift.comp ((by fun_prop : Measurable (fun p : M × E => (-p.2, p.1))))
    have hF : Measurable (fun p : M × E => f (p.2, PalmCenter.shift (-p.2) p.1 - Measure.dirac 0)) :=
      hm.comp (measurable_snd.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp hsh))
    exact aemeasurable_lintegral_apply measurable_id hbf_step hF
  -- rewrite the left-hand side through the enumeration
  have hL1 : (∫⁻ ζ, ∫⁻ z, f (z, PalmCenter.shift (-z) ζ - Measure.dirac 0) ∂ζ ∂clusterStepKernel ν μ) =
      ∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
        ∂(Measure.sum χ) ∂(Measure.infinitePi (fun j => ν (x j))) := by
    rw [hstep]
    rw [lintegral_map' (f := fun ζ : M => ∫⁻ z, f (z, PalmCenter.shift (-z) ζ - Measure.dirac 0) ∂ζ)
      (g := Measure.sum) (μ := Measure.infinitePi (fun j => ν (x j)))
      (by rwa [← hstep]) (Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).aemeasurable]
  -- measurability of the per-coordinate inner integrals
  have hmeas_i : ∀ i : ι, AEMeasurable
      (fun χ : ι → M => ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0) ∂(χ i))
      (Measure.infinitePi (fun j => ν (x j))) := by
    intro i
    have hbf_i : ∀ᵐ χ ∂(Measure.infinitePi (fun j => ν (x j))), (χ i).IsBoundedlyFinite :=
      (ae_all_infinitePi BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
        (fun j => hk.ae_isBoundedlyFinite (x j))).mono fun χ hχ => hχ i
    have hpair : Measurable (fun p : (ι → M) × E => (-p.2, Measure.sum p.1)) :=
      measurable_snd.neg.prodMk ((Kallenberg.Internal.PointProcesses.measurable_measure_sum (fun k => measurable_pi_apply k)).comp measurable_fst)
    have hsh : Measurable (fun p : (ι → M) × E =>
        PalmCenter.shift (-p.2) (Measure.sum p.1)) :=
      PalmCenter.measurable_shift.comp hpair
    have hF : Measurable (fun p : (ι → M) × E =>
        f (p.2, PalmCenter.shift (-p.2) (Measure.sum p.1) - Measure.dirac 0)) :=
      hm.comp (measurable_snd.prodMk ((Internal.PalmMeasures.measurable_sub_dirac 0).comp hsh))
    exact aemeasurable_lintegral_apply (ξ := fun χ : ι → M => χ i) (measurable_pi_apply i) hbf_i hF
  -- split the sum of measures on each coordinate
  have hL2 : (∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
        ∂(Measure.sum χ) ∂(Measure.infinitePi (fun j => ν (x j)))) =
      ∑ i, ∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
        ∂(χ i) ∂(Measure.infinitePi (fun j => ν (x j))) := by
    calc
      (∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
          ∂(Measure.sum χ) ∂(Measure.infinitePi (fun j => ν (x j))))
          = ∫⁻ χ, ∑' i, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
              ∂(χ i) ∂(Measure.infinitePi (fun j => ν (x j))) := by
                refine lintegral_congr fun χ => ?_
                exact lintegral_sum_measure (fun z => f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)) χ
      _ = ∑' i, ∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
              ∂(χ i) ∂(Measure.infinitePi (fun j => ν (x j))) := by
                rw [lintegral_tsum hmeas_i]
      _ = ∑ i, ∫⁻ χ, ∫⁻ z, f (z, PalmCenter.shift (-z) (Measure.sum χ) - Measure.dirac 0)
              ∂(χ i) ∂(Measure.infinitePi (fun j => ν (x j))) := by
                rw [tsum_fintype]
  -- rewrite the right-hand side through the enumeration
  have hR : (∫⁻ x, ∫⁻ p, ∫⁻ Y, f (x + p.1, PalmCenter.shift (-p.1) Y + p.2)
        ∂clusterStepKernel ν (PalmCenter.shift (-x) μ - Measure.dirac 0) ∂reducedPalmPair (ν 0) ∂μ) =
      ∑ i, ∫⁻ p, ∫⁻ Y, f (x i + p.1, PalmCenter.shift (-p.1) Y + p.2)
        ∂clusterStepKernel ν (PalmCenter.shift (-(x i)) μ - Measure.dirac 0) ∂reducedPalmPair (ν 0) := by
    rw [← hx, lintegral_sum_measure]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_dirac]
  -- identification of the deleted-parent measure
  have hKS_eq (i : ι) : (Measure.sum fun j : {j : ι // j ≠ i} => Measure.dirac (x j.1 - x i)) =
      PalmCenter.shift (-(x i)) μ - Measure.dirac 0 := by
    have hsingle : Measure.sum (fun j : {j : ι // j ∈ ({i} : Set ι)} => Measure.dirac (x j.1 - x i)) =
        Measure.dirac 0 := by
      rw [Measure.sum_fintype]
      rw [Finset.sum_eq_single_of_mem (⟨i, by simp⟩ : {j : ι // j ∈ ({i} : Set ι)}) (Finset.mem_univ _)
        (fun b _ hb => absurd (Subtype.ext (show b.1 = i from b.2)) hb)]
      simp
    have htransl : PalmCenter.shift (-(x i)) μ =
        Measure.sum (fun j => Measure.dirac (x j - x i)) := by
      rw [PalmCenter.shift_of_isBoundedlyFinite hbf_μ, ← hx]
      unfold Measure.translate
      rw [Measure.map_sum (measurable_add_const (-(x i))).aemeasurable]
      congr 1
      funext j
      simp only [Measure.map_dirac, sub_eq_add_neg]
    rw [htransl]
    conv_rhs => rw [← Measure.sum_add_sum_compl ({i} : Set ι) (fun j => Measure.dirac (x j - x i))]
    rw [hsingle, add_comm, Measure.add_sub_cancel]
    rfl
  -- conclude
  rw [hL1, hL2, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsel := select_term hk hf hi x i hm
  rw [hsel, ← hKS_eq i]

end Kallenberg.Internal.ParticleSystems.SelectedFamily
