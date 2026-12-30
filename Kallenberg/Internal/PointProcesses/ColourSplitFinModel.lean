/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Kallenberg.Internal.PointProcesses.FairCoinColouring

/-! Colour splittings of finite Poisson models and the comparison of split and total `oneSubExpNeg`
product integrals. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

local instance colourSplitFinModelFairCoinIsProbability : IsProbabilityMeasure fairCoin := by
  constructor
  simpa [fairCoin] using ENNReal.inv_two_add_inv_two

attribute [local instance] FiniteModel.isProbabilityMeasure_finP

private lemma measurableEmbedding_label {S : Type*} [MeasurableSpace S] (c : Bool) :
    MeasurableEmbedding (fun s : S => (s, c)) :=
  MeasurableEmbedding.prodMk_right MeasurableEmbedding.id c

private noncomputable def colourSplit {S : Type*} [MeasurableSpace S]
    (ρ : Measure (S × Bool)) : Measure S × Measure S :=
  (((ρ.restrict (Set.univ ×ˢ {true})).map Prod.fst),
    ((ρ.restrict (Set.univ ×ˢ {false})).map Prod.fst))

private lemma measurable_colourSplit {S : Type*} [MeasurableSpace S] :
    Measurable (colourSplit (S := S)) := by
  apply Measurable.prodMk
  · exact (Measure.measurable_map Prod.fst measurable_fst).comp
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (MeasurableSet.univ.prod (measurableSet_singleton true)))
  · exact (Measure.measurable_map Prod.fst measurable_fst).comp
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (MeasurableSet.univ.prod (measurableSet_singleton false)))

private lemma colourSplit_fst_apply {S : Type*} [MeasurableSpace S]
    (ρ : Measure (S × Bool)) {B : Set S} (hB : MeasurableSet B) :
    (colourSplit ρ).1 B = ρ (B ×ˢ {true}) := by
  rw [colourSplit, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB)]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_singleton_iff]

private lemma colourSplit_snd_apply {S : Type*} [MeasurableSpace S]
    (ρ : Measure (S × Bool)) {B : Set S} (hB : MeasurableSet B) :
    (colourSplit ρ).2 B = ρ (B ×ˢ {false}) := by
  rw [colourSplit, Measure.map_apply measurable_fst hB,
    Measure.restrict_apply (measurable_fst hB)]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_singleton_iff]

private lemma colourSplit_add_map {S : Type*} [MeasurableSpace S] (ρ σ : Measure S) :
    colourSplit ((ρ.map fun s => (s, true)) + (σ.map fun s => (s, false))) = (ρ, σ) := by
  apply Prod.ext
  · ext B hB
    rw [colourSplit_fst_apply _ hB, Measure.add_apply,
      Measure.map_apply measurable_prodMk_right (hB.prod (measurableSet_singleton true)),
      Measure.map_apply measurable_prodMk_right (hB.prod (measurableSet_singleton true))]
    simp [Set.preimage]
  · ext B hB
    rw [colourSplit_snd_apply _ hB, Measure.add_apply,
      Measure.map_apply measurable_prodMk_right (hB.prod (measurableSet_singleton false)),
      Measure.map_apply measurable_prodMk_right (hB.prod (measurableSet_singleton false))]
    simp [Set.preimage]

private lemma map_label_add {S : Type*} [MeasurableSpace S] (m : Measure S) [SigmaFinite m] :
    ((2⁻¹ : ℝ≥0∞) • m).map (fun s => (s, true)) +
        ((2⁻¹ : ℝ≥0∞) • m).map (fun s => (s, false)) = m.prod fairCoin := by
  symm
  refine Measure.prod_eq ?_
  intro U V hU hV
  rw [Measure.add_apply,
    Measure.map_apply measurable_prodMk_right (hU.prod hV),
    Measure.map_apply measurable_prodMk_right (hU.prod hV)]
  by_cases ht : true ∈ V <;> by_cases hf : false ∈ V <;>
    simp [ht, hf, fairCoin, smul_eq_mul, Set.preimage, mul_comm, add_mul]

private noncomputable def colourPoints {S : Type*} [MeasurableSpace S] (c : Bool) (N : ℕ)
    (z : ℕ → S × Bool) : Measure S :=
  ∑ i ∈ Finset.range N, if (z i).2 = c then Measure.dirac (z i).1 else 0

private local instance colourPoints_isFiniteMeasure {S : Type*} [MeasurableSpace S] (c : Bool)
    (N : ℕ) (z : ℕ → S × Bool) : IsFiniteMeasure (colourPoints c N z) where
  measure_univ_lt_top := by
    classical
    calc
      colourPoints c N z Set.univ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ≥0∞) := by
        simp only [colourPoints, Measure.finsetSum_apply]
        apply Finset.sum_le_sum
        intro i hi
        split_ifs <;> simp
      _ = (N : ℝ≥0∞) := by simp
      _ < ∞ := ENNReal.natCast_lt_top N

private lemma colourSplit_sum {S : Type*} [MeasurableSpace S] (N : ℕ) (z : ℕ → S × Bool) :
    colourSplit (∑ i ∈ Finset.range N, Measure.dirac (z i)) =
      (colourPoints true N z, colourPoints false N z) := by
  classical
  apply Prod.ext
  · ext B hB
    rw [colourSplit_fst_apply _ hB]
    simp only [Measure.finsetSum_apply, colourPoints]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hzi : (z i).2 = true <;>
      simp [Measure.dirac_apply', hB, hB.prod (measurableSet_singleton true), hzi,
        Set.indicator, Set.mem_prod]
  · ext B hB
    rw [colourSplit_snd_apply _ hB]
    simp only [Measure.finsetSum_apply, colourPoints]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hzi : (z i).2 = false <;>
      simp [Measure.dirac_apply', hB, hB.prod (measurableSet_singleton false), hzi,
        Set.indicator, Set.mem_prod]

private lemma colourPoints_add {S : Type*} [MeasurableSpace S] (N : ℕ) (z : ℕ → S × Bool) :
    colourPoints true N z + colourPoints false N z =
      ∑ i ∈ Finset.range N, Measure.dirac (z i).1 := by
  classical
  ext B hB
  simp only [colourPoints, Measure.add_apply, Measure.finsetSum_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases (z i).2 <;> simp

private lemma lintegral_prod_dirac_sum {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (N M : ℕ) (x : ℕ → S) (y : ℕ → T) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂(∑ i ∈ Finset.range N, Measure.dirac (x i)).prod
      (∑ j ∈ Finset.range M, Measure.dirac (y j))) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, f (x i, y j) := by
  rw [lintegral_prod _ hf.aemeasurable]
  simp only [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_dirac' _ (by fun_prop)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [lintegral_dirac' _ (by fun_prop)]

private lemma lintegral_prod_colourPoints {S : Type*} [MeasurableSpace S]
    (c d : Bool) (N : ℕ) (z : ℕ → S × Bool) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f w ∂(colourPoints c N z).prod (colourPoints d N z)) =
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if (z i).2 = c ∧ (z j).2 = d then f ((z i).1, (z j).1) else 0 := by
  classical
  rw [lintegral_prod _ hf.aemeasurable]
  simp only [colourPoints, lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hic : (z i).2 = c
  · simp only [hic, ↓reduceIte]
    have hm : Measurable (fun x : S => ∑ j ∈ Finset.range N,
        ∫⁻ y, f (x, y) ∂if (z j).2 = d then Measure.dirac (z j).1 else 0) := by
      apply Finset.measurable_sum
      intro j hj
      by_cases hjd : (z j).2 = d
      · simp only [hjd, ↓reduceIte]
        exact hf.lintegral_prod_right'
      · simp [hjd]
    rw [lintegral_dirac' _ hm]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjd : (z j).2 = d
    · simp only [hjd, ↓reduceIte]
      rw [lintegral_dirac' _ (show Measurable (fun y : S => f ((z i).1, y)) by fun_prop)]
      simp
    · simp [hjd]
  · simp [hic]

private lemma oneSubExpNeg_le_kept_lintegral {S : Type*} (N : ℕ)
    (x : ℕ → S) (f : S × S → ℝ≥0∞)
    (hfin : (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) ≠ ∞) :
    ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) ≤
      4 * ∫⁻ b : ℕ → Bool, ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        if b i = true ∧ b j = true then f (x i, x j) else 0) ∂
          (Measure.infinitePi fun _ : ℕ => fairCoin) := by
  let X : ℝ≥0∞ := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)
  let C : (ℕ → Bool) → ℝ≥0∞ := fun b => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    if b i = true ∧ b j = true then f (x i, x j) else 0
  have hC_le (b : ℕ → Bool) : C b ≤ X := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    by_cases h : b i = true ∧ b j = true <;> simp [h]
  have hC_meas : Measurable C := by
    apply Finset.measurable_sum
    intro i hi
    apply Finset.measurable_sum
    intro j hj
    apply Measurable.ite
    · exact ((measurableSet_singleton true).preimage (measurable_pi_apply i)).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply j))
    · exact measurable_const
    · exact measurable_const
  exact oneSubExpNeg_le_of_average (Measure.infinitePi fun _ : ℕ => fairCoin) X C hfin hC_le
    hC_meas (lintegral_kept_average N x f)

private lemma prod_fairCoin_ne_zero {S : Type*} [MeasurableSpace S]
    (m : Measure S) (hm : m ≠ 0) : m.prod fairCoin ≠ 0 := by
  have hne := Measure.measure_univ_ne_zero.2 hm
  have huniv : (m.prod fairCoin) Set.univ = m Set.univ := by
    rw [show (Set.univ : Set (S × Bool)) = (Set.univ : Set S) ×ˢ (Set.univ : Set Bool) by
      ext p; simp only [Set.mem_prod, Set.mem_univ, and_self], Measure.prod_prod,
      show fairCoin Set.univ = 1 from measure_univ, mul_one]
  intro hzero
  apply hne
  calc
    m Set.univ = (m.prod fairCoin) Set.univ := huniv.symm
    _ = 0 := by rw [hzero]; simp

private lemma finProbNonzero_prod_fairCoin {S : Type*} [MeasurableSpace S]
    (m : Measure S) :
    FiniteModel.finProbNonzero (m.prod fairCoin) =
      (FiniteModel.finProbNonzero m).prod fairCoin := by
  have huniv : (m.prod fairCoin) Set.univ = m Set.univ := by
    rw [show (Set.univ : Set (S × Bool)) = (Set.univ : Set S) ×ˢ (Set.univ : Set Bool) by
      ext p; simp only [Set.mem_prod, Set.mem_univ, and_self], Measure.prod_prod,
      show fairCoin Set.univ = 1 from measure_univ, mul_one]
  rw [FiniteModel.finProbNonzero, huniv, ← Measure.prod_smul_left]
  rfl

private noncomputable def totalDiracPsi {S : Type*}
    (N : ℕ) (x : ℕ → S) (f : S × S → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j))

private noncomputable def colourDiracPsi {S : Type*} (c d : Bool)
    (N : ℕ) (z : ℕ → S × Bool) (f : S × S → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.oneSubExpNeg (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
    if (z i).2 = c ∧ (z j).2 = d then f ((z i).1, (z j).1) else 0)

private lemma measurable_doubleSum {α : Type*} [MeasurableSpace α]
    {g : ℕ → ℕ → α → ℝ≥0∞} (hg : ∀ i j, Measurable (g i j))
    {N : α → ℕ} (hN : Measurable N) :
    Measurable (fun a => ∑ i ∈ Finset.range (N a), ∑ j ∈ Finset.range (N a), g i j a) := by
  apply Kallenberg.Internal.InfinitelyDivisible.measurable_sum_range
  · intro i
    apply Kallenberg.Internal.InfinitelyDivisible.measurable_sum_range
    · intro j
      exact hg i j
    · exact hN
  · exact hN

private lemma measurable_totalDiracPsi {S : Type*} [MeasurableSpace S]
    {f : S × S → ℝ≥0∞} (hf : Measurable f) {N : (ℕ → S) → ℕ} (hN : Measurable N) :
    Measurable (fun x => totalDiracPsi (N x) x f) := by
  apply oneSubExpNeg_mono.measurable.comp
  apply measurable_doubleSum _ hN
  intro i j
  exact hf.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

private lemma measurable_colourDiracPsi {S : Type*} [MeasurableSpace S] (c d : Bool)
    {f : S × S → ℝ≥0∞} (hf : Measurable f) {N : (ℕ → S × Bool) → ℕ} (hN : Measurable N) :
    Measurable (fun z => colourDiracPsi c d (N z) z f) := by
  apply oneSubExpNeg_mono.measurable.comp
  apply measurable_doubleSum _ hN
  intro i j
  apply Measurable.ite
  · exact ((measurableSet_singleton c).preimage
      (measurable_snd.comp (measurable_pi_apply i))).inter
      ((measurableSet_singleton d).preimage (measurable_snd.comp (measurable_pi_apply j)))
  · exact hf.comp (((measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_fst.comp (measurable_pi_apply j))))
  · exact measurable_const

private noncomputable def finModelTotalPsi {S : Type*}
    (f : S × S → ℝ≥0∞) : FiniteModel.FinModel (S × Bool) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (fun o => totalDiracPsi o.2 (fun i => (o.1 i).1) f)

private noncomputable def finModelColourPsi {S : Type*} (c d : Bool)
    (f : S × S → ℝ≥0∞) : FiniteModel.FinModel (S × Bool) → ℝ≥0∞ :=
  Sum.elim (fun _ => 0) (fun o => colourDiracPsi c d o.2 o.1 f)

private lemma measurable_finModelTotalPsi {S : Type*} [MeasurableSpace S]
    {f : S × S → ℝ≥0∞} (hf : Measurable f) : Measurable (finModelTotalPsi f) := by
  apply Measurable.sumElim measurable_const
  apply oneSubExpNeg_mono.measurable.comp
  apply measurable_doubleSum _ measurable_snd
  intro i j
  exact hf.comp (((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
    (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))))

private lemma measurable_finModelColourPsi {S : Type*} [MeasurableSpace S] (c d : Bool)
    {f : S × S → ℝ≥0∞} (hf : Measurable f) : Measurable (finModelColourPsi c d f) := by
  apply Measurable.sumElim measurable_const
  apply oneSubExpNeg_mono.measurable.comp
  apply measurable_doubleSum _ measurable_snd
  intro i j
  apply Measurable.ite
  · exact ((measurableSet_singleton c).preimage
      (measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst))).inter
      ((measurableSet_singleton d).preimage
        (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))
  · exact hf.comp (((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      (measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst))))
  · exact measurable_const

private lemma finModelTotalPsi_eq {S : Type*} [MeasurableSpace S]
    {f : S × S → ℝ≥0∞} (hf : Measurable f) (o : FiniteModel.FinModel (S × Bool)) :
    finModelTotalPsi f o = ENNReal.oneSubExpNeg
      (∫⁻ z, f z ∂(((colourSplit (FiniteModel.finEta o)).1 +
        (colourSplit (FiniteModel.finEta o)).2).prod
          ((colourSplit (FiniteModel.finEta o)).1 + (colourSplit (FiniteModel.finEta o)).2))) := by
  cases o with
  | inl u => simp [finModelTotalPsi, totalDiracPsi, colourSplit, FiniteModel.finEta,
      oneSubExpNeg_zero]
  | inr o =>
      obtain ⟨z, N⟩ := o
      change totalDiracPsi N (fun i => (z i).1) f = _
      simp only [FiniteModel.finEta, Sum.elim_inr]
      rw [colourSplit_sum]
      simp only
      rw [colourPoints_add, lintegral_prod_dirac_sum N N _ _ hf]
      rfl

private lemma finModelColourPsi_cross_eq {S : Type*} [MeasurableSpace S]
    {f : S × S → ℝ≥0∞} (hf : Measurable f) (o : FiniteModel.FinModel (S × Bool)) :
    finModelColourPsi true false f o = ENNReal.oneSubExpNeg
      (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
        (colourSplit (FiniteModel.finEta o)).2) := by
  cases o with
  | inl u => simp [finModelColourPsi, colourDiracPsi, colourSplit, FiniteModel.finEta,
      oneSubExpNeg_zero]
  | inr o =>
      obtain ⟨z, N⟩ := o
      change colourDiracPsi true false N z f = _
      simp only [FiniteModel.finEta, Sum.elim_inr]
      rw [colourSplit_sum]
      simp only
      rw [lintegral_prod_colourPoints true false N z hf]
      rfl

private lemma finModelColourPsi_kept_eq {S : Type*} [MeasurableSpace S]
    {f : S × S → ℝ≥0∞} (hf : Measurable f) (o : FiniteModel.FinModel (S × Bool)) :
    finModelColourPsi true true f o = ENNReal.oneSubExpNeg
      (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
        (colourSplit (FiniteModel.finEta o)).1) := by
  cases o with
  | inl u => simp [finModelColourPsi, colourDiracPsi, colourSplit, FiniteModel.finEta,
      oneSubExpNeg_zero]
  | inr o =>
      obtain ⟨z, N⟩ := o
      change colourDiracPsi true true N z f = _
      simp only [FiniteModel.finEta, Sum.elim_inr]
      rw [colourSplit_sum]
      simp only
      rw [lintegral_prod_colourPoints true true N z hf]
      rfl

private lemma lintegral_total_finBase {S : Type*} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] (hm : m ≠ 0) {f : S × S → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ o, totalDiracPsi o.2 (fun i => (o.1 i).1) f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)) =
      ∫⁻ N, ∫⁻ x, totalDiracPsi N x f ∂(Measure.infinitePi fun _ : ℕ =>
        FiniteModel.finProbNonzero m)
        ∂poissonMeasure ((m.prod fairCoin) Set.univ).toNNReal := by
  let _ := FiniteModel.isProbabilityMeasure_finProbNonzero m hm
  let _ := FiniteModel.isProbabilityMeasure_finProbNonzero (m.prod fairCoin)
    (prod_fairCoin_ne_zero m hm)
  let Qx := Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero m
  let Qc := Measure.infinitePi fun _ : ℕ => fairCoin
  let Qz := Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero (m.prod fairCoin)
  let K := poissonMeasure ((m.prod fairCoin) Set.univ).toNNReal
  let pair : (ℕ → S) × (ℕ → Bool) → (ℕ → S × Bool) := fun z i => (z.1 i, z.2 i)
  have hpair : Measurable pair := by fun_prop
  have hmap : (Qx.prod Qc).map pair = Qz := by
    dsimp [Qx, Qc, Qz]
    rw [finProbNonzero_prod_fairCoin m]
    exact infinitePi_pair (FiniteModel.finProbNonzero m) fairCoin
  have hP : FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm) =
      Qz.prod K := rfl
  have hH : Measurable (fun o : (ℕ → S × Bool) × ℕ =>
      totalDiracPsi o.2 (fun i => (o.1 i).1) f) := by
    simpa only [finModelTotalPsi, Sum.elim_inr, Function.comp_def] using
      (measurable_finModelTotalPsi hf).comp measurable_inr
  rw [hP, lintegral_prod_symm _ hH.aemeasurable]
  apply lintegral_congr
  intro N
  have htotal : Measurable (fun z : ℕ → S × Bool =>
      totalDiracPsi N (fun i => (z i).1) f) := by
    have hbase := measurable_totalDiracPsi (N := fun _ : (ℕ → S) => N) hf measurable_const
    exact hbase.comp (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i))
  have htotalProd : Measurable (fun z : (ℕ → S) × (ℕ → Bool) => totalDiracPsi N z.1 f) :=
    (measurable_totalDiracPsi (N := fun _ : (ℕ → S) => N) hf measurable_const).comp measurable_fst
  calc
    (∫⁻ z, totalDiracPsi N (fun i => (z i).1) f ∂Qz) =
        ∫⁻ z, totalDiracPsi N (fun i => (z i).1) f ∂(Qx.prod Qc).map pair := by rw [hmap]
    _ = ∫⁻ z, totalDiracPsi N z.1 f ∂Qx.prod Qc := by
      rw [lintegral_map htotal hpair]
    _ = ∫⁻ x, ∫⁻ _b, totalDiracPsi N x f ∂Qc ∂Qx := lintegral_prod _ htotalProd.aemeasurable
    _ = _ := by simp [Qx]

private lemma lintegral_colour_finBase {S : Type*} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] (hm : m ≠ 0) (a : ℝ≥0∞) (c d : Bool)
    {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ o, a * colourDiracPsi c d o.2 o.1 f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)) =
      ∫⁻ N, ∫⁻ x, a * ∫⁻ b, colourDiracPsi c d N (fun i => (x i, b i)) f
        ∂(Measure.infinitePi fun _ : ℕ => fairCoin)
        ∂(Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero m)
        ∂poissonMeasure ((m.prod fairCoin) Set.univ).toNNReal := by
  let _ := FiniteModel.isProbabilityMeasure_finProbNonzero m hm
  let _ := FiniteModel.isProbabilityMeasure_finProbNonzero (m.prod fairCoin)
    (prod_fairCoin_ne_zero m hm)
  let Qx := Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero m
  let Qc := Measure.infinitePi fun _ : ℕ => fairCoin
  let Qz := Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero (m.prod fairCoin)
  let K := poissonMeasure ((m.prod fairCoin) Set.univ).toNNReal
  let pair : (ℕ → S) × (ℕ → Bool) → (ℕ → S × Bool) := fun z i => (z.1 i, z.2 i)
  have hpair : Measurable pair := by fun_prop
  have hmap : (Qx.prod Qc).map pair = Qz := by
    dsimp [Qx, Qc, Qz]
    rw [finProbNonzero_prod_fairCoin m]
    exact infinitePi_pair (FiniteModel.finProbNonzero m) fairCoin
  have hP : FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm) =
      Qz.prod K := rfl
  have hH : Measurable (fun o : (ℕ → S × Bool) × ℕ => a * colourDiracPsi c d o.2 o.1 f) := by
    apply measurable_const.mul
    simpa only [finModelColourPsi, Sum.elim_inr, Function.comp_def] using
      (measurable_finModelColourPsi c d hf).comp measurable_inr
  rw [hP, lintegral_prod_symm _ hH.aemeasurable]
  apply lintegral_congr
  intro N
  have hcolour : Measurable (colourDiracPsi c d N · f) :=
    measurable_colourDiracPsi (S := S) c d (N := fun _ : (ℕ → S × Bool) => N) hf measurable_const
  have hcolourProd : Measurable (fun z : (ℕ → S) × (ℕ → Bool) =>
      colourDiracPsi c d N (fun i => (z.1 i, z.2 i)) f) := hcolour.comp hpair
  calc
    (∫⁻ z, a * colourDiracPsi c d N z f ∂Qz) =
        ∫⁻ z, a * colourDiracPsi c d N z f ∂(Qx.prod Qc).map pair := by rw [hmap]
    _ = ∫⁻ z, a * colourDiracPsi c d N (fun i => (z.1 i, z.2 i)) f ∂Qx.prod Qc :=
      lintegral_map (measurable_const.mul hcolour) hpair
    _ = ∫⁻ x, a * ∫⁻ b, colourDiracPsi c d N (fun i => (x i, b i)) f ∂Qc ∂Qx := by
      rw [lintegral_const_mul _ hcolourProd, lintegral_prod _ hcolourProd.aemeasurable,
        ← lintegral_const_mul _ hcolourProd.lintegral_prod_right']

private lemma finModel_total_le_cross {S : Type*} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] (hm : m ≠ 0) {f : S × S → ℝ≥0∞}
    (hf : Measurable f) (hdiag : ∀ x, f (x, x) = 0)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ o, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(((colourSplit (FiniteModel.finEta o)).1 +
          (colourSplit (FiniteModel.finEta o)).2).prod
            ((colourSplit (FiniteModel.finEta o)).1 + (colourSplit (FiniteModel.finEta o)).2)))
        ∂FiniteModel.finP (m.prod fairCoin)) ≤
      4 * ∫⁻ o, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
          (colourSplit (FiniteModel.finEta o)).2) ∂FiniteModel.finP (m.prod fairCoin) := by
  simp_rw [← finModelTotalPsi_eq hf, ← finModelColourPsi_cross_eq hf]
  have hP : FiniteModel.finP (m.prod fairCoin) =
      (FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)).map Sum.inr := by
    simp [FiniteModel.finP, prod_fairCoin_ne_zero m hm]
  rw [← lintegral_const_mul _ (measurable_finModelColourPsi true false hf), hP,
    lintegral_map (measurable_finModelTotalPsi hf) measurable_inr,
    lintegral_map ((measurable_finModelColourPsi true false hf).const_mul 4) measurable_inr]
  change (∫⁻ o, totalDiracPsi o.2 (fun i => (o.1 i).1) f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)) ≤
    ∫⁻ o, 4 * colourDiracPsi true false o.2 o.1 f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)
  rw [lintegral_total_finBase m hm hf, lintegral_colour_finBase m hm 4 true false hf]
  have hN (N : ℕ) :
      (∫⁻ x, totalDiracPsi N x f ∂(Measure.infinitePi fun _ : ℕ =>
        FiniteModel.finProbNonzero m)) ≤
        ∫⁻ x, 4 * ∫⁻ b, colourDiracPsi true false N (fun i => (x i, b i)) f
          ∂(Measure.infinitePi fun _ : ℕ => fairCoin)
          ∂(Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero m) := by
    exact lintegral_mono fun x => oneSubExpNeg_le_colour_lintegral (S := S) N x f hdiag (hfin N x)
  exact lintegral_mono hN

private lemma finModel_total_le_kept {S : Type*} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] (hm : m ≠ 0) {f : S × S → ℝ≥0∞}
    (hf : Measurable f)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ o, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(((colourSplit (FiniteModel.finEta o)).1 +
          (colourSplit (FiniteModel.finEta o)).2).prod
            ((colourSplit (FiniteModel.finEta o)).1 + (colourSplit (FiniteModel.finEta o)).2)))
        ∂FiniteModel.finP (m.prod fairCoin)) ≤
      4 * ∫⁻ o, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
          (colourSplit (FiniteModel.finEta o)).1) ∂FiniteModel.finP (m.prod fairCoin) := by
  simp_rw [← finModelTotalPsi_eq hf, ← finModelColourPsi_kept_eq hf]
  have hP : FiniteModel.finP (m.prod fairCoin) =
      (FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)).map Sum.inr := by
    simp [FiniteModel.finP, prod_fairCoin_ne_zero m hm]
  rw [← lintegral_const_mul _ (measurable_finModelColourPsi true true hf), hP,
    lintegral_map (measurable_finModelTotalPsi hf) measurable_inr,
    lintegral_map ((measurable_finModelColourPsi true true hf).const_mul 4) measurable_inr]
  change (∫⁻ o, totalDiracPsi o.2 (fun i => (o.1 i).1) f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)) ≤
    ∫⁻ o, 4 * colourDiracPsi true true o.2 o.1 f
      ∂FiniteModel.finBaseProb (m.prod fairCoin) (prod_fairCoin_ne_zero m hm)
  rw [lintegral_total_finBase m hm hf, lintegral_colour_finBase m hm 4 true true hf]
  have hN (N : ℕ) :
      (∫⁻ x, totalDiracPsi N x f ∂(Measure.infinitePi fun _ : ℕ =>
        FiniteModel.finProbNonzero m)) ≤
        ∫⁻ x, 4 * ∫⁻ b, colourDiracPsi true true N (fun i => (x i, b i)) f
          ∂(Measure.infinitePi fun _ : ℕ => fairCoin)
          ∂(Measure.infinitePi fun _ : ℕ => FiniteModel.finProbNonzero m) := by
    exact lintegral_mono fun x => oneSubExpNeg_le_kept_lintegral (S := S) N x f (hfin N x)
  exact lintegral_mono hN

/-- Two copies of the half-scaled measure `2⁻¹ • m` add up to `m`. -/
lemma inv_two_smul_add_inv_two_smul {S : Type*} [MeasurableSpace S] (m : Measure S) :
    ((2⁻¹ : ℝ≥0∞) • m) + ((2⁻¹ : ℝ≥0∞) • m) = m := by
  ext B hB
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

private lemma identDistrib_split_finModel {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {A B : Ω → Measure S} {m : Measure S} [IsFiniteMeasure m]
    (hA : IsPoissonProcess A ((2⁻¹ : ℝ≥0∞) • m) P)
    (hB : IsPoissonProcess B ((2⁻¹ : ℝ≥0∞) • m) P) (hind : IndepFun A B P) :
    IdentDistrib (fun ω => (A ω, B ω)) (fun o => colourSplit (FiniteModel.finEta o)) P
      (FiniteModel.finP (m.prod fairCoin)) := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hA
  have hmapA := isPoissonProcess_map (measurableEmbedding_label true) hA
  have hmapB := isPoissonProcess_map (measurableEmbedding_label false) hB
  have hmaps : IndepFun (fun ω => (A ω).map fun s => (s, true))
      (fun ω => (B ω).map fun s => (s, false)) P := by
    simpa only [Function.comp_def] using
      hind.comp (Measure.measurable_map _ measurable_prodMk_right)
        (Measure.measurable_map _ measurable_prodMk_right)
  have hadd := isPoissonProcess_add hmapA hmapB hmaps
  rw [map_label_add m] at hadd
  have hid := identDistrib_of_isPoissonProcess hadd
    (FiniteModel.finite_isPoissonProcess (m.prod fairCoin))
  have hsplit := hid.comp measurable_colourSplit
  simpa only [Function.comp_def, colourSplit_add_map] using hsplit

/-- For independent half-intensity Poisson processes `A` and `B`, the cross-pair `oneSubExpNeg`
integral is bounded by the total-pair integral. -/
lemma total_le_cross_of_indep_half {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {A B : Ω → Measure S} {m : Measure S} [IsFiniteMeasure m]
    (hA : IsPoissonProcess A ((2⁻¹ : ℝ≥0∞) • m) P)
    (hB : IsPoissonProcess B ((2⁻¹ : ℝ≥0∞) • m) P) (hind : IndepFun A B P)
    {f : S × S → ℝ≥0∞} (hf : Measurable f) (hdiag : ∀ x, f (x, x) = 0)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω)) ∂P) ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω).prod (B ω)) ∂P := by
  by_cases hm : m = 0
  · subst m
    have hA' : IsPoissonProcess A 0 P := by simpa using hA
    have hB' : IsPoissonProcess B 0 P := by simpa using hB
    have hA0 := ae_eq_zero_of_isPoissonProcess_zero hA'
    have hB0 := ae_eq_zero_of_isPoissonProcess_zero hB'
    have hleft : (fun ω => ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω))) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hA0, hB0] with ω hAω hBω
      simp [hAω, hBω, oneSubExpNeg_zero]
    have hright : (fun ω => ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(A ω).prod (B ω))) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hA0, hB0] with ω hAω hBω
      simp [hAω, hBω, oneSubExpNeg_zero]
    rw [lintegral_congr_ae hleft, lintegral_congr_ae hright]
    simp
  · 
    have hsum := isPoissonProcess_add hA hB hind
    rw [inv_two_smul_add_inv_two_smul m] at hsum
    have hpair := identDistrib_split_finModel hA hB hind
    have htotal := hpair.comp (show Measurable (fun p : Measure S × Measure S =>
      (p.1 + p.2, p.1 + p.2)) from
        (measurable_fst.add measurable_snd).prodMk (measurable_fst.add measurable_snd))
    have heqTotal : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω)) ∂P) =
        ∫⁻ o, ENNReal.oneSubExpNeg
          (∫⁻ z, f z ∂(((colourSplit (FiniteModel.finEta o)).1 +
            (colourSplit (FiniteModel.finEta o)).2).prod
              ((colourSplit (FiniteModel.finEta o)).1 + (colourSplit (FiniteModel.finEta o)).2)))
          ∂FiniteModel.finP (m.prod fairCoin) := by
      simpa only [Function.comp_def] using
        (lintegral_oneSubExpNeg_prod_eq_of_identDistrib hsum hsum htotal hf)
    have heqCross : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω).prod (B ω)) ∂P) =
        ∫⁻ o, ENNReal.oneSubExpNeg
          (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
            (colourSplit (FiniteModel.finEta o)).2) ∂FiniteModel.finP (m.prod fairCoin) :=
      lintegral_oneSubExpNeg_prod_eq_of_identDistrib hA hB hpair hf
    rw [heqTotal, heqCross]
    exact finModel_total_le_cross m hm hf hdiag hfin

/-- For independent half-intensity Poisson processes `A` and `B`, the kept-pair `oneSubExpNeg`
integral is bounded by the total-pair integral. -/
lemma total_le_kept_of_indep_half {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {A B : Ω → Measure S} {m : Measure S} [IsFiniteMeasure m]
    (hA : IsPoissonProcess A ((2⁻¹ : ℝ≥0∞) • m) P)
    (hB : IsPoissonProcess B ((2⁻¹ : ℝ≥0∞) • m) P) (hind : IndepFun A B P)
    {f : S × S → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω)) ∂P) ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω).prod (A ω)) ∂P := by
  by_cases hm : m = 0
  · subst m
    have hA' : IsPoissonProcess A 0 P := by simpa using hA
    have hB' : IsPoissonProcess B 0 P := by simpa using hB
    have hA0 := ae_eq_zero_of_isPoissonProcess_zero hA'
    have hB0 := ae_eq_zero_of_isPoissonProcess_zero hB'
    have hleft : (fun ω => ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω))) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hA0, hB0] with ω hAω hBω
      simp [hAω, hBω, oneSubExpNeg_zero]
    have hright : (fun ω => ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(A ω).prod (A ω))) =ᵐ[P] fun _ => 0 := by
      filter_upwards [hA0] with ω hAω
      simp [hAω, oneSubExpNeg_zero]
    rw [lintegral_congr_ae hleft, lintegral_congr_ae hright]
    simp
  · 
    have hsum := isPoissonProcess_add hA hB hind
    rw [inv_two_smul_add_inv_two_smul m] at hsum
    have hpair := identDistrib_split_finModel hA hB hind
    have htotal := hpair.comp (show Measurable (fun p : Measure S × Measure S =>
      (p.1 + p.2, p.1 + p.2)) from
        (measurable_fst.add measurable_snd).prodMk (measurable_fst.add measurable_snd))
    have heqTotal : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω + B ω).prod (A ω + B ω)) ∂P) =
        ∫⁻ o, ENNReal.oneSubExpNeg
          (∫⁻ z, f z ∂(((colourSplit (FiniteModel.finEta o)).1 +
            (colourSplit (FiniteModel.finEta o)).2).prod
              ((colourSplit (FiniteModel.finEta o)).1 + (colourSplit (FiniteModel.finEta o)).2)))
          ∂FiniteModel.finP (m.prod fairCoin) := by
      simpa only [Function.comp_def] using
        (lintegral_oneSubExpNeg_prod_eq_of_identDistrib hsum hsum htotal hf)
    have hkept := hpair.comp (show Measurable (fun p : Measure S × Measure S => (p.1, p.1)) from
      measurable_fst.prodMk measurable_fst)
    have heqKept : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω).prod (A ω)) ∂P) =
        ∫⁻ o, ENNReal.oneSubExpNeg
          (∫⁻ z, f z ∂(colourSplit (FiniteModel.finEta o)).1.prod
            (colourSplit (FiniteModel.finEta o)).1) ∂FiniteModel.finP (m.prod fairCoin) := by
      apply lintegral_oneSubExpNeg_prod_eq_of_identDistrib hA hA hkept hf
    rw [heqTotal, heqKept]
    exact finModel_total_le_kept m hm hf hfin

end Kallenberg.Internal.PointProcesses
