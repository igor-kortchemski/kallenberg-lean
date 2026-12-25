/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Kallenberg.Measure.LocallyFinite

/-! # Auxiliary results for `Kallenberg.Measure.LebesgueStieltjes` -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Kallenberg.Internal.Measure

/-- A Hahn-type set for two σ-finite measures: on `s` the first measure is below the second,
and on `sᶜ` the second is below the first. Obtained from Radon–Nikodym densities with respect to
the sum. Used for [kallenberg2021], Corollary 2.9. -/
theorem exists_measurableSet_restrict_le_restrict {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ∃ s, MeasurableSet s ∧ μ.restrict s ≤ ν.restrict s ∧ ν.restrict sᶜ ≤ μ.restrict sᶜ := by
  have hμ : (μ + ν).withDensity (μ.rnDeriv (μ + ν)) = μ :=
    Measure.withDensity_rnDeriv_eq μ (μ + ν)
      (Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl))
  have hν : (μ + ν).withDensity (ν.rnDeriv (μ + ν)) = ν :=
    Measure.withDensity_rnDeriv_eq ν (μ + ν)
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl))
  have hs : MeasurableSet {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x} :=
    measurableSet_le (Measure.measurable_rnDeriv _ _) (Measure.measurable_rnDeriv _ _)
  refine ⟨_, hs, ?_, ?_⟩
  · calc μ.restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}
        = ((μ + ν).withDensity (μ.rnDeriv (μ + ν))).restrict
            {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x} := by rw [hμ]
      _ = ((μ + ν).restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}).withDensity
            (μ.rnDeriv (μ + ν)) := restrict_withDensity hs _
      _ ≤ ((μ + ν).restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}).withDensity
            (ν.rnDeriv (μ + ν)) :=
          withDensity_mono ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun _ hx ↦ hx))
      _ = ((μ + ν).withDensity (ν.rnDeriv (μ + ν))).restrict
            {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x} := (restrict_withDensity hs _).symm
      _ = ν.restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x} := by rw [hν]
  · calc ν.restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ
        = ((μ + ν).withDensity (ν.rnDeriv (μ + ν))).restrict
            {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ := by rw [hν]
      _ = ((μ + ν).restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ).withDensity
            (ν.rnDeriv (μ + ν)) := restrict_withDensity hs.compl _
      _ ≤ ((μ + ν).restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ).withDensity
            (μ.rnDeriv (μ + ν)) :=
          withDensity_mono ((ae_restrict_iff' hs.compl).2
            (Filter.Eventually.of_forall fun x
              (hx : ¬ (μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x)) ↦ (not_le.mp hx).le))
      _ = ((μ + ν).withDensity (μ.rnDeriv (μ + ν))).restrict
            {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ :=
          (restrict_withDensity hs.compl _).symm
      _ = μ.restrict {x | μ.rnDeriv (μ + ν) x ≤ ν.rnDeriv (μ + ν) x}ᶜ := by rw [hμ]

/-- The lattice infimum and supremum of two measures through a separating set as in
`exists_measurableSet_restrict_le_restrict` ([kallenberg2021], Corollary 2.9). -/
theorem inf_eq_and_sup_eq_of_restrict_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : Set α} (hs : MeasurableSet s)
    (h1 : μ.restrict s ≤ ν.restrict s) (h2 : ν.restrict sᶜ ≤ μ.restrict sᶜ) :
    μ ⊓ ν = μ.restrict s + ν.restrict sᶜ ∧ μ ⊔ ν = ν.restrict s + μ.restrict sᶜ := by
  constructor
  · refine le_antisymm ?_ (le_inf ?_ ?_)
    · calc μ ⊓ ν = (μ ⊓ ν).restrict s + (μ ⊓ ν).restrict sᶜ :=
            (Measure.restrict_add_restrict_compl hs).symm
        _ ≤ μ.restrict s + ν.restrict sᶜ :=
            add_le_add (Measure.restrict_mono subset_rfl inf_le_left)
              (Measure.restrict_mono subset_rfl inf_le_right)
    · exact (add_le_add le_rfl h2).trans_eq (Measure.restrict_add_restrict_compl hs)
    · exact (add_le_add h1 le_rfl).trans_eq (Measure.restrict_add_restrict_compl hs)
  · refine le_antisymm (sup_le ?_ ?_) ?_
    · exact (Measure.restrict_add_restrict_compl (μ := μ) hs).symm.trans_le
        (add_le_add h1 le_rfl)
    · exact (Measure.restrict_add_restrict_compl (μ := ν) hs).symm.trans_le
        (add_le_add le_rfl h2)
    · exact (add_le_add (Measure.restrict_mono subset_rfl le_sup_right)
        (Measure.restrict_mono subset_rfl le_sup_left)).trans_eq
        (Measure.restrict_add_restrict_compl hs)

/-- A finite kernel is a countable sum of kernels of total mass at most one at every point:
equal pieces of a large enough integer fraction ([kallenberg2021], Lemma 3.2). -/
theorem exists_sum_le_one_of_isFiniteKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ξ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsFiniteKernel ξ] :
    ∃ η : ℕ → ProbabilityTheory.Kernel α β,
      (∀ k a, η k a univ ≤ 1) ∧ ξ = ProbabilityTheory.Kernel.sum η := by
  obtain ⟨C, hC, hle⟩ := ProbabilityTheory.IsFiniteKernel.exists_univ_le (κ := ξ)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hC.ne
  have hN0 : (N : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt (by simp : (0 : ℝ≥0∞) ≤ C) hN).ne'
  have hNt : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  let ξ' : ProbabilityTheory.Kernel α β :=
    ⟨fun a ↦ (N : ℝ≥0∞)⁻¹ • ξ a, Measure.measurable_of_measurable_coe _ fun s hs ↦ by
      simp only [Measure.smul_apply, smul_eq_mul]
      exact (ξ.measurable_coe hs).const_mul _⟩
  have hξ' : ∀ a s, ξ' a s = (N : ℝ≥0∞)⁻¹ * ξ a s := fun a s ↦ by
    change ((N : ℝ≥0∞)⁻¹ • ξ a) s = _
    rw [Measure.smul_apply, smul_eq_mul]
  refine ⟨fun k ↦ if k < N then ξ' else 0, ?_, ?_⟩
  · intro k a
    dsimp only
    split_ifs
    · rw [hξ']
      calc (N : ℝ≥0∞)⁻¹ * ξ a univ ≤ (N : ℝ≥0∞)⁻¹ * N := by
            gcongr
            exact (hle a).trans hN.le
        _ = 1 := ENNReal.inv_mul_cancel hN0 hNt
    · simp
  · ext a s hs
    rw [ProbabilityTheory.Kernel.sum_apply' _ _ hs,
      tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by
        have : ¬ k < N := fun h ↦ hk (Finset.mem_range.2 h)
        simp [this])]
    rw [Finset.sum_congr rfl (fun k hk ↦ by
        have : k < N := Finset.mem_range.1 hk
        simp only [this, ↓reduceIte]
        exact hξ' a s),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hN0 hNt, one_mul]

/-- An s-finite kernel is a countable sum of kernels of total mass at most one at every point
([kallenberg2021], Lemma 3.2 (iii)). -/
theorem exists_sum_le_one_of_isSFiniteKernel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsSFiniteKernel κ] :
    ∃ κs : ℕ → ProbabilityTheory.Kernel α β,
      (∀ n a, κs n a univ ≤ 1) ∧ κ = ProbabilityTheory.Kernel.sum κs := by
  choose η hη1 hη2 using fun n ↦
    exists_sum_le_one_of_isFiniteKernel (ProbabilityTheory.Kernel.seq κ n)
  refine ⟨fun m ↦ η (Nat.unpair m).1 (Nat.unpair m).2, fun m a ↦ hη1 _ _ _, ?_⟩
  ext a s hs
  have h : ∀ n, ProbabilityTheory.Kernel.seq κ n a s = ∑' k, η n k a s := fun n ↦ by
    rw [hη2 n, ProbabilityTheory.Kernel.sum_apply' _ _ hs]
  conv_lhs => rw [← ProbabilityTheory.Kernel.kernel_sum_seq κ]
  rw [ProbabilityTheory.Kernel.sum_apply' _ _ hs, ProbabilityTheory.Kernel.sum_apply' _ _ hs]
  calc ∑' n, ProbabilityTheory.Kernel.seq κ n a s = ∑' n, ∑' k, η n k a s := tsum_congr h
    _ = ∑' p : ℕ × ℕ, η p.1 p.2 a s := (ENNReal.tsum_prod (f := fun n k ↦ η n k a s)).symm
    _ = ∑' m, η (Nat.unpair m).1 (Nat.unpair m).2 a s :=
        (Nat.pairEquiv.symm.tsum_eq (fun p : ℕ × ℕ ↦ η p.1 p.2 a s)).symm

/-- A Vitali-type selection for open real intervals ([kallenberg2021], Lemma 2.16): if the union
of a family of open intervals has finite Lebesgue measure, finitely many pairwise disjoint members
have total length at least a quarter of that measure. Proved from Mathlib's Vitali covering lemma
with enlargement factor `7 / 2`. -/
theorem exists_finite_disjoint_Ioo_quarter {ι : Type*}
    (I : ι → Set ℝ) (hI : ∀ i, ∃ a b : ℝ, I i = Ioo a b)
    (hG : volume (⋃ i, I i) < ∞) :
    ∃ (n : ℕ) (f : Fin n → ι),
      (∀ i j : Fin n, i ≠ j → Disjoint (I (f i)) (I (f j))) ∧
        volume (⋃ i, I i) / 4 ≤ ∑ k, volume (I (f k)) := by
  choose a b hab using hI
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, c = fun i ↦ (a i + b i) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, r = fun i ↦ (b i - a i) / 2 := ⟨_, rfl⟩
  have hball : ∀ i, I i = Metric.ball (c i) (r i) := by
    intro i
    simp only [hab, hc, hr, Real.ball_eq_Ioo]
    congr 1 <;> ring
  obtain ⟨g, hg⟩ : ∃ g, g = volume (⋃ i, I i) := ⟨_, rfl⟩
  rw [← hg] at hG ⊢
  have hrR : ∀ i ∈ (univ : Set ι), r i ≤ g.toReal := by
    intro i _
    by_cases h : r i ≤ 0
    · exact h.trans ENNReal.toReal_nonneg
    · have h1 : volume (I i) = ENNReal.ofReal (2 * r i) := by rw [hball, Real.volume_ball]
      have h2 : volume (I i) ≤ g := by rw [hg]; exact measure_mono (subset_iUnion I i)
      have h3 : 2 * r i ≤ g.toReal := by
        have := ENNReal.toReal_mono hG.ne h2
        rwa [h1, ENNReal.toReal_ofReal (by linarith [not_le.mp h])] at this
      linarith [not_le.mp h]
  obtain ⟨u, -, hu, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (univ : Set ι) c r g.toReal hrR (7 / 2) (by norm_num)
  have hu' : (u ∩ {i | (I i).Nonempty}).PairwiseDisjoint I := by
    intro i hi j hj hij
    show Disjoint (I i) (I j)
    rw [hball i, hball j]
    exact hu hi.1 hj.1 hij
  have hcount : (u ∩ {i | (I i).Nonempty}).Countable :=
    hu'.countable_of_isOpen (fun i _ ↦ by rw [hball i]; exact Metric.isOpen_ball)
      (fun i hi ↦ hi.2)
  have hsub : (⋃ i, I i) ⊆ ⋃ j ∈ u ∩ {i | (I i).Nonempty}, Metric.ball (c j) (7 / 2 * r j) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj, hij⟩ := hcov i (mem_univ i)
    have hxj : x ∈ Metric.ball (c j) (7 / 2 * r j) := hij (by rw [← hball i]; exact hi)
    have hjne : (I j).Nonempty := by
      rw [hball j]
      refine ⟨c j, Metric.mem_ball_self ?_⟩
      have h1 := Metric.mem_ball.1 hxj
      have h2 := dist_nonneg (x := x) (y := c j)
      linarith
    exact mem_biUnion (show j ∈ u ∩ {i | (I i).Nonempty} from ⟨hj, hjne⟩) hxj
  have hle : g ≤ ENNReal.ofReal (7 / 2) *
      ∑' j : ↥(u ∩ {i | (I i).Nonempty}), volume (I j) := by
    rw [hg]
    calc volume (⋃ i, I i)
        ≤ volume (⋃ j ∈ u ∩ {i | (I i).Nonempty}, Metric.ball (c j) (7 / 2 * r j)) :=
          measure_mono hsub
      _ ≤ ∑' j : ↥(u ∩ {i | (I i).Nonempty}), volume (Metric.ball (c j) (7 / 2 * r j)) :=
          measure_biUnion_le volume hcount _
      _ = ∑' j : ↥(u ∩ {i | (I i).Nonempty}), ENNReal.ofReal (7 / 2) * volume (I j) := by
          refine tsum_congr fun j ↦ ?_
          rw [hball, Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
      _ = _ := ENNReal.tsum_mul_left
  by_cases hg0 : g = 0
  · refine ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
    simp [hg0]
  · have hlt : g / 4 < ∑' j : ↥(u ∩ {i | (I i).Nonempty}), volume (I j) := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : g ≤ ENNReal.ofReal (7 / 2) * (g / 4) := hle.trans (by gcongr)
      have hfin : ENNReal.ofReal (7 / 2) * (g / 4) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.div_ne_top hG.ne (by norm_num))
      have h2 := ENNReal.toReal_mono hfin h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_div,
        ENNReal.toReal_ofNat] at h2
      have hpos : 0 < g.toReal := ENNReal.toReal_pos hg0 hG.ne
      linarith
    rw [ENNReal.tsum_eq_iSup_sum] at hlt
    obtain ⟨F, hF⟩ := lt_iSup_iff.1 hlt
    refine ⟨Fintype.card F, fun k ↦ ((Fintype.equivFin F).symm k).1.1, ?_, ?_⟩
    · intro k l hkl
      have hne : ((Fintype.equivFin F).symm k).1.1 ≠ ((Fintype.equivFin F).symm l).1.1 := by
        intro h
        exact hkl ((Fintype.equivFin F).symm.injective (Subtype.ext (Subtype.ext h)))
      exact hu' ((Fintype.equivFin F).symm k).1.2 ((Fintype.equivFin F).symm l).1.2 hne
    · refine hF.le.trans_eq ?_
      rw [← Finset.sum_coe_sort F]
      exact ((Fintype.equivFin F).symm.sum_comp (fun x ↦ volume (I x.1.1))).symm

/-! ### Localization for [kallenberg2021], Theorem 2.24 -/

/-- The clamp `y ↦ max p (min y q)` is monotone. -/
theorem monotone_clamp (p q : ℝ) : Monotone fun y : ℝ ↦ max p (min y q) := by
  intro x y h
  show max p (min x q) ≤ max p (min y q)
  gcongr

/-- The clamp `y ↦ max p (min y q)` is continuous. -/
theorem continuous_clamp (p q : ℝ) : Continuous fun y : ℝ ↦ max p (min y q) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The clamp `y ↦ max p (min y q)` is `1`-Lipschitz. -/
theorem dist_clamp_le (p q x y : ℝ) :
    dist (max p (min x q)) (max p (min y q)) ≤ dist x y := by
  have hL : LipschitzWith 1 fun y : ℝ ↦ max p (min y q) :=
    ((LipschitzWith.id (α := ℝ)).min_const q).const_max p
  have := hL.dist_le_mul x y
  rwa [NNReal.coe_one, one_mul] at this

/-- A monotone real map commutes with `min`. -/
theorem monotone_map_min' {g : ℝ → ℝ} (hg : Monotone g) (a b : ℝ) :
    g (min a b) = min (g a) (g b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (hg h)]
  · rw [min_eq_right h, min_eq_right (hg h)]

/-- A monotone real map sends disjoint unordered half-open intervals to disjoint ones. -/
theorem disjoint_uIoc_map_of_monotone {g : ℝ → ℝ} (hg : Monotone g) {x y x' y' : ℝ}
    (h : Disjoint (uIoc x y) (uIoc x' y')) :
    Disjoint (uIoc (g x) (g y)) (uIoc (g x') (g y')) := by
  have h' : Disjoint (Ioc (min x y) (max x y)) (Ioc (min x' y') (max x' y')) := h
  show Disjoint (Ioc (min (g x) (g y)) (max (g x) (g y)))
    (Ioc (min (g x') (g y')) (max (g x') (g y')))
  rw [Set.Ioc_disjoint_Ioc] at h' ⊢
  calc min (max (g x) (g y)) (max (g x') (g y'))
      = g (min (max x y) (max x' y')) := by
        rw [monotone_map_min' hg, hg.map_max, hg.map_max]
    _ ≤ g (max (min x y) (min x' y')) := hg h'
    _ = max (min (g x) (g y)) (min (g x') (g y')) := by
        rw [hg.map_max, monotone_map_min' hg, monotone_map_min' hg]

/-- Absolute continuity on every interval survives precomposition with a monotone
`1`-Lipschitz map (used with the clamp in [kallenberg2021], Theorem 2.24). -/
theorem absolutelyContinuousOnInterval_comp_of_monotone {F g : ℝ → ℝ} (hg : Monotone g)
    (hgd : ∀ x y, dist (g x) (g y) ≤ dist x y)
    (hF : ∀ a b, AbsolutelyContinuousOnInterval F a b) (c d : ℝ) :
    AbsolutelyContinuousOnInterval (fun y ↦ F (g y)) c d := by
  have hmap : ∀ x ∈ uIcc c d, g x ∈ uIcc (g c) (g d) := fun x hx ↦ by
    rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.2 (Or.inl ⟨hg h1, hg h2⟩)
    · exact Set.mem_uIcc.2 (Or.inr ⟨hg h1, hg h2⟩)
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := (absolutelyContinuousOnInterval_iff F (g c) (g d)).1 (hF _ _) ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq] at hE
  have hE' : ((E.1, fun i ↦ (g (E.2 i).1, g (E.2 i).2)) : ℕ × (ℕ → ℝ × ℝ)) ∈
      AbsolutelyContinuousOnInterval.disjWithin (g c) (g d) := by
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq]
    refine ⟨fun i hi ↦ ⟨hmap _ (hE.1 i hi).1, hmap _ (hE.1 i hi).2⟩, ?_⟩
    intro i hi j hj hij
    exact disjoint_uIoc_map_of_monotone hg (hE.2 hi hj hij)
  refine h _ hE' (lt_of_le_of_lt ?_ hlen)
  exact Finset.sum_le_sum fun i _ ↦ hgd _ _

/-- Right continuity survives precomposition with the clamp. -/
theorem continuousWithinAt_clamp {F : ℝ → ℝ} (hrc : IsRightContinuous F) (p q x : ℝ) :
    ContinuousWithinAt (fun y ↦ F (max p (min y q))) (Ici x) x := by
  have h1 : ContinuousWithinAt F (Ici (max p (min x q))) (max p (min x q)) :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc _)
  exact ContinuousWithinAt.comp (g := F) (f := fun y ↦ max p (min y q)) h1
    (continuous_clamp p q).continuousWithinAt
    (fun y (hy : x ≤ y) ↦ (monotone_clamp p q hy : max p (min x q) ≤ max p (min y q)))

/-- The variation of a clamped function is the variation of the function between the clamped
endpoints. -/
theorem variationOnFromTo_clamp (F : ℝ → ℝ) (p q : ℝ) {a b : ℝ} (hab : a ≤ b) :
    variationOnFromTo (fun y ↦ F (max p (min y q))) univ a b =
      variationOnFromTo F univ (max p (min a q)) (max p (min b q)) := by
  rw [variationOnFromTo.eq_of_le _ _ hab,
    variationOnFromTo.eq_of_le _ _
      (show max p (min a q) ≤ max p (min b q) from monotone_clamp p q hab),
    univ_inter, univ_inter]
  have himg : (fun y : ℝ ↦ max p (min y q)) '' Icc a b =
      Icc (max p (min a q)) (max p (min b q)) :=
    Subset.antisymm (monotone_clamp p q).image_Icc_subset
      (intermediate_value_Icc hab (continuous_clamp p q).continuousOn)
  rw [← himg]
  exact congrArg ENNReal.toReal
    (eVariationOn.comp_eq_of_monotoneOn F _ ((monotone_clamp p q).monotoneOn _))

/-- The Stieltjes relation for the restriction of a locally finite signed measure to a bounded
interval, with the clamped function. -/
theorem restrictBounded_Ioc_clamp {ν : BoundedlyFiniteSignedMeasure ℝ} {F : ℝ → ℝ}
    (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) (p q : ℝ)
    (s t : ℝ) (hst : s < t) :
    ν.restrictBounded (Ioc p q) measurableSet_Ioc (Metric.isBounded_Ioc p q) (Ioc s t) =
      F (max p (min t q)) - F (max p (min s q)) := by
  rw [BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ measurableSet_Ioc,
    Set.Ioc_inter_Ioc]
  by_cases h : max s p < min t q
  · rw [hν _ _ h]
    have e1 : max p (min t q) = min t q :=
      max_eq_right (lt_of_le_of_lt (le_max_right s p) h).le
    have e2 : max p (min s q) = max s p := by
      rw [min_eq_left (lt_of_lt_of_le (lt_of_le_of_lt (le_max_left s p) h)
        (min_le_right t q)).le, max_comm]
    rw [e1, e2]
  · rw [Ioc_eq_empty h, BoundedlyFiniteSignedMeasure.apply_empty]
    have key : max p (min t q) = max p (min s q) := by
      rw [not_lt, min_le_iff, le_max_iff, le_max_iff] at h
      rcases h with (h | h) | (h | h)
      · exact absurd hst (not_lt.2 h)
      · rw [max_eq_left (show min t q ≤ p from (min_le_left _ _).trans h),
          max_eq_left (show min s q ≤ p from (min_le_left _ _).trans (by linarith))]
      · rw [min_eq_right (show q ≤ t by linarith), min_eq_right h]
      · rw [max_eq_left (show min t q ≤ p from (min_le_right _ _).trans h),
          max_eq_left (show min s q ≤ p from (min_le_right _ _).trans h)]
    rw [key, sub_self]

/-- A bounded measurable set all of whose measurable subsets are null for a locally finite
signed measure is null for both Jordan components ([kallenberg2021], Theorem 2.8). -/
theorem posPart_negPart_eq_zero_of_forall {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (ν : BoundedlyFiniteSignedMeasure S) {Z : Set S} (hZ : MeasurableSet Z)
    (hb : Bornology.IsBounded Z) (h : ∀ t, MeasurableSet t → t ⊆ Z → ν t = 0) :
    ν.posPart.1 Z = 0 ∧ ν.negPart.1 Z = 0 := by
  have hsing : ν.posPart.1 ⟂ₘ ν.negPart.1 := ν.isJordanPair_jordanPair.1
  have hval : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      ν B = (ν.posPart.1 B).toReal - (ν.negPart.1 B).toReal := ν.isJordanPair_jordanPair.2
  have hP : ν.posPart.1.IsBoundedlyFinite := ν.posPart.2
  have hN : ν.negPart.1.IsBoundedlyFinite := ν.negPart.2
  obtain ⟨T, hT, hPT, hNT⟩ := hsing
  constructor
  · have h1 : ν.posPart.1 (Z ∩ Tᶜ) = 0 := by
      have e := h _ (hZ.inter hT.compl) inter_subset_left
      rw [hval _ (hZ.inter hT.compl) (hb.subset inter_subset_left),
        measure_mono_null (show Z ∩ Tᶜ ⊆ Tᶜ from inter_subset_right) hNT, ENNReal.toReal_zero,
        sub_zero, ENNReal.toReal_eq_zero_iff] at e
      exact e.resolve_right (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
        (hb.subset inter_subset_left)).ne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 hPT)
    by_cases hxT : x ∈ T
    · exact Or.inr hxT
    · exact Or.inl ⟨hx, hxT⟩
  · have h1 : ν.negPart.1 (Z ∩ T) = 0 := by
      have e := h _ (hZ.inter hT) inter_subset_left
      rw [hval _ (hZ.inter hT) (hb.subset inter_subset_left),
        measure_mono_null (show Z ∩ T ⊆ T from inter_subset_right) hPT, ENNReal.toReal_zero,
        zero_sub, neg_eq_zero, ENNReal.toReal_eq_zero_iff] at e
      exact e.resolve_right (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
        (hb.subset inter_subset_left)).ne
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null h1 hNT)
    by_cases hxT : x ∈ T
    · exact Or.inl ⟨hx, hxT⟩
    · exact Or.inr hxT

/-- Every real number lies in some `Ioc (-n) n`. -/
theorem exists_nat_mem_Ioc_neg (x : ℝ) : ∃ n : ℕ, x ∈ Ioc (-(n : ℝ)) n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (|x| + 1)
  exact ⟨n, by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩

/-- A set whose traces on all `Ioc (-n) n` are null is null. -/
theorem measure_eq_zero_of_inter_Ioc_neg {Q : Measure ℝ} {A : Set ℝ}
    (h : ∀ n : ℕ, Q (A ∩ Ioc (-(n : ℝ)) n) = 0) : Q A = 0 := by
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null h)
  obtain ⟨n, hn⟩ := exists_nat_mem_Ioc_neg x
  exact mem_iUnion.2 ⟨n, hx, hn⟩

/-- If both Jordan components are absolutely continuous, so is every bounded restriction. -/
theorem restrictBounded_absolutelyContinuous {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (ν : BoundedlyFiniteSignedMeasure S) (μ : Measure S)
    (hP : ν.posPart.1 ≪ μ) (hN : ν.negPart.1 ≪ μ) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    VectorMeasure.AbsolutelyContinuous (ν.restrictBounded B hB hb) μ.toENNRealVectorMeasure := by
  have hval : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      ν B = (ν.posPart.1 B).toReal - (ν.negPart.1 B).toReal := ν.isJordanPair_jordanPair.2
  intro s hs
  by_cases hsm : MeasurableSet s
  · rw [Measure.toENNRealVectorMeasure_apply_measurable hsm] at hs
    rw [BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ hsm,
      hval _ (hsm.inter hB) (hb.subset inter_subset_right),
      hP (measure_mono_null (show s ∩ B ⊆ s from inter_subset_left) hs),
      hN (measure_mono_null (show s ∩ B ⊆ s from inter_subset_left) hs)]
    simp
  · exact VectorMeasure.not_measurable _ hsm

/-- If both Jordan components are singular, so is every bounded restriction. -/
theorem restrictBounded_mutuallySingular {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (ν : BoundedlyFiniteSignedMeasure S) (μ : Measure S)
    (hP : ν.posPart.1 ⟂ₘ μ) (hN : ν.negPart.1 ⟂ₘ μ) {B : Set S} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    VectorMeasure.MutuallySingular (ν.restrictBounded B hB hb) μ.toENNRealVectorMeasure := by
  have hval : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      ν B = (ν.posPart.1 B).toReal - (ν.negPart.1 B).toReal := ν.isJordanPair_jordanPair.2
  obtain ⟨U, hU, hPU, hμU⟩ := hP
  obtain ⟨V, hV, hNV, hμV⟩ := hN
  refine ⟨U ∩ V, hU.inter hV, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases htm : MeasurableSet t
    · rw [BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ htm,
        hval _ (htm.inter hB) (hb.subset inter_subset_right),
        measure_mono_null (show t ∩ B ⊆ U from fun x hx ↦ (ht hx.1).1) hPU,
        measure_mono_null (show t ∩ B ⊆ V from fun x hx ↦ (ht hx.1).2) hNV]
      simp
    · exact VectorMeasure.not_measurable _ htm
  · by_cases htm : MeasurableSet t
    · rw [Measure.toENNRealVectorMeasure_apply_measurable htm]
      refine measure_mono_null (show t ⊆ Uᶜ ∪ Vᶜ from fun x hx ↦ ?_)
        (measure_union_null hμU hμV)
      have hx' := ht hx
      by_cases hxU : x ∈ U
      · exact Or.inr (fun hxV ↦ hx' ⟨hxU, hxV⟩)
      · exact Or.inl hxU
    · exact VectorMeasure.not_measurable _ htm

/-- If all restrictions to `Ioc (-n) n` are absolutely continuous, so are both Jordan
components. -/
theorem posPart_negPart_absolutelyContinuous_of_forall (ν : BoundedlyFiniteSignedMeasure ℝ)
    (h : ∀ n : ℕ, VectorMeasure.AbsolutelyContinuous
      (ν.restrictBounded (Ioc (-(n : ℝ)) n) measurableSet_Ioc (Metric.isBounded_Ioc _ _))
      (volume : Measure ℝ).toENNRealVectorMeasure) :
    ν.posPart.1 ≪ (volume : Measure ℝ) ∧ ν.negPart.1 ≪ (volume : Measure ℝ) := by
  have key : ∀ A, MeasurableSet A → volume A = 0 → ∀ n : ℕ,
      ν.posPart.1 (A ∩ Ioc (-(n : ℝ)) n) = 0 ∧ ν.negPart.1 (A ∩ Ioc (-(n : ℝ)) n) = 0 := by
    intro A hA hA0 n
    refine posPart_negPart_eq_zero_of_forall ν (hA.inter measurableSet_Ioc)
      ((Metric.isBounded_Ioc _ _).subset inter_subset_right) fun t ht htA ↦ ?_
    have e := h n (show (volume : Measure ℝ).toENNRealVectorMeasure t = 0 by
      rw [Measure.toENNRealVectorMeasure_apply_measurable ht]
      exact measure_mono_null (htA.trans inter_subset_left) hA0)
    rwa [BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ ht,
      inter_eq_left.2 (htA.trans inter_subset_right)] at e
  exact ⟨Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦
      measure_eq_zero_of_inter_Ioc_neg fun n ↦ (key A hA hA0 n).1,
    Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦
      measure_eq_zero_of_inter_Ioc_neg fun n ↦ (key A hA hA0 n).2⟩

/-- If all restrictions to `Ioc (-n) n` are singular, so are both Jordan components. -/
theorem posPart_negPart_mutuallySingular_of_forall (ν : BoundedlyFiniteSignedMeasure ℝ)
    (h : ∀ n : ℕ, VectorMeasure.MutuallySingular
      (ν.restrictBounded (Ioc (-(n : ℝ)) n) measurableSet_Ioc (Metric.isBounded_Ioc _ _))
      (volume : Measure ℝ).toENNRealVectorMeasure) :
    ν.posPart.1 ⟂ₘ (volume : Measure ℝ) ∧ ν.negPart.1 ⟂ₘ (volume : Measure ℝ) := by
  unfold VectorMeasure.MutuallySingular at h
  choose s hs hνs hls using h
  have key : ∀ n : ℕ, ν.posPart.1 (s n ∩ Ioc (-(n : ℝ)) n) = 0 ∧
      ν.negPart.1 (s n ∩ Ioc (-(n : ℝ)) n) = 0 := by
    intro n
    refine posPart_negPart_eq_zero_of_forall ν ((hs n).inter measurableSet_Ioc)
      ((Metric.isBounded_Ioc _ _).subset inter_subset_right) fun t ht hts ↦ ?_
    have e := hνs n t (hts.trans inter_subset_left)
    rwa [BoundedlyFiniteSignedMeasure.restrictBounded_apply _ _ _ ht,
      inter_eq_left.2 (hts.trans inter_subset_right)] at e
  have hvol : volume (⋃ n : ℕ, Ioc (-(n : ℝ)) n \ s n) = 0 := by
    refine measure_iUnion_null fun n ↦ ?_
    have e := hls n (Ioc (-(n : ℝ)) n \ s n) (fun x hx ↦ hx.2)
    rwa [Measure.toENNRealVectorMeasure_apply_measurable (measurableSet_Ioc.diff (hs n))] at e
  have hcov : (⋃ n : ℕ, Ioc (-(n : ℝ)) n \ s n)ᶜ ⊆ ⋃ n : ℕ, s n ∩ Ioc (-(n : ℝ)) n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_mem_Ioc_neg x
    refine mem_iUnion.2 ⟨n, ?_, hn⟩
    by_contra hxs
    exact hx (mem_iUnion.2 ⟨n, hn, hxs⟩)
  have hmeas : MeasurableSet (⋃ n : ℕ, Ioc (-(n : ℝ)) n \ s n)ᶜ :=
    (MeasurableSet.iUnion fun n ↦ measurableSet_Ioc.diff (hs n)).compl
  exact ⟨⟨_, hmeas, measure_mono_null hcov (measure_iUnion_null fun n ↦ (key n).1),
      by rwa [compl_compl]⟩,
    ⟨_, hmeas, measure_mono_null hcov (measure_iUnion_null fun n ↦ (key n).2),
      by rwa [compl_compl]⟩⟩

/-- The singularity condition of [kallenberg2021] (before Theorem 2.24) passes to the clamped
function. -/
theorem singular_condition_clamp {F : ℝ → ℝ}
    (hs : ∀ a b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
      ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε ∧
        variationOnFromTo F univ a b <
          (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) + ε)
    {p q : ℝ} (hpq : p ≤ q) :
    ∀ a b : ℝ, a < b → ∀ ε : ℝ, 0 < ε →
      ∃ E : ℕ × (ℕ → ℝ × ℝ), E ∈ AbsolutelyContinuousOnInterval.disjWithin a b ∧
        (∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) < ε ∧
        variationOnFromTo (fun y ↦ F (max p (min y q))) univ a b <
          (∑ i ∈ Finset.range E.1,
            dist (F (max p (min (E.2 i).1 q))) (F (max p (min (E.2 i).2 q)))) + ε := by
  intro a b hab ε hε
  rw [variationOnFromTo_clamp F p q hab.le]
  rcases lt_or_ge (max p (min a q)) (max p (min b q)) with hc | hc
  · obtain ⟨E, hE, hlen, hvar⟩ := hs _ _ hc ε hε
    have hcb : max p (min b q) ≤ q := max_le hpq (min_le_right _ _)
    have hca : p ≤ max p (min a q) := le_max_left _ _
    have ha : a ≤ max p (min a q) := by
      rcases le_or_gt a q with h | h
      · rw [min_eq_left h]; exact le_max_right _ _
      · exfalso
        rw [min_eq_right h.le, max_eq_right hpq] at hc
        linarith
    have hb : max p (min b q) ≤ b := by
      rcases le_or_gt p b with h | h
      · exact max_le h (min_le_left _ _)
      · exfalso
        rw [max_eq_left ((min_le_left _ _).trans h.le)] at hc
        linarith [le_max_left p (min a q)]
    have hsub : uIcc (max p (min a q)) (max p (min b q)) ⊆ uIcc a b := by
      rw [Set.uIcc_of_le hc.le, Set.uIcc_of_le hab.le]
      exact Icc_subset_Icc ha hb
    have hin : ∀ x ∈ uIcc (max p (min a q)) (max p (min b q)), max p (min x q) = x :=
      fun x hx ↦ by
        rw [Set.uIcc_of_le hc.le] at hx
        rw [min_eq_left (hx.2.trans hcb), max_eq_right (hca.trans hx.1)]
    have hE2 := hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq] at hE2
    refine ⟨E, AbsolutelyContinuousOnInterval.disjWithin_mono hsub hE, hlen, ?_⟩
    have hS : ∑ i ∈ Finset.range E.1,
        dist (F (max p (min (E.2 i).1 q))) (F (max p (min (E.2 i).2 q))) =
        ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hin _ (hE2.1 i hi).1, hin _ (hE2.1 i hi).2]
    rw [hS]
    exact hvar
  · have heq : max p (min a q) = max p (min b q) :=
      le_antisymm (monotone_clamp p q hab.le) hc
    refine ⟨(0, fun _ ↦ (0, 0)), ?_, by simpa using hε, ?_⟩
    · simp [AbsolutelyContinuousOnInterval.disjWithin]
    · rw [heq, variationOnFromTo.self]
      simpa using hε

/-- [kallenberg2021], Theorem 2.24 (i), for a locally finite signed Stieltjes measure: reduction
to the finite restrictions to `Ioc (-n) n` and the clamped functions. -/
theorem locallyAbsolutelyContinuousFunction_iff_posPart_negPart {F : ℝ → ℝ}
    (ν : BoundedlyFiniteSignedMeasure ℝ) (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    LocallyAbsolutelyContinuousFunction F ↔
      ν.posPart.1 ≪ (volume : Measure ℝ) ∧ ν.negPart.1 ≪ (volume : Measure ℝ) := by
  have hloc := fun n : ℕ ↦ restrictBounded_Ioc_clamp hν (-(n : ℝ)) n
  constructor
  · intro hF
    refine posPart_negPart_absolutelyContinuous_of_forall ν fun n ↦ ?_
    exact absolutelyContinuous_of_absolutelyContinuousOnInterval
      (F := fun y ↦ F (max (-(n : ℝ)) (min y n))) (hloc n)
      (absolutelyContinuousOnInterval_comp_of_monotone (monotone_clamp (-(n : ℝ)) n)
        (dist_clamp_le (-(n : ℝ)) n) hF)
  · rintro ⟨hP, hN⟩ c d
    obtain ⟨n, hcn⟩ := exists_nat_ge (|c| + |d|)
    have hac := restrictBounded_absolutelyContinuous ν volume hP hN measurableSet_Ioc
      (Metric.isBounded_Ioc (-(n : ℝ)) n)
    refine (absolutelyContinuousOnInterval_of_absolutelyContinuous
      (F := fun y ↦ F (max (-(n : ℝ)) (min y n))) (hloc n) hac c d).congr fun x hx ↦ ?_
    have hx' : -(n : ℝ) ≤ x ∧ x ≤ n := by
      rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        constructor <;>
        linarith [neg_abs_le c, le_abs_self c, neg_abs_le d, le_abs_self d, abs_nonneg c,
          abs_nonneg d]
    show F (max (-(n : ℝ)) (min x n)) = F x
    rw [min_eq_left hx'.2, max_eq_right hx'.1]

/-- [kallenberg2021], Theorem 2.24 (ii), for a locally finite signed Stieltjes measure: reduction
to the finite restrictions to `Ioc (-n) n` and the clamped functions. -/
theorem singularFunction_iff_posPart_negPart {F : ℝ → ℝ}
    (hF : LocallyBoundedVariationOn F univ) (hrc : IsRightContinuous F)
    (ν : BoundedlyFiniteSignedMeasure ℝ) (hν : ∀ s t : ℝ, s < t → ν (Ioc s t) = F t - F s) :
    SingularFunction F ↔
      ν.posPart.1 ⟂ₘ (volume : Measure ℝ) ∧ ν.negPart.1 ⟂ₘ (volume : Measure ℝ) := by
  have hn : ∀ n : ℕ, -(n : ℝ) ≤ n := fun n ↦ by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hloc := fun n : ℕ ↦ restrictBounded_Ioc_clamp hν (-(n : ℝ)) n
  have hrcn : ∀ n : ℕ, ∀ x, ContinuousWithinAt (fun y ↦ F (max (-(n : ℝ)) (min y n))) (Ici x) x :=
    fun n x ↦ continuousWithinAt_clamp hrc _ _ x
  constructor
  · rintro ⟨-, hs⟩
    refine posPart_negPart_mutuallySingular_of_forall ν fun n ↦ ?_
    exact mutuallySingular_of_singular (F := fun y ↦ F (max (-(n : ℝ)) (min y n))) (hloc n)
      (hrcn n) (singular_condition_clamp hs (hn n))
  · rintro ⟨hP, hN⟩
    refine ⟨hF, fun a b hab ε hε ↦ ?_⟩
    obtain ⟨n, hcn⟩ := exists_nat_ge (|a| + |b|)
    have hms := restrictBounded_mutuallySingular ν volume hP hN measurableSet_Ioc
      (Metric.isBounded_Ioc (-(n : ℝ)) n)
    obtain ⟨E, hE, hlen, hvar⟩ := singular_of_mutuallySingular
      (F := fun y ↦ F (max (-(n : ℝ)) (min y n))) (hloc n) (hrcn n) hms a b hab ε hε
    have hfix : ∀ x, -(n : ℝ) ≤ x → x ≤ n → max (-(n : ℝ)) (min x n) = x :=
      fun x h1 h2 ↦ by rw [min_eq_left h2, max_eq_right h1]
    have ha : -(n : ℝ) ≤ a := by linarith [neg_abs_le a, abs_nonneg b]
    have hb : b ≤ n := by linarith [le_abs_self b, abs_nonneg a]
    have hin : ∀ x ∈ uIcc a b, max (-(n : ℝ)) (min x n) = x := fun x hx ↦ by
      rw [Set.uIcc_of_le hab.le] at hx
      exact hfix x (ha.trans hx.1) (hx.2.trans hb)
    have hE2 := hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin, Set.mem_ofPred_eq] at hE2
    have hV : variationOnFromTo F univ a b =
        variationOnFromTo (fun y ↦ F (max (-(n : ℝ)) (min y n))) univ a b := by
      rw [variationOnFromTo_clamp F _ _ hab.le, hfix a ha (hab.le.trans hb),
        hfix b (ha.trans hab.le) hb]
    have hS : ∑ i ∈ Finset.range E.1,
        dist (F (max (-(n : ℝ)) (min (E.2 i).1 n))) (F (max (-(n : ℝ)) (min (E.2 i).2 n))) =
        ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hin _ (hE2.1 i hi).1, hin _ (hE2.1 i hi).2]
    exact ⟨E, hE, hlen, (lt_of_eq_of_lt hV hvar).trans_eq ((add_left_inj ε).2 hS)⟩

end Kallenberg.Internal.Measure
