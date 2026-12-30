/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomSets.Definitions
public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.PotentialTheory.LastExit
import Kallenberg.PotentialTheory.DirichletProblem

/-! # Auxiliary results: Regular compact neighborhoods in the open domain

Lemmas for the proofs of the statements of `Kallenberg.RandomSets.GreenCapacityLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomSets.RegularWindows

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The class of subsets of `D` whose ambient image is a compact subset of `D` with regular
boundary. -/
def tests (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) : Set (Set D) :=
  {A | Subtype.val '' A ∈ regularCompacts Q D}

/-- An ambient closed ball of positive radius contained in `D` is a compact subset of `D` with
regular boundary. -/
private theorem closedBall_mem_regularCompacts (hQ : IsBrownianFamily Q)
    {center : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall center r ⊆ D) :
    Metric.closedBall center r ∈ regularCompacts Q D := by
  rw [Kallenberg.mem_regularCompacts_iff Q]
  refine ⟨isCompact_closedBall center r, hball, ?_⟩
  intro x hx
  have hx_ball : x ∈ frontier (Metric.closedBall center r) := by
    simpa [frontier_compl] using hx
  have hx_sphere : x ∈ Metric.sphere center r :=
    Metric.frontier_closedBall_subset_sphere hx_ball
  have hnorm : ‖center - x‖ = r := by
    rw [← dist_eq_norm_sub]
    exact (Metric.mem_sphere'.mp hx_sphere)
  refine Kallenberg.isRegularBoundaryPoint_of_sphericalCone
    (a := center - x) (c := r / 2) hQ hx ?_ ?_ ?_
  · positivity
  · rw [hnorm]
    linarith
  · filter_upwards [Metric.ball_mem_nhds x hr] with y hy hycone
    simp only [Set.mem_compl_iff, not_not, Metric.mem_closedBall]
    rw [dist_eq_norm_sub]
    have hylt : ‖y - x‖ < r := by
      rw [← dist_eq_norm_sub]
      exact Metric.mem_ball.mp hy
    set v : EuclideanSpace ℝ (Fin d) := y - x
    set a : EuclideanSpace ℝ (Fin d) := center - x
    have hv : ‖v‖ < r := hylt
    have hinner : (r / 2) * ‖v‖ ≤ inner ℝ v a := by
      simpa [sphericalCone, v, a] using hycone
    have hnorma : ‖a‖ = r := by
      simpa [a] using hnorm
    have hsq : ‖v - a‖ ^ 2 ≤ r ^ 2 := by
      rw [norm_sub_sq_real, hnorma]
      have h2 : ‖v‖ ^ 2 ≤ r * ‖v‖ := by
        nlinarith [hv, norm_nonneg v]
      have h3 : r * ‖v‖ ≤ 2 * inner ℝ v a := by linarith
      nlinarith [h2, h3]
    have hle : ‖v - a‖ ≤ r := le_of_sq_le_sq hsq hr.le
    have hva : v - a = y - center := by
      simp only [v, a]
      abel
    rw [← hva]
    exact hle

/-- The class `tests Q D` is a separating class of compact subsets of `D`, and it is closed under
finite unions. -/
theorem isSeparatingClass_tests_and_unionClosed (hQ : IsBrownianFamily Q) (hD : IsOpen D) :
    IsSeparatingClass (tests Q D) ∧ (∀ A ∈ tests Q D, IsCompact A) ∧
      ∀ A ∈ tests Q D, ∀ B ∈ tests Q D, A ∪ B ∈ tests Q D := by
  have hcompact : ∀ A ∈ tests Q D, IsCompact A := by
    intro A hA
    rw [Subtype.isCompact_iff]
    exact ((Kallenberg.mem_regularCompacts_iff Q).mp hA).1
  have hsep : IsSeparatingClass (tests Q D) := by
    refine { isCompact_closure := ?_, exists_between := ?_ }
    · intro A hA
      have hAcompact : IsCompact A := hcompact A hA
      rw [hAcompact.isClosed.closure_eq]
      exact hAcompact
    · intro K G hK hG hKG
      let K' : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' K
      let G' : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' G
      have hK' : IsCompact K' := (Subtype.isCompact_iff).mp hK
      have hG' : IsOpen G' := hD.isOpenMap_subtype_val G hG
      have hK'G' : K' ⊆ G' := Set.image_mono hKG
      have hG'D : G' ⊆ D := by
        rintro _ ⟨g, _, rfl⟩
        exact g.2
      have hP : ∃ L ∈ regularCompacts Q D, K' ⊆ L ∧ L ⊆ G' := by
        let p : Set (EuclideanSpace ℝ (Fin d)) → Prop :=
          fun s ↦ ∃ L ∈ regularCompacts Q D, s ⊆ L ∧ L ⊆ G'
        change p K'
        refine hK'.induction_on ?_ ?_ ?_ ?_
        · exact ⟨∅, (Kallenberg.empty_mem_regularCompacts_and_union_mem Q D).1,
            Set.empty_subset _, Set.empty_subset _⟩
        · intro s t hst ⟨L, hL, htL, hLG⟩
          exact ⟨L, hL, hst.trans htL, hLG⟩
        · intro s t ⟨L, hL, hsL, hLG⟩ ⟨M, hM, htM, hMG⟩
          refine ⟨L ∪ M, (Kallenberg.empty_mem_regularCompacts_and_union_mem Q D).2 L hL M hM, ?_, ?_⟩
          · exact Set.union_subset (hsL.trans Set.subset_union_left) (htM.trans Set.subset_union_right)
          · exact Set.union_subset hLG hMG
        · intro x hx
          have hxG' : x ∈ G' := hK'G' hx
          obtain ⟨r, hr, hballG⟩ :=
            Metric.nhds_basis_closedBall.mem_iff.mp (hG'.mem_nhds hxG')
          have hballD : Metric.closedBall x r ⊆ D := hballG.trans hG'D
          have hball_reg : Metric.closedBall x r ∈ regularCompacts Q D :=
            closedBall_mem_regularCompacts hQ hr hballD
          exact ⟨Metric.closedBall x r,
            mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
            Metric.closedBall x r, hball_reg, subset_rfl, hballG⟩
      obtain ⟨L, hL, hK'L, hLG'⟩ := hP
      let U : Set D := Subtype.val ⁻¹' L
      have hU : U ∈ tests Q D := by
        show Subtype.val '' U ∈ regularCompacts Q D
        have hLD : L ⊆ D := hLG'.trans hG'D
        have himage : Subtype.val '' U = L := by
          exact Set.image_preimage_eq_of_subset (by rwa [Subtype.range_val])
        rw [himage]
        exact hL
      refine ⟨U, hU, ?_, ?_⟩
      · intro k hk
        exact hK'L ⟨k, hk, rfl⟩
      · intro u hu
        have huG' : Subtype.val u ∈ G' := hLG' hu
        rcases huG' with ⟨g, hgG, hval⟩
        have hug : u = g := Subtype.ext hval.symm
        simpa [hug] using hgG
  have hunion : ∀ A ∈ tests Q D, ∀ B ∈ tests Q D, A ∪ B ∈ tests Q D := by
    intro A hA B hB
    show Subtype.val '' (A ∪ B) ∈ regularCompacts Q D
    rw [Set.image_union]
    exact (Kallenberg.empty_mem_regularCompacts_and_union_mem Q D).2 _ hA _ hB
  exact ⟨hsep, hcompact, hunion⟩

end Kallenberg.Internal.RandomSets.RegularWindows
