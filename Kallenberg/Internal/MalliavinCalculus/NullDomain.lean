/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.RankExtension

/-! # Auxiliary results: Zero-dimensional Gaussian model

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.DivergenceDomain`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

local instance nullDomainSubsingletonLpZero :
    Subsingleton (Lp ℝ 2 (0 : Measure Unit)) :=
  ⟨fun _ _ => Lp.ext (ae_zero ▸ Filter.eventually_bot)⟩

/-- Every constant zero real random variable has a Gaussian law under a probability measure. -/
private lemma hasGaussianLaw_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    HasGaussianLaw (fun _ : Ω => (0 : ℝ)) P := by
  refine ⟨measurable_const.aemeasurable, ?_⟩
  rw [Measure.map_const, measure_univ, one_smul, ← gaussianReal_zero_var 0]
  infer_instance

/-- The strictness of the inclusion in [kallenberg2021], Corollary 21.16, fails without a
nondegeneracy hypothesis: here is a probability space with an isonormal process, on the
zero-dimensional space `L²(0)`, for which every process version in the divergence domain belongs to
the process Sobolev domain. -/
theorem exists_isIsonormal_not_exists_hasDivergence_not_memMalliavinSobolevProcess :
    let μ : Measure Unit := 0
    let P : Measure Unit := Measure.dirac ()
    let ζ : Lp ℝ 2 μ → Unit → ℝ := 0
    IsProbabilityMeasure P ∧ SigmaFinite μ ∧ SeparableSpace (Lp ℝ 2 μ) ∧ IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧
      ¬ ∃ (X : Unit → Unit → ℝ) (Y : Unit → Lp ℝ 2 μ) (γ : Unit → ℝ),
        IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
          ¬ ∃ W : Unit → Unit → Unit → ℝ, MemMalliavinSobolevProcess ζ P X Y W := by
  dsimp only
  have hsep : SeparableSpace (Lp ℝ 2 (0 : Measure Unit)) := by
    refine ⟨⟨{0}, Set.countable_singleton 0, ?_⟩⟩
    rw [dense_iff_closure_eq]
    refine Set.eq_univ_of_forall fun x => ?_
    rw [show x = 0 from Subsingleton.elim x 0]
    exact subset_closure (Set.mem_singleton 0)
  have hiso : IsIsonormal (0 : Lp ℝ 2 (0 : Measure Unit) → Unit → ℝ) (Measure.dirac ()) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Kallenberg.Internal.Brownian.isGaussianProcess_iff_linearCombination]
      intro n t c
      have hzero : (fun ω : Unit => ∑ i, c i * (0 : Lp ℝ 2 (0 : Measure Unit) → Unit → ℝ) (t i) ω) =
          fun _ : Unit => (0 : ℝ) := by
        funext ω
        simp
      rw [hzero]
      exact hasGaussianLaw_const_zero
    · intro h
      simp
    · intro h k
      have hh : h = 0 := Subsingleton.elim h 0
      have hk : k = 0 := Subsingleton.elim k 0
      rw [hh, hk]
      simp
  refine ⟨inferInstance, inferInstance, hsep, hiso, ?_, ?_⟩
  · intro h
    change Measurable (fun _ : Unit => (0 : ℝ))
    exact measurable_const
  · exact not_exists_divergence_not_memMalliavinSobolevProcess_of_measure_eq_zero
      (μ := (0 : Measure Unit)) (ζ := (0 : Lp ℝ 2 (0 : Measure Unit) → Unit → ℝ))
      (P := Measure.dirac ()) rfl

end
end Kallenberg.Internal.MalliavinCalculus
