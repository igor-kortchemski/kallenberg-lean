/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions

/-! # Helper lemmas on binomial process laws and empirical measures

The laws `binomialProcessLaw μ n` form a Markov kernel from `ℕ`, and they are the laws of the
empirical measures of the initial segments of an independent sequence with law `μ`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Kallenberg.Internal.PointProcesses

variable {S : Type*} [MeasurableSpace S]

/-- The law of a binomial process is a probability measure. Several modules use it as a local
instance. -/
lemma isProbabilityMeasure_binomialProcessLaw (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (binomialProcessLaw μ n) := by
  unfold binomialProcessLaw
  infer_instance

/-- The laws of the binomial processes based on `μ` form a Markov kernel from `ℕ`. Several modules
use it as a local instance. -/
lemma isMarkovKernel_binomialProcessLaw (μ : Measure S) [IsProbabilityMeasure μ] :
    IsMarkovKernel (Kernel.ofFunOfCountable (binomialProcessLaw μ)) :=
  ⟨fun n ↦ isProbabilityMeasure_binomialProcessLaw μ n⟩

/-- The empirical measure `∑ i < n, δ_{y i}` of the first `n` terms of a sequence, not normalized.
-/
noncomputable def initialEmpiricalMeasure (n : ℕ) (y : ℕ → S) : Measure S :=
  ∑ i ∈ Finset.range n, Measure.dirac (y i)

/-- The empirical measure of the first `n` terms is a measurable function of the sequence. -/
lemma measurable_initialEmpiricalMeasure (n : ℕ) :
    Measurable (initialEmpiricalMeasure (S := S) n) :=
  Finset.measurable_sum _ fun i _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply i)

/-- The empirical measure of the first `n` terms is a jointly measurable function of `n` and the
sequence. -/
lemma measurable_initialEmpiricalMeasure_joint :
    Measurable fun p : ℕ × (ℕ → S) ↦ initialEmpiricalMeasure p.1 p.2 :=
  measurable_from_prod_countable_right measurable_initialEmpiricalMeasure

/-- The empirical measure of the first `n` terms of an independent sequence with law `μ` is a
binomial process based on `μ` and `n`. -/
lemma map_infinitePi_initialEmpiricalMeasure {μ : Measure S} [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (initialEmpiricalMeasure n) = binomialProcessLaw μ n := by
  have hcoord : iIndepFun (fun (i : ℕ) (y : ℕ → S) ↦ y i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ y ↦ y) (fun _ ↦ measurable_id)
  have hpi : HasLaw (fun (y : ℕ → S) (i : Fin n) ↦ y i.val) (Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    (hcoord.precomp fun a b h ↦ Fin.ext h).hasLaw_pi fun i : Fin n ↦
      ⟨(measurable_pi_apply i.val).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i.val⟩
  have hsum : HasLaw (fun z : Fin n → S ↦ ∑ i, Measure.dirac (z i)) (binomialProcessLaw μ n)
      (Measure.pi fun _ : Fin n ↦ μ) :=
    ⟨(Kallenberg.Internal.Measure.measurable_sum_dirac n).aemeasurable, rfl⟩
  have hfun : (fun y : ℕ → S ↦ ∑ i : Fin n, Measure.dirac (y i.val)) = initialEmpiricalMeasure n :=
    funext fun y ↦ Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (y i)) n
  rw [← hfun]
  exact (hsum.comp hpi).map_eq

/-- Mapping `(n, y)` to `n` and the empirical measure of the first `n` terms of `y` sends
`A.prod (Measure.infinitePi fun _ ↦ μ)` to `A ⊗ₘ binomialProcessLaw μ`. -/
lemma prod_map_initialEmpiricalMeasure_eq_compProd {μ : Measure S} [IsProbabilityMeasure μ]
    (A : Measure ℕ) [SFinite A] :
    (A.prod (Measure.infinitePi (fun _ : ℕ ↦ μ))).map
        (fun q : ℕ × (ℕ → S) ↦ (q.1, initialEmpiricalMeasure q.1 q.2)) =
      A ⊗ₘ Kernel.ofFunOfCountable (binomialProcessLaw μ) := by
  have := isMarkovKernel_binomialProcessLaw μ
  have hΦ : Measurable fun q : ℕ × (ℕ → S) ↦ (q.1, initialEmpiricalMeasure q.1 q.2) :=
    measurable_fst.prodMk measurable_initialEmpiricalMeasure_joint
  ext s hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun n ↦ ?_
  change _ = binomialProcessLaw μ n (Prod.mk n ⁻¹' s)
  rw [← map_infinitePi_initialEmpiricalMeasure n,
    Measure.map_apply (measurable_initialEmpiricalMeasure n) (measurable_prodMk_left hs)]
  rfl

end Kallenberg.Internal.PointProcesses
