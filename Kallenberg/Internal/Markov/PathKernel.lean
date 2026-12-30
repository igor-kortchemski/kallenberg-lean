/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.PathLaws

/-! # Auxiliary results: the kernel of path laws

Lemmas for the proofs of the statements of `Kallenberg.Markov.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### Powers of a one-step kernel -/

section Powers

variable {S : Type*} [MeasurableSpace S]

/-- The powers of a one-step kernel form a transition semigroup. -/
theorem isTransitionSemigroup_pow (κ : Kernel S S) [IsMarkovKernel κ] :
    Kernel.IsTransitionSemigroup fun n : ℕ ↦ κ ^ n := by
  refine ⟨fun n ↦ ?_, pow_zero κ, fun s t ↦ ?_⟩
  · induction n with
    | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel S S))
    | succ n ih =>
      rw [Kernel.pow_add, pow_one]
      infer_instance
  · rw [add_comm s t, Kernel.pow_add]

/-- The kernels built from the constant sequence `κ` of one-step kernels are the powers of `κ`. -/
private theorem ofSteps_const_eq_pow (κ : Kernel S S) [IsMarkovKernel κ] {s t : ℕ} (hst : s ≤ t) :
    Kernel.ofSteps (fun _ ↦ κ) s t = κ ^ (t - s) := by
  obtain ⟨hsys, hstep⟩ := isTransitionSystem_ofSteps fun _ : ℕ ↦ κ
  induction t, hst using Nat.le_induction with
  | base => rw [hsys.refl, Nat.sub_self, pow_zero]; rfl
  | succ n hn ih =>
    rw [hsys.comp hn n.le_succ, hstep, ih, Nat.succ_sub hn, pow_succ']
    rfl

/-- Invariance for one step gives invariance for every number of steps. -/
theorem isInvariantDistribution_iff_pow (κ : Kernel S S) (ν : Measure S) :
    κ.IsInvariantDistribution ν ↔ IsProbabilityMeasure ν ∧ ∀ n, (κ ^ n).Invariant ν := by
  refine ⟨fun h ↦ ⟨h.isProbabilityMeasure, fun n ↦ ?_⟩, fun h ↦ ⟨h.1, pow_one κ ▸ h.2 1⟩⟩
  induction n with
  | zero => exact Measure.id_comp
  | succ n ih =>
    rw [Kernel.pow_add, pow_one]
    exact ih.comp h.invariant

/-- On a countable space, `ν` is invariant iff `ν_j = ∑_i ν_i p_{ij}` for every `j`. -/
theorem invariant_iff_tsum (κ : Kernel S S) [Countable S] [MeasurableSingletonClass S]
    (ν : Measure S) : κ.Invariant ν ↔ ∀ j, ν {j} = ∑' i, ν {i} * κ i {j} := by
  rw [Kernel.Invariant, eq_comm, Measure.ext_iff_singleton]
  refine forall_congr' fun j ↦ ?_
  rw [Measure.bind_apply (measurableSet_singleton j) κ.aemeasurable, lintegral_countable']
  simp only [mul_comm]

end Powers

/-! ### One-step characterization -/

section Processes

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}

/-- A process on `ℕ` is a time-homogeneous Markov process with one-step kernel `κ` iff it is adapted
and `P(X (n + 1) ∈ B | 𝓕 n) = κ (X n, B)` a.s. -/
theorem hasTransitionKernels_pow_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P ↔
      Adapted 𝓕 X ∧ ∀ n B, MeasurableSet B →
        P⟦X (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P] fun ω ↦ (κ (X n ω)).real B := by
  refine Iff.trans ?_ (hasTransitionKernels_ofSteps_iff fun _ ↦ κ)
  refine ⟨fun h ↦ ⟨h.adapted, fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩,
    fun h ↦ ⟨h.adapted, fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩⟩
  · rw [ofSteps_const_eq_pow κ hst]
    exact h.isMarkovKernel hst
  · rw [ofSteps_const_eq_pow κ hst]
    exact h.condProb hst
  · rw [← ofSteps_const_eq_pow κ hst]
    exact h.isMarkovKernel hst
  · rw [← ofSteps_const_eq_pow κ hst]
    exact h.condProb hst

end Processes

/-! ### The kernel of path laws -/

section PathKernel

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The mixture `ν.bind κ.pathKernel` is Mathlib's law of the trajectory with initial distribution
`ν`. -/
private theorem bind_pathKernel_eq_trajMeasure (ν : Measure S) :
    ν.bind κ.pathKernel = Kernel.trajMeasure (X := fun _ : ℕ ↦ S) ν (fun n ↦ κ.comap
      (fun x : (Finset.Iic n) → S ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) := by
  rw [Kernel.trajMeasure, Measure.bind_map (MeasurableEquiv.measurable _).aemeasurable
    (Kernel.aemeasurable _)]
  rfl

/-- The mixture `ν.bind κ.pathKernel` is a path law for `ν`. -/
private theorem isPathLaw_bind_pathKernel (ν : Measure S) [IsProbabilityMeasure ν] :
    IsPathLaw (fun s t ↦ κ ^ (t - s)) ν (ν.bind κ.pathKernel) := by
  refine ⟨inferInstance, ?_, (hasTransitionKernels_pow_iff κ).2 ⟨?_, fun n B hB ↦ ?_⟩⟩
  · rw [bind_pathKernel_eq_trajMeasure]
    let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S)
    have heval : (fun x : ℕ → S ↦ x ⊥) = e ∘ Preorder.frestrictLe 0 := rfl
    rw [heval, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0),
      Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    exact e.map_map_symm
  · exact (Filtration_induced_le_iff fun t ↦ measurable_pi_apply t).1
      Filtration_induced_eval_eq_piLE.le
  · rw [Filtration.piLE_eq_comap_frestrictLe, bind_pathKernel_eq_trajMeasure]
    exact condExp_indicator_ae_eq_of_disintegration (Preorder.measurable_frestrictLe n)
      (measurable_pi_apply (n + 1))
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm hB

/-- For every initial distribution `ν`, the mixture `ν.bind κ.pathKernel` is the path law `P_ν` for
the transition kernels `κ ^ (t - s)`, and the only one. -/
theorem isPathLaw_iff_eq_bind_pathKernel (ν : Measure S) [IsProbabilityMeasure ν]
    (Q : Measure (ℕ → S)) :
    IsPathLaw (fun s t ↦ κ ^ (t - s)) ν Q ↔ Q = ν.bind κ.pathKernel := by
  have h := isPathLaw_bind_pathKernel κ ν
  refine ⟨fun hQ ↦ ?_, fun hQ ↦ hQ ▸ h⟩
  have := hQ.isProbabilityMeasure
  have heq := map_path_eq_of_hasTransitionKernels hQ.hasTransitionKernels h.hasTransitionKernels
    (hQ.map_bot.trans h.map_bot.symm)
  exact Measure.map_id.symm.trans (heq.trans Measure.map_id)

/-- The path law `P_x` is the path law for the initial distribution `δ_x`. -/
theorem isPathLaw_pathKernel (x : S) :
    IsPathLaw (fun s t ↦ κ ^ (t - s)) (Measure.dirac x) (κ.pathKernel x) :=
  (isPathLaw_iff_eq_bind_pathKernel κ _ _).2 (Measure.dirac_bind (Kernel.measurable _) x).symm

/-- [kallenberg2021], before Lemma 11.17: `p^n_{xy} = P_x(X n = y)`, and more generally `(κ ^ n) x`
is the law of `X n` under `P_x`. -/
theorem map_eval_pathKernel (n : ℕ) (x : S) :
    (κ.pathKernel x).map (fun w ↦ w n) = (κ ^ n) x := by
  have h := isPathLaw_pathKernel κ x
  have h0 : (κ.pathKernel x).map (fun w ↦ w 0) = Measure.dirac x := h.map_bot
  rw [map_eq_bind_initial (μ := fun n ↦ κ ^ n) h.hasTransitionKernels n, h0,
    Measure.dirac_bind (Kernel.measurable _)]

end PathKernel

/-- The law of a time-homogeneous Markov process on `ℕ` is `P_ν`, for its initial distribution `ν`.
-/
theorem map_path_eq_bind_pathKernel {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    {κ : Kernel S S} [IsMarkovKernel κ]
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P) :
    P.map (fun ω n ↦ X n ω) = (P.map (X 0)).bind κ.pathKernel :=
  (isPathLaw_iff_eq_bind_pathKernel κ _ _).1 (isPathLaw_map hX)

end Kallenberg.Internal.Markov
