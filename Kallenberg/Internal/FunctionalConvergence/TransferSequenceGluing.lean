/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.Renewal.InitialLaws
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.Independence

/-! # Auxiliary results

Gluing of sequences of transfers on one extension, Polish spaces of continuous maps, and the
counterexample for 22.20 with an arbitrary start.

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.VectorWalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Transfers on one extension -/

/-- Used for [kallenberg2021], Theorem 22.20, a version of Theorem 8.17 for a sequence: let `ξ n` be
variables on `Ω`, and let `(ξ₀ n, η₀ n)` be pairs, each on its own probability space `Ω₀ n`, such
that `ξ n` and `ξ₀ n` have the same law. On one extension of `Ω` there are variables `η n` such
that, for every `n`, the pairs `(ξ n, η n)` and `(ξ₀ n, η₀ n)` have the same law. Nothing is claimed
on the joint law of the sequence `η`. -/
theorem exists_extension_transfer_seq {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S T : ℕ → Type*} [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSpace (T n)] [∀ n, StandardBorelSpace (T n)]
    {Ω₀ : ℕ → Type*} [∀ n, MeasurableSpace (Ω₀ n)] {P₀ : ∀ n, Measure (Ω₀ n)} [∀ n, IsProbabilityMeasure (P₀ n)]
    {ξ : ∀ n, Ω → S n} (hξ : ∀ n, Measurable (ξ n)) {ξ₀ : ∀ n, Ω₀ n → S n} (hξ₀ : ∀ n, Measurable (ξ₀ n))
    {η₀ : ∀ n, Ω₀ n → T n} (hη₀ : ∀ n, Measurable (η₀ n)) (h : ∀ n, IdentDistrib (ξ n) (ξ₀ n) P (P₀ n)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (η : ∀ n, Ω' → T n),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (η n)) ∧
        ∀ n, IdentDistrib (fun ω ↦ (ξ n (π ω), η n ω)) (fun ω ↦ (ξ₀ n ω, η₀ n ω)) P' (P₀ n) := by
  have hT (n : ℕ) : Nonempty (T n) := (P₀ n).nonempty_of_neZero.map (η₀ n)
  choose f hf hfκ using fun n ↦
    Kernel.exists_measurable_map_eq_unitInterval (condDistrib (η₀ n) (ξ₀ n) (P₀ n))
  have hη (n : ℕ) : Measurable fun p : Ω × unitInterval ↦ f n (ξ n p.1) p.2 :=
    (hf n).comp (((hξ n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨Ω × unitInterval, inferInstance, P.prod volume, Prod.fst, fun n p ↦ f n (ξ n p.1) p.2, inferInstance,
    measurePreserving_fst, Prod.fst_surjective, hη, fun n ↦ ?_⟩
  refine ⟨(((hξ n).comp measurable_fst).prodMk (hη n)).aemeasurable, ((hξ₀ n).prodMk (hη₀ n)).aemeasurable, ?_⟩
  have hlaw := (Kallenberg.Internal.Conditioning.hasCondDistrib_comp_fst (P := P) (condDistrib (η₀ n) (ξ₀ n) (P₀ n)) (hξ n)
    (hf n) (hfκ n)).map_eq
  have hfst : (P.prod (volume : Measure unitInterval)).map (fun p ↦ ξ n p.1) = (P₀ n).map (ξ₀ n) := by
    have hπ := (measurePreserving_fst (μ := P) (ν := (volume : Measure unitInterval))).map_eq
    have hcomp := Measure.map_map (μ := P.prod (volume : Measure unitInterval)) (hξ n) measurable_fst
    rw [hπ] at hcomp
    exact hcomp.symm.trans (h n).map_eq
  rw [hfst, compProd_map_condDistrib (hξ₀ n).aemeasurable (hη₀ n).aemeasurable] at hlaw
  exact hlaw

/-! ### Spaces of continuous maps -/

section ContinuousMap

variable {T S : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] [TopologicalSpace S]
  [PolishSpace S]

/-- The space of continuous maps from a locally compact space with a countable base to a Polish
space is Polish, for the topology of uniform convergence on compact sets. -/
theorem polishSpace_continuousMap : PolishSpace C(T, S) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  have : TopologicalSpace.IsCompletelyMetrizableSpace C(T, S) := inferInstance
  infer_instance

/-- The space of continuous maps from a locally compact space with a countable base to a Polish
space is a standard Borel space, for the Borel `σ`-field of the topology of uniform convergence on
compact sets. -/
theorem standardBorelSpace_continuousMap : StandardBorelSpace C(T, S) := by
  have : PolishSpace C(T, S) := polishSpace_continuousMap
  infer_instance

end ContinuousMap

/-! ### Random walks with an arbitrary start -/

private lemma multivariateGaussian_zero_eq_dirac :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ) = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_multivariateGaussian (Matrix.PosSemidef.zero (n := Fin 1)), charFun_dirac]
  simp

/-- [kallenberg2021], Theorem 22.20, does not hold for random walks with an arbitrary start. In
dimension `1`, let `X n` start at `1` and have the constant steps `-1 / n`, with `m n = n` and
`σ = 0`. Then `X n n` converges in distribution to `N(0, 0)`, but on no extension are there
processes `B n`, Brownian or not, with the asserted convergence. -/
theorem exists_isRandomWalkFrom_not_tendstoInMeasure_runningSup :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (σ : Matrix (Fin 1) (Fin 1) ℝ),
      (∀ n, ∃ μ ν, IsRandomWalkFrom (X n) μ ν P) ∧
        TendstoInDistribution (fun n ↦ X n n) atTop (id : EuclideanSpace ℝ (Fin 1) → _) (fun _ ↦ P)
          (multivariateGaussian 0 (σ * σ.transpose)) ∧
          ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
            (B : ℕ → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)), MeasurePreserving π P' P →
              ¬ ∀ t, TendstoInMeasure P' (fun n ω ↦
                runningSup (fun s ω ↦ X n ⌊n * s⌋₊ (π ω) - Matrix.toEuclideanLin σ (B n s ω)) t ω) atTop fun _ ↦ 0 := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he : ‖e‖ₑ = 1 := by simp [e, enorm_eq_nnnorm]
  let X : ℕ → ℕ → Unit → EuclideanSpace ℝ (Fin 1) := fun n k _ ↦ e + k • (-(n : ℝ)⁻¹ • e)
  have hXn {n : ℕ} (hn : n ≠ 0) : X n n = fun _ ↦ 0 := by
    funext _
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [X, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [mul_neg, mul_inv_cancel₀ this, neg_one_smul, add_neg_cancel]
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, X, 0, fun n ↦ ?_, ?_, ?_⟩
  · refine ⟨Measure.dirac (-(n : ℝ)⁻¹ • e), Measure.dirac e, ?_⟩
    rw [Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum]
    have h0 : X n 0 = fun _ ↦ e := by
      funext _
      simp [X]
    refine ⟨⟨by rw [h0]; exact aemeasurable_const, by rw [h0]; simp⟩,
      fun _ _ ↦ -(n : ℝ)⁻¹ • e, iIndepFun_of_const _, fun _ ↦ ⟨aemeasurable_const, by simp⟩, ?_, ?_⟩
    · rw [h0]
      exact indepFun_const_left _ _
    · refine ae_of_all _ fun ω k ↦ ?_
      simp [X]
  · rw [Matrix.zero_mul]
    refine ⟨fun n ↦ (measurable_of_countable _).aemeasurable, aemeasurable_id, ?_⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    apply Subtype.ext
    change (multivariateGaussian 0 0).map id = (Measure.dirac ()).map (X n n)
    rw [hXn hn, Measure.map_id, multivariateGaussian_zero_eq_dirac]
    simp
  · intro Ω' _ P' π B hπ h
    have hP' : IsProbabilityMeasure P' :=
      ⟨by rw [← Set.preimage_univ (f := π), hπ.measure_preimage MeasurableSet.univ.nullMeasurableSet, measure_univ]⟩
    have h1 := h 0 1 one_pos
    have huniv (n : ℕ) : {ω | (1 : ℝ≥0∞) ≤ edist (runningSup (fun s ω ↦ X n ⌊n * s⌋₊ (π ω) -
        Matrix.toEuclideanLin (0 : Matrix (Fin 1) (Fin 1) ℝ) (B n s ω)) 0 ω) 0} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      rw [Set.mem_ofPred_eq, ENNReal.edist_zero_right, runningSup]
      refine le_iSup₂_of_le (0 : ℝ≥0) le_rfl ?_
      simp [X, he]
    simp_rw [huniv, measure_univ] at h1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end Kallenberg.Internal.FunctionalConvergence
