/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ExpSemigroup
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.YosidaSemigroup
public import Kallenberg.Internal.Feller.PseudoPoissonSemigroup

/-! # Auxiliary results: the Yosida semigroup as a pseudo-Poisson semigroup

Lemmas for the proofs of the statements of `Kallenberg.Feller.Yosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- [kallenberg2021], before Lemma 17.7: for `λ > 0`, `λ R_λ` is the transition operator of a
unique Markov kernel on the one-point compactification, making infinity absorbing. -/
theorem existsUnique_kernel_smul_resolvent [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam) :
    ∃! κ : Kernel (OnePoint S) (OnePoint S), IsMarkovKernel κ ∧
      κ OnePoint.infty = Measure.dirac OnePoint.infty ∧
      ∀ (f : C₀(S, ℝ)) (x : S), lam * fellerResolvent T lam f x = ∫ y, f.toOnePoint y ∂κ x := by
  have hJ := (smul_fellerResolvent_injective_contraction_tendsto hT).1 lam hlam
  simpa [smul_apply, smul_eq_mul] using
    existsUnique_kernel_of_positive_contraction (lam • fellerResolvent T lam) hJ.2.2 hJ.2.1

/-! ### Series expansion of the Yosida semigroup -/

/-- The Yosida semigroup has the Poisson-mixture series expansion of the operator
`λ • R_λ` at every point of the one-point compactification. -/
private lemma hasSum_yosidaSemigroup_toOnePoint {S : Type*} [TopologicalSpace S] [R1Space S]
    (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (lam : ℝ) (t : ℝ≥0) (f : C₀(S, ℝ)) (z : OnePoint S) :
    HasSum (fun n : ℕ =>
      Real.exp (-(lam * (t : ℝ))) * (lam * (t : ℝ)) ^ n / n.factorial *
        (((lam • fellerResolvent T lam) ^ n) f).toOnePoint z)
      ((yosidaSemigroup T lam t f).toOnePoint z) := by
  let J : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := lam • fellerResolvent T lam
  have hExp : expSemigroup (lam • (J - 1)) t = yosidaSemigroup T lam t := by
    simp [expSemigroup, yosidaSemigroup, yosidaApprox, J, ContinuousLinearMap.one_def]
  have h := hasSum_expSemigroup_smul_sub_one (E := C₀(S, ℝ)) (K := J) (c := lam) (t := t)
    (F := f) (ell := evalOnePointCLM z)
  rw [hExp] at h
  have hLim : evalOnePointCLM z (yosidaSemigroup T lam t f) =
      (yosidaSemigroup T lam t f).toOnePoint z := rfl
  rw [hLim] at h
  refine h.congr_fun (fun n => ?_)
  simp [J, evalOnePointCLM]

/-! ### Iterates of a represented operator -/

/-- If `κ` is a kernel making infinity absorbing, then so is every power `κ^n`. -/
private lemma kernel_pow_apply_infty_eq_dirac {S : Type*} [TopologicalSpace S]
    [MeasurableSpace (OnePoint S)] {κ : Kernel (OnePoint S) (OnePoint S)}
    (hκ' : κ OnePoint.infty = Measure.dirac OnePoint.infty) (n : ℕ) :
    (κ ^ n) OnePoint.infty = Measure.dirac OnePoint.infty := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Kernel.pow_add κ n 1, Kernel.comp_apply, pow_one, hκ',
        Measure.dirac_bind (κ ^ n).measurable, ih]

/-- The iterates of an operator represented by a kernel `κ` are represented by the iterates of
`κ`. -/
private lemma iterate_toOnePoint_eq_integral {S : Type*} [TopologicalSpace S] [R1Space S]
    [T1Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {κ : Kernel (OnePoint S) (OnePoint S)} [IsMarkovKernel κ]
    {J : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hJ : ∀ (f : C₀(S, ℝ)) (x : S), J f x = ∫ y, f.toOnePoint y ∂κ x)
    (hκ' : κ OnePoint.infty = Measure.dirac OnePoint.infty)
    (n : ℕ) (f : C₀(S, ℝ)) (z : OnePoint S) :
    ((J ^ n) f).toOnePoint z = ∫ y, f.toOnePoint y ∂(κ ^ n) z := by
  induction n generalizing z with
  | zero =>
      change f.toOnePoint z = ∫ y, f.toOnePoint y ∂(Kernel.id : Kernel (OnePoint S) (OnePoint S)) z
      rw [Kernel.id_apply, integral_dirac]
  | succ n ih =>
      have : IsMarkovKernel (κ ^ n) := Kallenberg.Internal.JumpProcess.isMarkovKernel_pow κ n
      rw [pow_succ', mul_apply_eq_comp]
      induction z using OnePoint.rec with
      | infty =>
          rw [ZeroAtInftyContinuousMap.toOnePoint_infty,
            kernel_pow_apply_infty_eq_dirac hκ' (n + 1), integral_dirac]
          simp
      | coe x =>
          rw [ZeroAtInftyContinuousMap.toOnePoint_coe, hJ ((J ^ n) f) x]
          have hint : Integrable (fun y => f.toOnePoint y)
              (((κ ^ n) ∘ₖ κ) (x : OnePoint S)) :=
            BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f.toOnePoint)
          calc
            ∫ y, ((J ^ n) f).toOnePoint y ∂κ x
                = ∫ y, ∫ z, f.toOnePoint z ∂(κ ^ n) y ∂κ x := by
                    exact integral_congr_ae (Filter.Eventually.of_forall ih)
            _ = ∫ y, f.toOnePoint y ∂((κ ^ n) ∘ₖ κ) (x : OnePoint S) :=
                    (Kernel.integral_comp (η := κ ^ n) (κ := κ) (a := (x : OnePoint S)) hint).symm
            _ = ∫ y, f.toOnePoint y ∂(κ ^ (n + 1)) (x : OnePoint S) := by
                    rw [Kernel.pow_add κ n 1, pow_one]

/-- [kallenberg2021], before Lemma 17.7: `T^λ` is the transition semigroup of a pseudo-Poisson
process of rate `λ`, based on the transition operator `λ R_λ`. -/
theorem yosidaSemigroup_eq_integral_of_isPseudoPoisson [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    (hT : IsFellerSemigroup T) {lam : ℝ≥0} (hlam : 0 < lam) {κ : Kernel (OnePoint S) (OnePoint S)}
    (hκ : ∀ (f : C₀(S, ℝ)) (x : S), lam * fellerResolvent T lam f x = ∫ y, f.toOnePoint y ∂κ x)
    (hκ' : κ OnePoint.infty = Measure.dirac OnePoint.infty) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → OnePoint S} {Y : ℕ → Ω → OnePoint S} {N : ℝ≥0 → Ω → ℕ}
    (hX : IsPseudoPoisson X Y N κ lam P) {x : OnePoint S} (hx : ∀ᵐ ω ∂P, X 0 ω = x) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (yosidaSemigroup T lam t f).toOnePoint x = ∫ ω, f.toOnePoint (X t ω) ∂P := by
  have _ : IsFellerSemigroup T := hT
  have _ : (0 : ℝ≥0) < lam := hlam
  let _ : StandardBorelSpace (OnePoint S) := standardBorelSpace_onePoint S
  have : IsMarkovKernel κ := hX.isMarkovKernel
  let X' : ℝ≥0 → Ω → OnePoint S := fun t ω => Y (N t ω) ω
  have hXm' : ∀ t, Measurable (X' t) := by
    intro t
    have hYseq_meas : Measurable fun ω n => Y n ω :=
      measurable_pi_iff.2 hX.measurable_chain
    have hEval : Measurable fun p : (ℕ → OnePoint S) × ℕ => p.1 p.2 :=
      measurable_from_prod_countable_left fun n => measurable_pi_apply n
    exact hEval.comp (hYseq_meas.prodMk (hX.isPoissonCounting.measurable t))
  have hX' : IsPseudoPoisson X' Y N κ lam P :=
    { hX with ae_eq := by filter_upwards with ω; intro t; rfl }
  obtain ⟨μ, hμsem, htrans, hμseries⟩ := exists_semigroup_of_isPseudoPoisson hXm' hX'
  have hX'0_ae : X' 0 =ᵐ[P] fun _ => x := by
    filter_upwards [hX.ae_eq, hx] with ω hae hx0
    simpa [X'] using (hae 0).symm.trans hx0
  have hmap0 : P.map (X' 0) = Measure.dirac x := by
    rw [Measure.map_congr hX'0_ae, Measure.map_const]
    simp
  have hmap_t : P.map (X' t) = μ t x := by
    rw [Kallenberg.map_eq_bind_initial (μ := μ) (X := X')
      (𝓕 := Filtration.induced X' hXm') (P := P) htrans t,
      hmap0, Measure.dirac_bind (μ t).measurable]
  have hIntEq : (μ t).transitionOp (fun y : OnePoint S => f.toOnePoint y) x =
      ∫ ω, f.toOnePoint (X t ω) ∂P := by
    rw [Kernel.transitionOp]
    calc
      ∫ y, f.toOnePoint y ∂(μ t x)
          = ∫ y, f.toOnePoint y ∂(P.map (X' t)) := by rw [hmap_t]
      _ = ∫ ω, f.toOnePoint (X' t ω) ∂P := by
            exact integral_map (hXm' t).aemeasurable
              f.toOnePoint.continuous.measurable.aestronglyMeasurable
      _ = ∫ ω, f.toOnePoint (X t ω) ∂P := by
            apply integral_congr_ae
            filter_upwards [hX.ae_eq] with ω hae
            rw [hae t]
  have hbdd : ∃ C, ∀ y : OnePoint S, |f.toOnePoint y| ≤ C := by
    refine ⟨‖f‖, fun y => ?_⟩
    induction y using OnePoint.rec with
    | infty => simp
    | coe x => simpa using f.toBCF.norm_coe_le_norm x
  have hRseries : HasSum (fun n : ℕ =>
      Real.exp (-((lam : ℝ) * (t : ℝ))) * ((lam : ℝ) * (t : ℝ)) ^ n / n.factorial *
        ∫ y, f.toOnePoint y ∂(κ ^ n) x)
      (∫ ω, f.toOnePoint (X t ω) ∂P) := by
    have hμ := hμseries t (fun y : OnePoint S => f.toOnePoint y)
      f.toOnePoint.continuous.measurable hbdd x
    have hμ' : HasSum (fun n : ℕ =>
        Real.exp (-((lam : ℝ) * (t : ℝ))) * ((lam : ℝ) * (t : ℝ)) ^ n / n.factorial *
          ∫ y, f.toOnePoint y ∂(κ ^ n) x)
        ((μ t).transitionOp (fun y : OnePoint S => f.toOnePoint y) x) := by
      refine hμ.congr_fun (fun n => ?_)
      simp only [Kernel.transitionOp]
    rwa [hIntEq] at hμ'
  have hLseries : HasSum (fun n : ℕ =>
      Real.exp (-((lam : ℝ) * (t : ℝ))) * ((lam : ℝ) * (t : ℝ)) ^ n / n.factorial *
        ∫ y, f.toOnePoint y ∂(κ ^ n) x)
      ((yosidaSemigroup T lam t f).toOnePoint x) := by
    have h := hasSum_yosidaSemigroup_toOnePoint T (lam : ℝ) t f x
    refine h.congr_fun (fun n => ?_)
    have hiter := iterate_toOnePoint_eq_integral (κ := κ)
      (J := (lam : ℝ) • fellerResolvent T (lam : ℝ))
      (hJ := by intro g y; simpa [smul_apply, smul_eq_mul] using hκ g y)
      hκ' n f x
    rw [hiter]
  exact hLseries.unique hRseries

end Main

end Kallenberg.Internal.Feller
