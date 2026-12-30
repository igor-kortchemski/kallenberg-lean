/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyProcess
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Markov.Basic
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.Markov.Increments
public import Kallenberg.Internal.Markov.Groups
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # Auxiliary results

[kallenberg2021], 16.2: existence of a Lévy process with given characteristics.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Characteristics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction RealInnerProductSpace

namespace Kallenberg.Internal.Feller

variable {d : ℕ}

/-- Scaling by one does not change the characteristic triple. -/
private lemma scaleLevyTriple_one (T : LevyTriple d) :
    scaleLevyTriple T 1 = T := by
  cases T with
  | mk cov drift levy ps lv =>
    simp only [scaleLevyTriple, NNReal.coe_one, one_smul, ENNReal.ofReal_one]

/-- A probability law with characteristics `t T`. -/
private noncomputable def levyLaw (T : LevyTriple d) (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (Kallenberg.Internal.InfinitelyDivisible.exists_hasCharacteristics (scaleLevyTriple T t))

/-- The measure `levyLaw T t` is a probability measure. -/
private lemma isProbabilityMeasure_levyLaw (T : LevyTriple d) (t : ℝ≥0) :
    IsProbabilityMeasure (levyLaw T t) :=
  (Classical.choose_spec
    (Kallenberg.Internal.InfinitelyDivisible.exists_hasCharacteristics (scaleLevyTriple T t))).1

private local instance instIsProbabilityMeasureLevyLaw (T : LevyTriple d) (t : ℝ≥0) :
    IsProbabilityMeasure (levyLaw T t) :=
  isProbabilityMeasure_levyLaw T t

/-- The measure `levyLaw T t` has characteristics `t T`. -/
private lemma hasCharacteristics_levyLaw (T : LevyTriple d) (t : ℝ≥0) :
    HasCharacteristics (levyLaw T t) (scaleLevyTriple T t) :=
  (Classical.choose_spec
    (Kallenberg.Internal.InfinitelyDivisible.exists_hasCharacteristics (scaleLevyTriple T t))).2

/-- The characteristic function of `levyLaw T t` is `e^{t ψ}`. -/
private lemma charFun_levyLaw (T : LevyTriple d) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (levyLaw T t) u =
      cexp (((t : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) := by
  rw [Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent (hasCharacteristics_levyLaw T t) u,
    levyExponent_scaleLevyTriple]

/-- At time `0`, the law is the Dirac mass at the origin. -/
private lemma levyLaw_zero (T : LevyTriple d) :
    levyLaw T 0 = Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) := by
  refine Measure.ext_of_charFun ?_
  funext u
  rw [charFun_dirac, charFun_levyLaw]
  congr 1
  simp

/-- The laws `levyLaw T t` form a convolution semigroup. -/
private lemma levyLaw_add (T : LevyTriple d) (s t : ℝ≥0) :
    levyLaw T (s + t) = levyLaw T s ∗ levyLaw T t := by
  refine Measure.ext_of_charFun ?_
  funext u
  rw [charFun_conv, charFun_levyLaw, charFun_levyLaw, charFun_levyLaw]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The transition kernel at time `t`: translation of `levyLaw T t` by `x`. -/
private noncomputable def levyKernel (T : LevyTriple d) (t : ℝ≥0) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  (Kernel.id ×ₖ Kernel.const (EuclideanSpace ℝ (Fin d)) (levyLaw T t)).map fun p => p.1 + p.2

/-- The value of `levyKernel T t` at `x` is the image of `levyLaw T t` by translation by `x`. -/
private lemma levyKernel_apply (T : LevyTriple d) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    levyKernel T t x = (levyLaw T t).map (fun y => x + y) := by
  rw [levyKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- The kernels `levyKernel T t` are probability kernels. -/
private lemma isMarkovKernel_levyKernel (T : LevyTriple d) (t : ℝ≥0) :
    IsMarkovKernel (levyKernel T t) := by
  rw [levyKernel]
  exact Kernel.IsMarkovKernel.map _ measurable_add

private local instance instIsMarkovKernelLevyKernel (T : LevyTriple d) (t : ℝ≥0) :
    IsMarkovKernel (levyKernel T t) :=
  isMarkovKernel_levyKernel T t

/-- At time `0`, the transition kernel is the identity. -/
private lemma levyKernel_zero (T : LevyTriple d) :
    levyKernel T 0 = Kernel.id := by
  refine Kernel.ext fun x => ?_
  rw [levyKernel_apply, levyLaw_zero, Measure.map_dirac' (by fun_prop), add_zero, Kernel.id_apply]

/-- The transition kernel commutes with convolution: binding `levyKernel T t` after translating
`μ` by `x` gives the translation by `x` of `μ ∗ levyLaw T t`. -/
private lemma bind_levyKernel_eq_conv_map (T : LevyTriple d) (t : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    (μ.map (fun y => x + y)).bind (levyKernel T t) =
      (μ ∗ levyLaw T t).map (fun w => x + w) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  have hL : (∫⁻ a, ∫⁻ z, f z ∂levyKernel T t a ∂(μ.map (fun y => x + y))) =
      ∫⁻ y, ∫⁻ z, f z ∂levyKernel T t (x + y) ∂μ := by
    rw [lintegral_map (f := fun b => ∫⁻ z, f z ∂levyKernel T t b)
      (by fun_prop : Measurable fun b => ∫⁻ z, f z ∂levyKernel T t b)
      (by fun_prop : Measurable fun y => x + y)]
  rw [hL]
  rw [lintegral_map hf (by fun_prop : Measurable fun w => x + w)]
  rw [Measure.conv]
  rw [lintegral_map (f := fun a => f (x + a))
    (hf.comp (by fun_prop : Measurable fun a => x + a))
    (by fun_prop : Measurable fun p : _ × _ => p.1 + p.2)]
  have hprod : (∫⁻ a : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        f (x + (a.1 + a.2)) ∂(μ.prod (levyLaw T t))) =
      ∫⁻ y, ∫⁻ z, f (x + (y + z)) ∂levyLaw T t ∂μ :=
    lintegral_prod (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        f (x + (p.1 + p.2)))
      (hf.comp (by fun_prop : Measurable fun p : _ × _ => x + (p.1 + p.2))).aemeasurable
  rw [hprod]
  refine lintegral_congr fun y => ?_
  rw [levyKernel_apply, lintegral_map hf (by fun_prop : Measurable fun z => (x + y) + z)]
  exact lintegral_congr fun z => by rw [add_assoc]

/-- The kernels `levyKernel T t` form a convolution semigroup. -/
private lemma levyKernel_add (T : LevyTriple d) (s t : ℝ≥0) :
    levyKernel T (s + t) = levyKernel T t ∘ₖ levyKernel T s := by
  refine Kernel.ext fun x => ?_
  rw [Kernel.comp_apply, levyKernel_apply, levyKernel_apply]
  rw [bind_levyKernel_eq_conv_map, levyLaw_add]

/-- The kernels `(s, t) ↦ levyKernel T (t - s)` form a transition system. -/
private lemma isTransitionSystem_levyKernel (T : LevyTriple d) :
    Kernel.IsTransitionSystem (fun s t : ℝ≥0 => levyKernel T (t - s)) := by
  refine ⟨fun _ _ _ => isMarkovKernel_levyKernel T _, fun t => ?_, fun s t v hst htv => ?_⟩
  · rw [tsub_self, levyKernel_zero]
  · have hsub : v - s = (t - s) + (v - t) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, NNReal.coe_sub (hst.trans htv), NNReal.coe_sub hst, NNReal.coe_sub htv]
      ring
    rw [hsub, levyKernel_add]

/-- The law on the path space `ℝ≥0 → E` with transition kernels `levyKernel T (t - s)` and
initial law `δ₀`. -/
private noncomputable def pathLaw (T : LevyTriple d) :
    Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (Kallenberg.existsUnique_isPathLaw (isTransitionSystem_levyKernel T) (Measure.dirac 0))

/-- `pathLaw T` is a path law for the transition kernels `levyKernel T (t - s)`. -/
private lemma isPathLaw_pathLaw (T : LevyTriple d) :
    IsPathLaw (fun s t : ℝ≥0 => levyKernel T (t - s)) (Measure.dirac 0) (pathLaw T) :=
  (Classical.choose_spec
    (Kallenberg.existsUnique_isPathLaw (isTransitionSystem_levyKernel T) (Measure.dirac 0))).1

/-- `pathLaw T` is a probability measure. -/
private lemma isProbabilityMeasure_pathLaw (T : LevyTriple d) :
    IsProbabilityMeasure (pathLaw T) :=
  (isPathLaw_pathLaw T).isProbabilityMeasure

private local instance instIsProbabilityMeasurePathLaw (T : LevyTriple d) :
    IsProbabilityMeasure (pathLaw T) :=
  isProbabilityMeasure_pathLaw T

/-- Under `pathLaw T`, the coordinate process starts at `0` almost surely. -/
private lemma ae_eval_zero_pathLaw (T : LevyTriple d) :
    ∀ᵐ x ∂pathLaw T, x 0 = (0 : EuclideanSpace ℝ (Fin d)) := by
  have hmap : (pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x 0) =
      Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) := by
    simpa using (isPathLaw_pathLaw T).map_bot
  refine ae_of_ae_map (μ := pathLaw T) (p := fun y : EuclideanSpace ℝ (Fin d) => y = 0)
    (f := fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x 0)
    (measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) 0).aemeasurable ?_
  rw [hmap]
  simp

/-- The coordinate process under `pathLaw T` has the transition kernels `levyKernel T (t - s)`. -/
private lemma hasTransitionKernels_pathLaw (T : LevyTriple d) :
    HasTransitionKernels (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t) Filtration.piLE
      (fun s t : ℝ≥0 => levyKernel T (t - s)) (pathLaw T) :=
  (isPathLaw_pathLaw T).hasTransitionKernels

/-- Starting from any probability measure on `E`, translating by the variable `u` and drawing the
increment from `levyLaw T h` gives the law `levyLaw T h` of the difference. -/
private lemma compProd_levyKernel_map_sub (T : LevyTriple d)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (h : ℝ≥0) :
    ((ν ⊗ₘ levyKernel T h).map
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.2 - p.1)) =
        levyLaw T h := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf (by fun_prop : Measurable fun p : _ × _ => p.2 - p.1)]
  rw [Measure.lintegral_compProd (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      f (p.2 - p.1))
    (hf.comp (by fun_prop : Measurable fun p : _ × _ => p.2 - p.1))]
  have hinner (u : EuclideanSpace ℝ (Fin d)) :
      (∫⁻ v, f (v - u) ∂(levyKernel T h u)) =
        ∫⁻ z, f z ∂levyLaw T h := by
    rw [levyKernel_apply]
    rw [lintegral_map (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin d) => f (v - u))
      (by fun_prop : Measurable fun z => u + z)]
    exact lintegral_congr fun z => by rw [add_sub_cancel_left]
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

/-- For `s ≤ t`, the increment `X t - X s` under `pathLaw T` has law `levyLaw T (t - s)`. -/
private lemma hasLaw_sub_pathLaw (T : LevyTriple d) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x t - x s)
      (levyLaw T (t - s)) (pathLaw T) := by
  have hker := hasTransitionKernels_pathLaw T
  have hcond : HasCondDistrib
      (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t)
      (fun (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x s)
      (levyKernel T (t - s)) (pathLaw T) :=
    ((Kallenberg.hasTransitionKernels_iff (μ := fun s t : ℝ≥0 => levyKernel T (t - s))
      (X := fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t)
      (𝓕 := Filtration.piLE) (P := pathLaw T)
      (fun _ _ _ => isMarkovKernel_levyKernel T _)).1 hker).2 hst
  refine ⟨?_, ?_⟩
  · exact ((measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) t).sub
      (measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) s)).aemeasurable
  · have hmap : (pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => (x s, x t)) =
        ((pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x s)) ⊗ₘ
          levyKernel T (t - s) := hcond.map_eq
    have hcomp : (pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x t - x s) =
        ((pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => (x s, x t))).map
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.2 - p.1) := by
      rw [Measure.map_map
        (g := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.2 - p.1)
        (f := fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => (x s, x t))
        (by fun_prop) (by fun_prop)]
      rfl
    rw [hcomp, hmap]
    exact compProd_levyKernel_map_sub T _ (t - s)

/-- Under `pathLaw T`, the coordinate at time `1` has law `levyLaw T 1`. -/
private lemma map_eval_one_pathLaw (T : LevyTriple d) :
    (pathLaw T).map (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x 1) = levyLaw T 1 := by
  have hlaw := hasLaw_sub_pathLaw T (s := 0) (t := 1) zero_le_one
  have hae : (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x 1) =ᵐ[pathLaw T]
      (fun x => x 1 - x 0) := by
    filter_upwards [ae_eval_zero_pathLaw T] with x hx
    rw [hx, sub_zero]
  rw [Measure.map_congr hae, hlaw.map_eq, tsub_zero]

private local instance instMeasurableSpaceMultiplicative :
    MeasurableSpace (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  inferInstanceAs (MeasurableSpace (EuclideanSpace ℝ (Fin d)))

private local instance instMeasurableMul₂Multiplicative :
    MeasurableMul₂ (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  ⟨(measurable_add : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
    p.1 + p.2)⟩

private local instance instMeasurableInvMultiplicative :
    MeasurableInv (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  ⟨(measurable_neg : Measurable fun x : EuclideanSpace ℝ (Fin d) => -x)⟩

private lemma measurable_mulOfAdd :
    Measurable (Multiplicative.ofAdd :
      EuclideanSpace ℝ (Fin d) → Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  measurable_id

/-- The laws `levyLaw T t` transported to the multiplicative group `Multiplicative E`. -/
private noncomputable def mulLevyLaw (T : LevyTriple d) (t : ℝ≥0) :
    Measure (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  (levyLaw T t).map Multiplicative.ofAdd

private lemma isProbabilityMeasure_mulLevyLaw (T : LevyTriple d) (t : ℝ≥0) :
    IsProbabilityMeasure (mulLevyLaw T t) := by
  rw [mulLevyLaw]
  infer_instance

private local instance instIsProbabilityMeasureMulLevyLaw (T : LevyTriple d) (t : ℝ≥0) :
    IsProbabilityMeasure (mulLevyLaw T t) :=
  isProbabilityMeasure_mulLevyLaw T t

/-- The transition kernels `translateKernel (mulLevyLaw T t)` on `Multiplicative E`. -/
private noncomputable def mulLevyKernel (T : LevyTriple d) (t : ℝ≥0) :
    Kernel (Multiplicative (EuclideanSpace ℝ (Fin d)))
      (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.Markov.translateKernel (mulLevyLaw T t)

private lemma isMarkovKernel_mulLevyKernel (T : LevyTriple d) (t : ℝ≥0) :
    IsMarkovKernel (mulLevyKernel T t) :=
  Kallenberg.Internal.Markov.isMarkovKernel_translateKernel (mulLevyLaw T t)

private local instance instIsMarkovKernelMulLevyKernel (T : LevyTriple d) (t : ℝ≥0) :
    IsMarkovKernel (mulLevyKernel T t) :=
  isMarkovKernel_mulLevyKernel T t

private lemma isEquivariant_mulLevyKernel (T : LevyTriple d) (t : ℝ≥0) :
    (mulLevyKernel T t).IsEquivariant (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.Markov.isEquivariant_translateKernel (mulLevyLaw T t)

private lemma mulLevyKernel_apply_ofAdd (T : LevyTriple d) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    mulLevyKernel T t (Multiplicative.ofAdd x) =
      (levyKernel T t x).map Multiplicative.ofAdd := by
  rw [mulLevyKernel, Kallenberg.Internal.Markov.translateKernel_apply, mulLevyLaw, levyKernel_apply]
  rw [Measure.map_map
    (g := fun y : Multiplicative (EuclideanSpace ℝ (Fin d)) => Multiplicative.ofAdd x * y)
    (f := Multiplicative.ofAdd)
    (by fun_prop) measurable_mulOfAdd]
  rw [Measure.map_map
    (g := Multiplicative.ofAdd)
    (f := fun z : EuclideanSpace ℝ (Fin d) => x + z)
    measurable_mulOfAdd (by fun_prop)]
  congr 1

private lemma measureReal_mulLevyKernel (T : LevyTriple d) (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d))
    {B : Set (Multiplicative (EuclideanSpace ℝ (Fin d)))} (hB : MeasurableSet B) :
    (mulLevyKernel T t (Multiplicative.ofAdd x)).real B =
      (levyKernel T t x).real (Multiplicative.ofAdd ⁻¹' B) := by
  rw [mulLevyKernel_apply_ofAdd]
  simp only [Measure.real_def, Measure.map_apply measurable_mulOfAdd hB]

/-- The coordinate process multiplied through the type tag `Multiplicative` has the invariant
transition kernels `mulLevyKernel T (t - s)`. -/
private lemma hasTransitionKernels_mulLevyKernel (T : LevyTriple d) :
    HasTransitionKernels
      (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
        Multiplicative.ofAdd (x t))
      Filtration.piLE
      (fun s t : ℝ≥0 => mulLevyKernel T (t - s))
      (pathLaw T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact measurable_mulOfAdd.comp ((hasTransitionKernels_pathLaw T).adapted t)
  · intro s t _
    exact isMarkovKernel_mulLevyKernel T (t - s)
  · intro s t hst B hB
    have hB' : MeasurableSet (Multiplicative.ofAdd ⁻¹' B : Set (EuclideanSpace ℝ (Fin d))) :=
      hB.preimage measurable_mulOfAdd
    have h := (hasTransitionKernels_pathLaw T).condProb hst hB'
    have hfun : (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) =>
          (levyKernel T (t - s) (x s)).real (Multiplicative.ofAdd ⁻¹' B)) =
        (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) =>
          (mulLevyKernel T (t - s) (Multiplicative.ofAdd (x s))).real B) := by
      funext x
      exact (measureReal_mulLevyKernel T (t - s) (x s) hB).symm
    rw [hfun] at h
    exact h

/-- The type-tagged coordinate process has independent increments with respect to `Filtration.piLE`.
-/
private lemma hasFilteredIndepIncrements_mulLevy (T : LevyTriple d) :
    HasFilteredIndepIncrements
      (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
        Multiplicative.ofAdd (x t))
      Filtration.piLE (pathLaw T) := by
  have h1 : ∃ μ : ℝ≥0 → ℝ≥0 → Kernel
        (Multiplicative (EuclideanSpace ℝ (Fin d)))
        (Multiplicative (EuclideanSpace ℝ (Fin d))),
      HasTransitionKernels
        (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
          Multiplicative.ofAdd (x t))
        Filtration.piLE μ (pathLaw T) ∧
        ∀ s t, s ≤ t →
          (μ s t).IsEquivariant (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
    ⟨fun s t => mulLevyKernel T (t - s), hasTransitionKernels_mulLevyKernel T,
      fun s t _ => isEquivariant_mulLevyKernel T (t - s)⟩
  exact ((Kallenberg.spaceHomogeneous_tfae
    (Ω := ℝ≥0 → EuclideanSpace ℝ (Fin d)) (ι := ℝ≥0)
    (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
    (P := pathLaw T)
    (X := fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
      Multiplicative.ofAdd (x t))
    (𝓕 := Filtration.piLE)).out 1 3).mp h1

private lemma measurable_mulToAdd :
    Measurable (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :=
  measurable_id

/-- The filtration induced by the type-tagged coordinate process is `Filtration.piLE`. -/
private lemma induced_mulLevy_eq_piLE :
    Filtration.induced
      (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => Multiplicative.ofAdd (x t))
      (fun t => measurable_mulOfAdd.comp
        (measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) t)) =
      Filtration.piLE := by
  have hX : ∀ t : ℝ≥0, Measurable (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x t) :=
    fun t => measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) t
  have hY : ∀ t : ℝ≥0, Measurable
      (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => Multiplicative.ofAdd (x t)) :=
    fun t => measurable_mulOfAdd.comp (hX t)
  have hXY : Filtration.induced
      (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => Multiplicative.ofAdd (x t)) hY ≤
        Filtration.induced (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t) hX := by
    refine (Filtration.induced_le_iff hY).2 ?_
    intro t
    exact measurable_mulOfAdd.comp ((Filtration.induced_le_iff hX).1 le_rfl t)
  have hYX : Filtration.induced
      (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t) hX ≤
        Filtration.induced
          (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => Multiplicative.ofAdd (x t)) hY := by
    refine (Filtration.induced_le_iff hX).2 ?_
    intro t
    have h := measurable_mulToAdd.comp ((Filtration.induced_le_iff hY).1 le_rfl t)
    simpa [Function.comp_def, toAdd_ofAdd] using h
  rw [le_antisymm hXY hYX]
  exact Filtration.induced_eval_eq_piLE

/-- The coordinate process under `pathLaw T` has independent increments. -/
private lemma hasIndepIncrements_pathLaw (T : LevyTriple d) :
    HasIndepIncrements (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t)
      (pathLaw T) := by
  let Y : ℝ≥0 → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → Multiplicative (EuclideanSpace ℝ (Fin d)) :=
    fun t x => Multiplicative.ofAdd (x t)
  have hYm : ∀ t, Measurable (Y t) := fun t =>
    measurable_mulOfAdd.comp (measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) t)
  have hYfilt : HasFilteredIndepIncrements Y (Filtration.induced Y hYm) (pathLaw T) := by
    rw [induced_mulLevy_eq_piLE]
    exact hasFilteredIndepIncrements_mulLevy T
  have hiff := (Kallenberg.hasFilteredIndepIncrements_induced_iff (P := pathLaw T) (X := Y)
    hYm).1 hYfilt
  intro n t ht
  have h := (hiff n t ht).1
  have heq : (fun (i : Fin n) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
        (Y (t i.castSucc) x)⁻¹ * Y (t i.succ) x) =
      (fun (i : Fin n) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =>
        Multiplicative.ofAdd (x (t i.succ) - x (t i.castSucc))) := by
    funext i x
    dsimp [Y]
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    rfl
  rw [heq] at h
  have hto : ∀ _ : Fin n, Measurable (Multiplicative.toAdd :
      Multiplicative (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) :=
    fun _ => measurable_mulToAdd
  have h' := h.comp (fun _ => Multiplicative.toAdd) hto
  simpa [Function.comp_def, toAdd_div, toAdd_ofAdd] using h'

/-- The coordinate process under `pathLaw T` has stationary increments. -/
private lemma hasStationaryIncrements_pathLaw (T : LevyTriple d) :
    HasStationaryIncrements (fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t)
      (pathLaw T) := by
  intro s t h
  have h1 := hasLaw_sub_pathLaw T (s := s) (t := s + h) le_self_add
  have h2 := hasLaw_sub_pathLaw T (s := t) (t := t + h) le_self_add
  rw [add_tsub_cancel_left] at h1 h2
  exact h1.identDistrib h2

/-- Along any sequence `h n → 0`, the mass of `levyLaw T (h n)` outside an `ε`-ball tends to `0`. -/
private lemma levyLaw_mass_compl_tendsto_zero_seq (T : LevyTriple d)
    {h : ℕ → ℝ≥0} (hh : Tendsto h atTop (𝓝 0))
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (levyLaw T (h n)) {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ}) atTop (𝓝 0) := by
  by_cases hε_top : ε = ⊤
  · subst ε
    have hempty : {y : EuclideanSpace ℝ (Fin d) | (⊤ : ℝ≥0∞) ≤ ‖y‖ₑ} = ∅ := by
      ext y
      simp
    simp
  · let c : ℝ≥0 := ε.toNNReal
    have hc : 0 < c := ENNReal.toNNReal_pos (ne_of_gt hε) hε_top
    let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      fun n => ⟨levyLaw T (h n), isProbabilityMeasure_levyLaw T (h n)⟩
    let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      ⟨Measure.dirac (0 : EuclideanSpace ℝ (Fin d)), inferInstance⟩
    have hchar : ∀ u : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ => charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u)
          atTop (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u)) := by
      intro u
      have hhR : Tendsto (fun n : ℕ => (h n : ℝ)) atTop (𝓝 0) :=
        (NNReal.continuous_coe.tendsto 0).comp hh
      have hhC : Tendsto (fun n : ℕ => ((h n : ℝ) : ℂ)) atTop (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).comp hhR
      have hprod : Tendsto (fun n : ℕ =>
          (((h n : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u)) atTop (𝓝 0) := by
        simpa using hhC.mul_const (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u)
      have hexp : Tendsto (fun n : ℕ =>
          cexp ((((h n : ℝ) : ℂ) * Kallenberg.Internal.InfinitelyDivisible.levyExponent T u)))
            atTop (𝓝 1) := by
        have := (Complex.continuous_exp.tendsto 0).comp hprod
        simpa [Function.comp_def] using this
      simpa [μ, μ₀, charFun_levyLaw, charFun_dirac] using hexp
    have hweak : Tendsto μ atTop (𝓝 μ₀) :=
      ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 hchar
    let f : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun y => min (‖y‖₊ / c) 1
    have hfcont : Continuous f := (continuous_nnnorm.div_const c).min continuous_const
    let g : EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0 :=
      BoundedContinuousFunction.mkOfBound ⟨f, hfcont⟩ 1 (by
        intro x y
        rw [NNReal.dist_eq]
        change |(f x : ℝ) - (f y : ℝ)| ≤ 1
        have hx0 : (0 : ℝ) ≤ (f x : ℝ) := by exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ f x)
        have hx1 : (f x : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
        have hy0 : (0 : ℝ) ≤ (f y : ℝ) := by exact_mod_cast (zero_le : (0 : ℝ≥0) ≤ f y)
        have hy1 : (f y : ℝ) ≤ 1 := by exact_mod_cast min_le_right _ _
        rw [abs_le]
        constructor <;> linarith)
    have hlim : Tendsto (fun n : ℕ => ∫⁻ y, (g y : ℝ≥0∞) ∂(μ n : Measure (EuclideanSpace ℝ (Fin d))))
        atTop (𝓝 (∫⁻ y, (g y : ℝ≥0∞) ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d))))) :=
      (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hweak) g
    have hval : (∫⁻ y, (g y : ℝ≥0∞) ∂(μ₀ : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
      dsimp [μ₀]
      rw [lintegral_dirac]
      simp [g, f]
    have hlim0 : Tendsto (fun n : ℕ =>
        ∫⁻ y, (g y : ℝ≥0∞) ∂(μ n : Measure (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
      simpa [hval] using hlim
    have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ} :=
      (isClosed_le continuous_const continuous_enorm).measurableSet
    have hbound (n : ℕ) :
        (levyLaw T (h n)) {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ} ≤
          ∫⁻ y, (g y : ℝ≥0∞) ∂(levyLaw T (h n)) := by
      rw [← lintegral_indicator_one hS]
      refine lintegral_mono fun y => ?_
      by_cases hy : y ∈ {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ}
      · have hc_le : c ≤ ‖y‖₊ := by
          rw [← toNNReal_enorm y]
          exact (ENNReal.toNNReal_le_toNNReal hε_top (enorm_lt_top.ne)).2 hy
        have hge : (1 : ℝ≥0) ≤ ‖y‖₊ / c := by
          rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div,
            le_div_iff₀ (by exact_mod_cast hc)]
          simpa using (NNReal.coe_le_coe.mpr hc_le : (c : ℝ) ≤ (‖y‖₊ : ℝ))
        have hg : g y = 1 := by
          change min (‖y‖₊ / c) 1 = 1
          exact min_eq_right hge
        rw [Set.indicator_of_mem hy, hg]
        simp
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun _ => zero_le) (fun n => ?_)
    dsimp [μ]
    exact hbound n

/-- As `h → 0` in `ℝ≥0`, the mass of `levyLaw T h` outside an `ε`-ball tends to `0`. -/
private lemma levyLaw_mass_compl_tendsto_zero (T : LevyTriple d)
    (ε : ℝ≥0∞) (hε : 0 < ε) :
    Tendsto (fun h : ℝ≥0 =>
      (levyLaw T h) {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ}) (𝓝 0) (𝓝 0) := by
  refine Filter.tendsto_of_seq_tendsto ?_
  intro h hh
  exact levyLaw_mass_compl_tendsto_zero_seq T hh ε hε

/-- For `s ≤ t`, the probability that `X t - X s` lies outside an `ε`-ball is the mass of
`levyLaw T (t - s)` outside the corresponding ball. -/
private lemma measure_edist_eq (T : LevyTriple d) {s t : ℝ≥0} (hst : s ≤ t)
    (ε : ℝ≥0∞) :
    (pathLaw T) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ε ≤ edist (x s) (x t)} =
      (levyLaw T (t - s)) {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ} := by
  have hlaw := hasLaw_sub_pathLaw T hst
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ} :=
    (isClosed_le continuous_const continuous_enorm).measurableSet
  have hset : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) | ε ≤ edist (x s) (x t)} =
      (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x t - x s) ⁻¹'
        {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [edist_eq_enorm_sub, show x s - x t = -(x t - x s) by abel, enorm_neg]
  rw [hset]
  exact hlaw.measure_eq hmeas

/-- The coordinate process under `pathLaw T` is continuous in probability. -/
private lemma tendstoInMeasure_pathLaw (T : LevyTriple d) :
    ∀ t : ℝ≥0, TendstoInMeasure (pathLaw T)
      (fun (r : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x r) (𝓝 t)
      (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) => x t) := by
  intro t ε hε
  refine Filter.tendsto_of_seq_tendsto ?_
  intro r hr
  let δ : ℕ → ℝ≥0 := fun n => nndist (r n) t
  have hδ_eq : δ = fun n => if t ≤ r n then r n - t else t - r n := by
    funext n
    dsimp [δ]
    rw [NNReal.nndist_eq]
    by_cases htr : t ≤ r n
    · rw [ite_eq_left htr, tsub_eq_zero_of_le htr, max_eq_left (zero_le : (0 : ℝ≥0) ≤ r n - t)]
    · have hrt : r n ≤ t := le_of_not_ge htr
      rw [ite_eq_right htr, tsub_eq_zero_of_le hrt, max_eq_right (zero_le : (0 : ℝ≥0) ≤ t - r n)]
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hnnd : Tendsto (fun n => nndist (r n) t) atTop (𝓝 (nndist t t)) :=
      (continuous_nndist.tendsto (t, t)).comp (hr.prodMk_nhds tendsto_const_nhds)
    simpa [δ] using hnnd
  have hmass := (levyLaw_mass_compl_tendsto_zero T ε hε).comp hδ
  have hfun : (fun n : ℕ => (pathLaw T) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        ε ≤ edist (x (r n)) (x t)}) =
      (fun n : ℕ => (levyLaw T (δ n)) {y : EuclideanSpace ℝ (Fin d) | ε ≤ ‖y‖ₑ}) := by
    funext n
    by_cases htr : t ≤ r n
    · have hδval : δ n = r n - t := by
        rw [hδ_eq]
        simp [htr]
      rw [hδval]
      have h := measure_edist_eq T (s := t) (t := r n) htr ε
      simpa [edist_comm] using h
    · have hrt : r n ≤ t := le_of_not_ge htr
      have hδval : δ n = t - r n := by
        rw [hδ_eq]
        simp [htr]
      rw [hδval]
      exact measure_edist_eq T (s := r n) (t := t) hrt ε
  change Tendsto (fun n : ℕ => (pathLaw T) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        ε ≤ edist (x (r n)) (x t)}) atTop (𝓝 0)
  rw [hfun]
  exact hmass

/-- [kallenberg2021], Theorem 16.2, last assertion: every triple `(a, b, ν)` is the triple of some
Lévy process in `ℝᵈ`. -/
theorem exists_isLevyProcess_hasCharacteristics (T : LevyTriple d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      (∀ t, Measurable (X t)) ∧ IsLevyProcess X P ∧ HasCharacteristics (P.map (X 1)) T := by
  refine ⟨ℝ≥0 → EuclideanSpace ℝ (Fin d), inferInstance, pathLaw T,
    fun (t : ℝ≥0) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) => x t, ?_, ?_, ?_⟩
  · exact fun t => measurable_pi_apply (X := fun _ : ℝ≥0 => EuclideanSpace ℝ (Fin d)) t
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact ae_eval_zero_pathLaw T
    · exact hasStationaryIncrements_pathLaw T
    · exact hasIndepIncrements_pathLaw T
    · exact tendstoInMeasure_pathLaw T
  · rw [map_eval_one_pathLaw T]
    have h := hasCharacteristics_levyLaw T 1
    rw [scaleLevyTriple_one T] at h
    exact h
