/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.Supplements.BrownianBridge
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Auxiliary results: Squared norm law and transform uniqueness

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RayKnightLaw`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval RealInnerProductSpace

namespace Kallenberg.Internal.LocalTime

/-- For a finite set `J` reindexed by `Fin J.card`, a sum of weighted values over `J` equals the
corresponding sum over `Fin J.card`. -/
private lemma sum_finset_ite_mul {J : Finset I} (e : J ≃ Fin J.card) (u : Fin J.card → ℝ)
    (f : I → ℝ) :
    (∑ i ∈ J, (if h : i ∈ J then u (e ⟨i, h⟩) else 0) * f i) =
      ∑ k : Fin J.card, u k * f (e.symm k : I) := by
  rw [← Finset.sum_coe_sort J (fun i : I =>
    (if h : i ∈ J then u (e ⟨i, h⟩) else 0) * f i)]
  have h1 : (fun j : J =>
      (if h : (j : I) ∈ J then u (e ⟨(j : I), h⟩) else 0) * f (j : I)) =
      fun j : J => u (e j) * f (j : I) := by
    funext j
    simp
  rw [h1]
  simpa using Equiv.sum_comp e (fun k : Fin J.card => u k * f (e.symm k : I))

/-- The map reassembling a tuple of real paths indexed by `Fin d` into a path in `ℝᵈ` is
measurable. -/
private lemma measurable_reassemble {d : ℕ} :
    Measurable (fun (f : Fin d → (ℝ≥0 → ℝ)) (t : ℝ≥0) =>
      WithLp.toLp 2 (fun i : Fin d => f i t)) := by
  refine measurable_pi_iff.2 fun t => ?_
  have h : Measurable (fun f : Fin d → (ℝ≥0 → ℝ) => (fun i : Fin d => f i t)) :=
    measurable_pi_iff.2 fun i => by fun_prop
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp h

/-- The coordinate paths of a Brownian motion in `ℝᵈ` are almost everywhere measurable as
functions of the time and the sample point. -/
private lemma aemeasurable_coord_path {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsBrownianVec W P) (i : Fin d) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ W t ω i) P := by
  have hpre : IsPreBrownianReal (fun t ω ↦ W t ω i) P := (hW.isBrownianReal i).toIsPreBrownianReal
  have hmeas : ∀ t : ℝ≥0, AEMeasurable (fun ω ↦ W t ω i) P := fun t => hpre.aemeasurable t
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ W t ω i := (hW.isBrownianReal i).cont
  exact Kallenberg.Internal.Supplements.aemeasurable_path_of_ae_continuous hmeas hcont

/-- A Brownian motion in `ℝᵈ` is almost everywhere measurable as a function of the time and the
sample point. -/
private lemma aemeasurable_vec_path {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hW : IsBrownianVec W P) : AEMeasurable (fun ω (t : ℝ≥0) ↦ W t ω) P := by
  have hcoord : ∀ i : Fin d, AEMeasurable (fun ω (t : ℝ≥0) ↦ W t ω i) P :=
    fun i => aemeasurable_coord_path hW i
  have htuple : AEMeasurable (fun ω (i : Fin d) (t : ℝ≥0) ↦ W t ω i) P :=
    AEMeasurable.of_eval hcoord
  have hcomp := (measurable_reassemble (d := d)).comp_aemeasurable htuple
  have heq : (fun ω (t : ℝ≥0) => W t ω) =
      (fun f : Fin d → (ℝ≥0 → ℝ) => fun (t : ℝ≥0) => WithLp.toLp 2 (fun i : Fin d => f i t)) ∘
        (fun ω (i : Fin d) (t : ℝ≥0) => W t ω i) := by
    funext ω t
    exact (WithLp.toLp_ofLp 2 (W t ω)).symm
  rw [heq]
  exact hcomp

/-- Two processes on `[0, 1]` with almost surely continuous paths, almost surely nonnegative
coordinates and the same joint Laplace transforms on finite sets have the same law. -/
theorem identDistrib_of_laplace {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : I → Ω → ℝ} {Y : I → Ω' → ℝ}
    (hXm : ∀ t : I, AEMeasurable (X t) P) (hYm : ∀ t : I, AEMeasurable (Y t) P')
    (hXc : ∀ᵐ ω ∂P, Continuous fun t : I ↦ X t ω)
    (hYc : ∀ᵐ ω ∂P', Continuous fun t : I ↦ Y t ω)
    (hXnn : ∀ t : I, ∀ᵐ ω ∂P, 0 ≤ X t ω)
    (hYnn : ∀ t : I, ∀ᵐ ω ∂P', 0 ≤ Y t ω)
    (hLap : ∀ (J : Finset I) (a : I → ℝ), (∀ i ∈ J, 0 ≤ a i) →
      ∫ ω, Real.exp (-∑ i ∈ J, a i * X i ω) ∂P =
      ∫ ω, Real.exp (-∑ i ∈ J, a i * Y i ω) ∂P') :
    IdentDistrib (fun ω (t : I) ↦ X t ω) (fun ω (t : I) ↦ Y t ω) P P' := by
  classical
  have hXae : AEMeasurable (fun ω (t : I) ↦ X t ω) P :=
    Kallenberg.Internal.Supplements.aemeasurable_path_of_ae_continuous hXm hXc
  have hYae : AEMeasurable (fun ω (t : I) ↦ Y t ω) P' :=
    Kallenberg.Internal.Supplements.aemeasurable_path_of_ae_continuous hYm hYc
  refine Kallenberg.Internal.Supplements.identDistrib_path_of_forall_finset hXae hYae ?_
  intro J
  let e : J ≃ Fin J.card := J.equivFin
  let XJ : Ω → EuclideanSpace ℝ (Fin J.card) :=
    fun ω ↦ WithLp.toLp 2 (fun k : Fin J.card => X (e.symm k : I) ω)
  let YJ : Ω' → EuclideanSpace ℝ (Fin J.card) :=
    fun ω ↦ WithLp.toLp 2 (fun k : Fin J.card => Y (e.symm k : I) ω)
  have hXJm : AEMeasurable XJ P := by
    refine (MeasurableEquiv.toLp 2 (Fin J.card → ℝ)).measurable.comp_aemeasurable ?_
    exact AEMeasurable.of_eval fun k => hXm (e.symm k : I)
  have hYJm : AEMeasurable YJ P' := by
    refine (MeasurableEquiv.toLp 2 (Fin J.card → ℝ)).measurable.comp_aemeasurable ?_
    exact AEMeasurable.of_eval fun k => hYm (e.symm k : I)
  have hμsupp : (P.map XJ) (nonnegOrthant J.card)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hXJm
      (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant.measurableSet).compl]
    have hall : ∀ᵐ ω ∂P, ∀ k : Fin J.card, 0 ≤ X (e.symm k : I) ω :=
      ae_all_iff.2 fun k => hXnn (e.symm k : I)
    have hnn : ∀ᵐ ω ∂P, XJ ω ∈ nonnegOrthant J.card := by
      filter_upwards [hall] with ω hω
      intro k
      simpa [XJ] using hω k
    exact ae_iff.1 hnn
  have hνsupp : (P'.map YJ) (nonnegOrthant J.card)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hYJm
      (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant.measurableSet).compl]
    have hall : ∀ᵐ ω ∂P', ∀ k : Fin J.card, 0 ≤ Y (e.symm k : I) ω :=
      ae_all_iff.2 fun k => hYnn (e.symm k : I)
    have hnn : ∀ᵐ ω ∂P', YJ ω ∈ nonnegOrthant J.card := by
      filter_upwards [hall] with ω hω
      intro k
      simpa [YJ] using hω k
    exact ae_iff.1 hnn
  have hlaplace : ∀ u ∈ nonnegOrthant J.card,
      ∫ x, Real.exp (-⟪u, x⟫) ∂(P.map XJ) = ∫ x, Real.exp (-⟪u, x⟫) ∂(P'.map YJ) := by
    intro u hu
    let a : I → ℝ := fun i => if h : i ∈ J then u (e ⟨i, h⟩) else 0
    have ha : ∀ i ∈ J, 0 ≤ a i := by
      intro i hi
      simp only [a, dite_eq_left hi]
      exact hu (e ⟨i, hi⟩)
    have hinnerX : ∀ ω, ⟪u, XJ ω⟫ = ∑ k : Fin J.card, u k * X (e.symm k : I) ω := by
      intro ω
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [XJ, RCLike.inner_apply, mul_comm]
    have hinnerY : ∀ ω, ⟪u, YJ ω⟫ = ∑ k : Fin J.card, u k * Y (e.symm k : I) ω := by
      intro ω
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [YJ, RCLike.inner_apply, mul_comm]
    have hXint : ∫ x, Real.exp (-⟪u, x⟫) ∂(P.map XJ) =
        ∫ ω, Real.exp (-∑ k : Fin J.card, u k * X (e.symm k : I) ω) ∂P := by
      rw [integral_map hXJm (by fun_prop : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin J.card) => Real.exp (-⟪u, x⟫)) (P.map XJ))]
      congr 1
      funext ω
      rw [hinnerX ω]
    have hYint : ∫ x, Real.exp (-⟪u, x⟫) ∂(P'.map YJ) =
        ∫ ω, Real.exp (-∑ k : Fin J.card, u k * Y (e.symm k : I) ω) ∂P' := by
      rw [integral_map hYJm (by fun_prop : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin J.card) => Real.exp (-⟪u, x⟫)) (P'.map YJ))]
      congr 1
      funext ω
      rw [hinnerY ω]
    rw [hXint, hYint]
    have hXsum : (fun ω => Real.exp (-∑ k : Fin J.card, u k * X (e.symm k : I) ω)) =
        (fun ω => Real.exp (-∑ i ∈ J, a i * X i ω)) := by
      funext ω
      simp only [a]
      rw [← sum_finset_ite_mul e u (fun i => X i ω)]
    have hYsum : (fun ω => Real.exp (-∑ k : Fin J.card, u k * Y (e.symm k : I) ω)) =
        (fun ω => Real.exp (-∑ i ∈ J, a i * Y i ω)) := by
      funext ω
      simp only [a]
      rw [← sum_finset_ite_mul e u (fun i => Y i ω)]
    rw [hXsum, hYsum, hLap J a ha]
  have hμν : P.map XJ = P'.map YJ :=
    Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hμsupp hνsupp hlaplace
  have hident : IdentDistrib XJ YJ P P' := ⟨hXJm, hYJm, hμν⟩
  let ψ : EuclideanSpace ℝ (Fin J.card) → (J → ℝ) := fun x j => x (e j)
  have hψ : Measurable ψ := by
    refine measurable_pi_iff.2 fun j => ?_
    exact (measurable_pi_apply (e j)).comp
      (MeasurableEquiv.toLp 2 (Fin J.card → ℝ)).symm.measurable
  have hcomp := hident.comp hψ
  have hfunX : (ψ ∘ XJ) = fun ω => J.restrict (X · ω) := by
    funext ω j
    simp [ψ, XJ, e]
  have hfunY : (ψ ∘ YJ) = fun ω => J.restrict (Y · ω) := by
    funext ω j
    simp [ψ, YJ, e]
  rw [hfunX, hfunY] at hcomp
  exact hcomp

/-- Check of `IsSquaredBesselOnUnitInterval`: for every Brownian motion `W` in `ℝᵈ`, on any
probability space, the process `|W|²` on `[0, 1]` is a squared Bessel process of order `d`. -/
theorem isSquaredBesselOnUnitInterval_norm_sq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsBrownianVec W P) :
    IsSquaredBesselOnUnitInterval d (fun t ω ↦ ‖W (unitInterval.toNNReal t) ω‖ ^ 2) P := by
  have hWiff := Kallenberg.isBrownianVec_iff.mp hW
  have hWcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ W t ω := hWiff.2.2
  have hWae : AEMeasurable (fun ω (t : ℝ≥0) ↦ W t ω) P := aemeasurable_vec_path hW
  have hcont : ∀ᵐ ω ∂P, Continuous fun t : I ↦ ‖W (unitInterval.toNNReal t) ω‖ ^ 2 := by
    filter_upwards [hWcont] with ω hω
    exact (hω.comp unitInterval.toNNReal_continuous).norm.pow 2
  refine ⟨hcont, ?_⟩
  obtain ⟨Ω', m', P', W', hP', -, -, -, hW'⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  refine ⟨Ω', m', P', W', hP', hW', ?_⟩
  have hW'iff := Kallenberg.isBrownianVec_iff.mp hW'
  have hW'cont : ∀ᵐ ω ∂P', Continuous fun t : ℝ≥0 ↦ W' t ω := hW'iff.2.2
  have hW'ae : AEMeasurable (fun ω (t : ℝ≥0) ↦ W' t ω) P' := aemeasurable_vec_path hW'
  let X : Fin d → Ω → (ℝ≥0 → ℝ) := fun i ω t => W t ω i
  let X' : Fin d → Ω' → (ℝ≥0 → ℝ) := fun i ω t => W' t ω i
  have hXm : ∀ i, AEMeasurable (X i) P := fun i => aemeasurable_coord_path hW i
  have hX'm : ∀ i, AEMeasurable (X' i) P' := fun i => aemeasurable_coord_path hW' i
  have hpi : P.map (fun ω (i : Fin d) => X i ω) =
      Measure.pi (fun i : Fin d => P.map (X i)) :=
    hW.iIndepFun.map_fun_eq_pi_map hXm
  have hpi' : P'.map (fun ω (i : Fin d) => X' i ω) =
      Measure.pi (fun i : Fin d => P'.map (X' i)) :=
    hW'.iIndepFun.map_fun_eq_pi_map hX'm
  have hfac : ∀ i, P.map (X i) = P'.map (X' i) := fun i =>
    Kallenberg.Internal.Brownian.map_path_eq_of_isPreBrownianReal
      (hW.isBrownianReal i).toIsPreBrownianReal (hW'.isBrownianReal i).toIsPreBrownianReal
      (hXm i) (hX'm i)
  have htuple : P.map (fun ω (i : Fin d) => X i ω) =
      P'.map (fun ω (i : Fin d) => X' i ω) := by
    rw [hpi, hpi']
    congr 1
    funext i
    exact hfac i
  have hreassemble : Measurable (fun (f : Fin d → (ℝ≥0 → ℝ)) (t : ℝ≥0) =>
      WithLp.toLp 2 (fun i : Fin d => f i t)) := measurable_reassemble
  have htuple_ae : AEMeasurable (fun ω (i : Fin d) => X i ω) P :=
    AEMeasurable.of_eval fun i => hXm i
  have htuple'_ae : AEMeasurable (fun ω (i : Fin d) => X' i ω) P' :=
    AEMeasurable.of_eval fun i => hX'm i
  have hcompX : (fun f : Fin d → (ℝ≥0 → ℝ) => fun t : ℝ≥0 =>
      WithLp.toLp 2 (fun i : Fin d => f i t)) ∘ (fun ω (i : Fin d) => X i ω) =
      fun ω (t : ℝ≥0) => W t ω := by
    funext ω t
    simp [X]
  have hcompX' : (fun f : Fin d → (ℝ≥0 → ℝ) => fun t : ℝ≥0 =>
      WithLp.toLp 2 (fun i : Fin d => f i t)) ∘ (fun ω (i : Fin d) => X' i ω) =
      fun ω (t : ℝ≥0) => W' t ω := by
    funext ω t
    simp [X']
  have hmapX : (P.map (fun ω (i : Fin d) => X i ω)).map
      (fun f : Fin d → (ℝ≥0 → ℝ) => fun t : ℝ≥0 => WithLp.toLp 2 (fun i : Fin d => f i t)) =
      P.map (fun ω (t : ℝ≥0) => W t ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hreassemble.aemeasurable htuple_ae, hcompX]
  have hmapX' : (P'.map (fun ω (i : Fin d) => X' i ω)).map
      (fun f : Fin d → (ℝ≥0 → ℝ) => fun t : ℝ≥0 => WithLp.toLp 2 (fun i : Fin d => f i t)) =
      P'.map (fun ω (t : ℝ≥0) => W' t ω) := by
    rw [AEMeasurable.map_map_of_aemeasurable hreassemble.aemeasurable htuple'_ae, hcompX']
  have hmap_path : P.map (fun ω (t : ℝ≥0) => W t ω) =
      P'.map (fun ω (t : ℝ≥0) => W' t ω) := by
    rw [← hmapX, ← hmapX', htuple]
  have hident : IdentDistrib (fun ω (t : ℝ≥0) ↦ W t ω) (fun ω (t : ℝ≥0) ↦ W' t ω) P P' :=
    ⟨hWae, hW'ae, hmap_path⟩
  let G : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (I → ℝ) :=
    fun f t => ‖f (unitInterval.toNNReal t)‖ ^ 2
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun t => ?_
    exact (continuous_norm.pow 2).measurable.comp
      (measurable_pi_apply (unitInterval.toNNReal t))
  exact hident.comp hG

end Kallenberg.Internal.LocalTime
