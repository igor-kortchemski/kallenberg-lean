/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.Brownian.BrownianTimeInversion
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths

/-! # A functional solution that is not adapted to the raw filtration

Used for the statements of `Kallenberg.StochasticEquations.FunctionalSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

open ContinuousMap

namespace Kallenberg.Internal.StochasticEquations

/-- Two drivers with the same initial value and Brownian paths agreeing up to `t` cannot be
separated by a `driverFiltration d r t`-measurable set. -/
theorem mem_iff_of_driverFiltration {d r : ℕ} {t : ℝ≥0}
    {p q : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hx : p.1 = q.1) (hw : ∀ s ≤ t, p.2 s = q.2 s)
    {A : Set ((Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)))}
    (hA : MeasurableSet[driverFiltration d r t] A) : p ∈ A ↔ q ∈ A := by
  let Φ : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) →
      (Fin d → ℝ) × (Set.Iic t → EuclideanSpace ℝ (Fin r)) :=
    fun z ↦ (z.1, fun s ↦ z.2 s)
  have hsub : driverFiltration d r t ≤ MeasurableSpace.comap Φ inferInstance := by
    apply sup_le
    · exact MeasurableSpace.comap_le_comap_of_eq_comp (fun z ↦ z.1) measurable_fst rfl
    · rw [show evalFiltration (EuclideanSpace ℝ (Fin r)) t =
        ⨆ s ≤ t, MeasurableSpace.comap (fun w : C(ℝ≥0, EuclideanSpace ℝ (Fin r)) ↦ w s)
          inferInstance from rfl]
      simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, Function.comp_def]
      refine iSup₂_le fun s hs ↦ ?_
      exact MeasurableSpace.comap_le_comap_of_eq_comp
        (fun z : (Fin d → ℝ) × (Set.Iic t → EuclideanSpace ℝ (Fin r)) ↦ z.2 ⟨s, hs⟩)
        ((measurable_pi_apply _).comp measurable_snd) rfl
  rcases hsub A hA with ⟨B, _, hBA⟩
  have hr : Φ p = Φ q := by
    apply Prod.ext
    · exact hx
    · funext s
      exact hw s s.2
  rw [← hBA]
  simp only [Set.mem_preimage, hr]

private def sublinearAlongNat (w : C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) : Prop :=
  Tendsto (fun n : ℕ ↦ w (n + 1) 0 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0)

private lemma measurableSet_sublinearAlongNat :
    MeasurableSet {w | sublinearAlongNat w} := by
  exact measurableSet_tendsto (𝓝 0) fun n ↦
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
      (ContinuousMap.measurable_eval ((n : ℝ≥0) + 1))).div_const _

open scoped Classical in
private noncomputable def rawFunctional
    (p : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1))) : C(ℝ≥0, Fin 1 → ℝ) :=
  if sublinearAlongNat p.2 then
    ⟨fun t ↦ p.1 + WithLp.ofLp (p.2 t),
      continuous_const.add ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp p.2.continuous)⟩
  else 0

private lemma measurable_rawFunctional : Measurable rawFunctional := by
  classical
  unfold rawFunctional
  apply Measurable.ite
  · exact measurableSet_sublinearAlongNat.preimage measurable_snd
  · apply ContinuousMap.measurable_iff_eval.2
    intro t
    exact measurable_fst.add
      (((WithLp.measurable_ofLp 2 _).comp (ContinuousMap.measurable_eval t)).comp measurable_snd)
  · exact measurable_const

private lemma not_adapted_rawFunctional :
    ¬ Adapted (driverFiltration 1 1) fun t p ↦ rawFunctional p t := by
  let w : C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun t ↦ (t : ℝ) • (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))), by fun_prop⟩
  let p : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) := (fun _ ↦ 1, 0)
  let q : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) := (fun _ ↦ 1, w)
  have hqbad : ¬ sublinearAlongNat q.2 := by
    intro h
    have hone : Tendsto (fun n : ℕ ↦ q.2 (n + 1) 0 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : (fun n : ℕ ↦ q.2 (n + 1) 0 / ((n + 1 : ℕ) : ℝ)) = fun _ ↦ (1 : ℝ) := by
        funext n
        simp [q, w]
        positivity
      rw [heq]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h hone)
  have hpValue : rawFunctional p 0 0 = 1 := by
    simp [rawFunctional, sublinearAlongNat, p]
  have hqValue : rawFunctional q 0 0 = 0 := by
    simp [rawFunctional, hqbad, q]
  intro h
  let A : Set (Fin 1 → ℝ) := (fun x ↦ x 0) ⁻¹' {1}
  have hAm : MeasurableSet A := measurableSet_singleton 1 |>.preimage (measurable_pi_apply 0)
  have hpre : MeasurableSet[driverFiltration 1 1 0] ((fun z ↦ rawFunctional z 0) ⁻¹' A) :=
    hAm.preimage (h 0)
  have hsep := mem_iff_of_driverFiltration (p := p) (q := q) (t := 0) rfl (by
    intro s hs
    have hs0 : s = 0 := nonpos_iff_eq_zero.mp hs
    subst s
    simp [p, q, w]) hpre
  have hpMem : p ∈ (fun z ↦ rawFunctional z 0) ⁻¹' A := by
    change rawFunctional p 0 0 = 1
    exact hpValue
  have hqNot : q ∉ (fun z ↦ rawFunctional z 0) ⁻¹' A := by
    change rawFunctional q 0 0 ≠ 1
    rw [hqValue]
    exact zero_ne_one
  exact hqNot (hsep.mp hpMem)

private lemma ae_sublinearAlongNat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    (hB : IsBrownianVec (fun t ω ↦ B ω t) P) :
    ∀ᵐ ω ∂P, sublinearAlongNat (B ω) := by
  have hY := Kallenberg.Internal.Brownian.isBrownianReal_inversion (hB.isBrownianReal (0 : Fin 1))
  have hn : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    simpa [NNReal.coe_div, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hY.tendsto_nhds_zero] with ω hω
  have hlim := hω.comp hn
  simpa [sublinearAlongNat, Function.comp_def, one_div, div_eq_mul_inv, mul_comm] using hlim

private lemma ae_eq_rawFunctional_of_isSDESolution
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1))}
    {X : Ω → C(ℝ≥0, Fin 1 → ℝ)}
    (hX : IsSDESolution (scalarDiffusion fun _ ↦ 1) (scalarDrift fun _ ↦ 0) 𝓕 P B X) :
    ∀ᵐ ω ∂P, X ω = rawFunctional (X ω 0, B ω) := by
  have hσ : IsProgressiveFunctional (scalarDiffusion fun _ ↦ 1) :=
    isProgressiveFunctional_stateFunctional stronglyMeasurable_const
  have hb : IsProgressiveFunctional (scalarDrift fun _ ↦ 0) :=
    isProgressiveFunctional_stateFunctional stronglyMeasurable_const
  obtain ⟨hRC, hComp, hB, -, -, J, hJ, hEq⟩ := (isSDESolution_iff hσ hb).1 hX
  let solutionRightContinuous : 𝓕.IsRightContinuous := hRC
  have hJ00 : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun _ _ ↦ (1 : ℝ)) (J 0 0) := by
    simpa [scalarDiffusion, stateFunctional] using hJ (0 : Fin 1) (0 : Fin 1)
  have hBsm : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ B ω t 0) :=
    isContinuousSemimartingale_examples.1 _ hJ00.integrator
  have hBoneSem : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun _ _ ↦ 1)
      (fun t ω ↦ B ω t 0 - B ω 0 0) :=
    Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_one hComp hBsm
  have hBone : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t 0) (fun _ _ ↦ 1)
      (fun t ω ↦ B ω t 0 - B ω 0 0) :=
    ((isSemimartingaleIntegral_special_cases hComp).1 _ hJ00.integrator hJ00.integrand).mp hBoneSem
  have hJeq : Indistinguishable P (J 0 0) (fun t ω ↦ B ω t 0 - B ω 0 0) :=
    isStochasticIntegral_unique hComp hJ00 hBone
  filter_upwards [hEq, hJeq, Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hB.isBrownianVec,
    ae_sublinearAlongNat hB.isBrownianVec] with ω hω hJω hB0ω hgood
  apply ContinuousMap.ext
  intro t
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have heq := hω t 0
  simp [scalarDrift, stateFunctional] at heq
  rw [hJω t] at heq
  have hB00 : B ω 0 0 = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hB0ω
  simp [hB00] at heq
  rw [rawFunctional, ite_eq_left hgood]
  simpa [hB00] using heq

/-- A measurable functional solution of the scalar equation with unit diffusion and zero drift that
is not adapted to the raw driver filtration, giving the counterexample for [kallenberg2021], Lemma
32.15 (ii). -/
theorem exists_functional_solution_not_adapted :
    ∃ F : (Fin 1 → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin 1)) → C(ℝ≥0, Fin 1 → ℝ), Measurable F ∧
      (∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin 1)))
        (X : Ω → C(ℝ≥0, Fin 1 → ℝ)), IsProbabilityMeasure P →
          IsSDESolution (scalarDiffusion fun _ ↦ 1) (scalarDrift fun _ ↦ 0) 𝓕 P B X → ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) ∧
        ¬ Adapted (driverFiltration 1 1) fun t p ↦ F p t := by
  refine ⟨rawFunctional, measurable_rawFunctional, ?_, not_adapted_rawFunctional⟩
  intro Ω m P 𝓕 B X hP hX
  let solutionProbability : IsProbabilityMeasure P := hP
  exact ae_eq_rawFunctional_of_isSDESolution hX

end Kallenberg.Internal.StochasticEquations
