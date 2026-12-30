/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.DriftChangeExistence
public import Kallenberg.Internal.StochasticEquations.BrownianReconstruction

/-! # Change of the drift: uniqueness in law

Used for the statements of `Kallenberg.StochasticEquations.CoefficientTransformations`.

Two solution laws `Q₁` and `Q₂` of the equation `(σ, b)` are compared on one probability space: the
paths in `ℝ^d` get one more coordinate, a constant flag `0` or `1`, and the average of the two laws
of the flagged paths is again the law of a solution, for the same Brownian motion. The density of
the change of drift is then one random variable, and for `c = σ' h` it is a function `ζ_t(X)` of the
path without the flag, measurable for the σ-field at `t` of the evaluations
(`exists_measurable_functional_sum_integral`). Conditioning on the flag gives two laws, with the
same density `ζ_t` for `Q₁` and `Q₂`, that solve the equation `(σ, b + σ c)`. So they are equal, and
`Q₁ = Q₂` since `ζ_t > 0`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.StochasticEquations

/-- The transpose-multiply functional associated with two progressive functionals is progressive. -/
theorem isProgressiveFunctional_transpose_mulVec {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hh : IsProgressiveFunctional h) :
    IsProgressiveFunctional (fun t x ↦ (σ t x).transpose.mulVec (h t x)) := by
  intro t
  exact (by fun_prop : Continuous fun p : Matrix (Fin d) (Fin r) ℝ × (Fin d → ℝ) ↦
    p.1.transpose.mulVec p.2).comp_stronglyMeasurable ((hσ t).prodMk (hh t))

/-- Negation of a progressive vector functional is progressive. -/
theorem isProgressiveFunctional_neg {d : ℕ}
    {h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hh : IsProgressiveFunctional h) :
    IsProgressiveFunctional (fun t x ↦ -h t x) := by
  exact hh.apply (by fun_prop)

private lemma drift_add_mulVec_transpose_mulVec_neg {d r : ℕ}
    (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) :
    (fun t x ↦ (b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) +
      (σ t x).mulVec ((σ t x).transpose.mulVec (-h t x))) = b := by
  funext t x
  simp [Matrix.mulVec_neg]

private lemma uniquenessInLaw_add_mulVec_iff_of_forward {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    (hσ : IsProgressiveFunctional σ) (μ : Measure (Fin d → ℝ))
    (hforward : ∀ (b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ),
      IsProgressiveFunctional b → IsProgressiveFunctional h →
      (∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K) →
      UniquenessInLaw σ (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) μ →
        UniquenessInLaw σ b μ)
    {b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hb : IsProgressiveFunctional b) (hh : IsProgressiveFunctional h)
    (hbdd : ∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K) :
    UniquenessInLaw σ b μ ↔
      UniquenessInLaw σ (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) μ := by
  refine ⟨fun hUniq ↦ ?_, hforward b h hb hh hbdd⟩
  have hc : IsProgressiveFunctional (fun t x ↦ (σ t x).transpose.mulVec (h t x)) :=
    isProgressiveFunctional_transpose_mulVec hσ hh
  have hb' := isProgressiveFunctional_add_mulVec hσ hb hc
  have hh' := isProgressiveFunctional_neg hh
  obtain ⟨K, hK⟩ := hbdd
  have hbdd' : ∃ L : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (-h t x) j| ≤ L := by
    refine ⟨K, fun t x j ↦ ?_⟩
    simpa only [Matrix.mulVec_neg, Pi.neg_apply, abs_neg] using hK t x j
  have hback := hforward
    (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x)))
    (fun t x ↦ -h t x) hb' hh' hbdd'
  rw [drift_add_mulVec_transpose_mulVec_neg] at hback
  exact hback hUniq

/-- Uniqueness in law can equivalently be checked on laws solving the associated local martingale
problem. -/
theorem uniquenessInLaw_iff_forall_isLocalMartingaleProblemLaw {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (μ : Measure (Fin d → ℝ)) :
    UniquenessInLaw σ b μ ↔ ∀ Q Q',
      IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q →
      IsLocalMartingaleProblemLaw (fun t x ↦ σ t x * (σ t x).transpose) b Q' →
      Q.map (fun x ↦ x 0) = μ → Q'.map (fun x ↦ x 0) = μ → Q = Q' := by
  constructor
  · intro hUniq Q Q' hQ hQ' hInitQ hInitQ'
    exact hUniq Q Q' ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q).2 hQ)
      ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q').2 hQ') hInitQ hInitQ'
  · intro hUniq Q Q' hQ hQ' hInitQ hInitQ'
    exact hUniq Q Q' ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q).1 hQ)
      ((isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q').1 hQ') hInitQ hInitQ'

private lemma martingale_smul_measure {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc : c ≠ 0) (hctop : c ≠ ∞)
    {𝓕 : Filtration ℝ≥0 m} {f : ℝ≥0 → Ω → ℝ}
    (hμ : Martingale f 𝓕 μ) : Martingale f 𝓕 (c • μ) := by
  let instFiniteSmul : IsFiniteMeasure (c • μ) :=
    ⟨ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hctop) (measure_lt_top _ _)⟩
  refine ⟨hμ.stronglyAdapted, fun s t hst ↦ ?_⟩
  have hμs : Integrable (f s) μ := hμ.integrable s
  have hμt : Integrable (f t) μ := hμ.integrable t
  have hcs : Integrable (f s) (c • μ) := (integrable_smul_measure hc hctop).2 hμs
  have hct : Integrable (f t) (c • μ) := (integrable_smul_measure hc hctop).2 hμt
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hct
    (fun A _ _ ↦ hcs.integrableOn) ?_ (hμ.stronglyMeasurable s).aestronglyMeasurable).symm
  intro A hA _
  simp only [Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
    hμ.setIntegral_eq hst hA]

private lemma martingale_add_measure {Ω : Type*} {m : MeasurableSpace Ω}
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {𝓕 : Filtration ℝ≥0 m} {f : ℝ≥0 → Ω → ℝ}
    (hμ : Martingale f 𝓕 μ) (hν : Martingale f 𝓕 ν) : Martingale f 𝓕 (μ + ν) := by
  refine ⟨hμ.stronglyAdapted, fun s t hst ↦ ?_⟩
  have hμs : Integrable (f s) μ := hμ.integrable s
  have hνs : Integrable (f s) ν := hν.integrable s
  have hμt : Integrable (f t) μ := hμ.integrable t
  have hνt : Integrable (f t) ν := hν.integrable t
  have hsum_s : Integrable (f s) (μ + ν) := integrable_add_measure.2 ⟨hμs, hνs⟩
  have hsum_t : Integrable (f t) (μ + ν) := integrable_add_measure.2 ⟨hμt, hνt⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) hsum_t
    (fun A _ _ ↦ hsum_s.integrableOn) ?_ (hμ.stronglyMeasurable s).aestronglyMeasurable).symm
  intro A hA _
  simp only [Measure.restrict_add]
  rw [integral_add_measure hμs.integrableOn hνs.integrableOn,
    integral_add_measure hμt.integrableOn hνt.integrableOn,
    hμ.setIntegral_eq hst hA, hν.setIntegral_eq hst hA]

private lemma measure_eq_lintegral_inv_of_lintegral_ofReal {Ω : Type*}
    {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {Q R : @Measure Ω m₀} {ζ : Ω → ℝ}
    (hζ : Measurable[m] ζ) (hζpos : ∀ x, 0 < ζ x)
    (hR : ∀ A : Set Ω, MeasurableSet[m] A → R A = ∫⁻ x in A, ENNReal.ofReal (ζ x) ∂Q)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    Q A = ∫⁻ x in A, ENNReal.ofReal ((ζ x)⁻¹) ∂R := by
  let Qt : @Measure Ω m := @Measure.trim Ω m m₀ Q hm
  let Rt : @Measure Ω m := @Measure.trim Ω m m₀ R hm
  have hden : Rt = Qt.withDensity (fun x ↦ ENNReal.ofReal (ζ x)) := by
    refine @Measure.ext Ω m Rt _ fun B hB ↦ ?_
    rw [show Rt B = R B from trim_measurableSet_eq hm hB, hR B hB,
      withDensity_apply _ hB, setLIntegral_trim hm hζ.ennreal_ofReal hB]
  have hzero : ∀ᵐ x ∂Qt, ENNReal.ofReal (ζ x) ≠ 0 :=
    ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.2 (hζpos x)).ne'
  have htop : ∀ᵐ x ∂Qt, ENNReal.ofReal (ζ x) ≠ ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top
  have hinv := withDensity_inv_same hζ.ennreal_ofReal hzero htop
  calc
    Q A = Qt A := (trim_measurableSet_eq hm hA).symm
    _ = ((Qt.withDensity fun x ↦ ENNReal.ofReal (ζ x)).withDensity
        fun x ↦ (ENNReal.ofReal (ζ x))⁻¹) A := by rw [hinv]
    _ = (Rt.withDensity fun x ↦ (ENNReal.ofReal (ζ x))⁻¹) A := by rw [← hden]
    _ = ∫⁻ x in A, (ENNReal.ofReal (ζ x))⁻¹ ∂Rt := withDensity_apply _ hA
    _ = ∫⁻ x in A, (ENNReal.ofReal (ζ x))⁻¹ ∂R := by
      rw [show Rt = @Measure.trim Ω m m₀ R hm from rfl]
      exact setLIntegral_trim hm hζ.ennreal_ofReal.inv hA
    _ = ∫⁻ x in A, ENNReal.ofReal ((ζ x)⁻¹) ∂R := by
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      change (ENNReal.ofReal (ζ x))⁻¹ = ENNReal.ofReal ((ζ x)⁻¹)
      rw [ENNReal.ofReal_inv_of_pos (hζpos x)]

/-- Equality of finite measures on all past events implies equality on all continuous-path events.
-/
theorem measure_eq_of_evalFiltration {d : ℕ} {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    [IsFiniteMeasure Q] [IsFiniteMeasure R]
    (h : ∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin d → ℝ)),
      MeasurableSet[evalFiltration (Fin d → ℝ) t] A → Q A = R A) : Q = R := by
  refine ext_of_generate_finite (⋃ t, {A | MeasurableSet[evalFiltration (Fin d → ℝ) t] A}) ?_ ?_ ?_ ?_
  · calc
      _ = ⨆ t, evalFiltration (Fin d → ℝ) t := by
        refine ContinuousMap.measurableSpace_eq_iSup_comap_eval.trans ?_
        apply le_antisymm
        · exact iSup_le fun t ↦ (le_iSup₂ (f := fun s (_ : s ≤ t) ↦
            MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance) t le_rfl).trans
            (le_iSup (fun t ↦ evalFiltration (Fin d → ℝ) t) t)
        · refine iSup_le fun t ↦ ?_
          change (⨆ s ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance) ≤ _
          exact iSup₂_le fun s _ ↦ le_iSup (fun s ↦
            MeasurableSpace.comap (fun x : C(ℝ≥0, Fin d → ℝ) ↦ x s) inferInstance) s
      _ = _ := (MeasurableSpace.generateFrom_iUnion_measurableSet
        (evalFiltration (Fin d → ℝ))).symm
  · exact isPiSystem_iUnion_of_monotone _
      (fun t ↦ @MeasurableSpace.isPiSystem_measurableSet _ (evalFiltration (Fin d → ℝ) t))
      (fun s t hst ↦ (evalFiltration (Fin d → ℝ)).mono hst)
  · intro A hA
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hA
    exact h t A ht
  · exact h 0 Set.univ MeasurableSet.univ

private lemma measure_eq_of_same_local_density {d : ℕ}
    {Q₁ Q₂ R : Measure C(ℝ≥0, Fin d → ℝ)} [IsFiniteMeasure Q₁] [IsFiniteMeasure Q₂]
    {ζ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ}
    (hζ : ∀ t : ℝ≥0, Measurable[evalFiltration (Fin d → ℝ) t] (ζ t)) (hζpos : ∀ t x, 0 < ζ t x)
    (h₁ : ∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin d → ℝ)),
      MeasurableSet[evalFiltration (Fin d → ℝ) t] A →
        R A = ∫⁻ x in A, ENNReal.ofReal (ζ t x) ∂Q₁)
    (h₂ : ∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin d → ℝ)),
      MeasurableSet[evalFiltration (Fin d → ℝ) t] A →
        R A = ∫⁻ x in A, ENNReal.ofReal (ζ t x) ∂Q₂) : Q₁ = Q₂ := by
  refine measure_eq_of_evalFiltration fun t A hA ↦ ?_
  calc
    Q₁ A = ∫⁻ x in A, ENNReal.ofReal ((ζ t x)⁻¹) ∂R :=
      measure_eq_lintegral_inv_of_lintegral_ofReal (m := evalFiltration (Fin d → ℝ) t)
        ((evalFiltration (Fin d → ℝ)).le t) (hζ t) (hζpos t) (h₁ t) A hA
    _ = Q₂ A := (measure_eq_lintegral_inv_of_lintegral_ofReal (m := evalFiltration (Fin d → ℝ) t)
      ((evalFiltration (Fin d → ℝ)).le t) (hζ t) (hζpos t) (h₂ t) A hA).symm

/-- The equally weighted average of two local-martingale-problem laws is a law for the same problem.
-/
theorem isLocalMartingaleProblemLaw_average {d : ℕ}
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a) (hb : IsProgressiveFunctional b)
    {Q R : Measure C(ℝ≥0, Fin d → ℝ)}
    (hQ : IsLocalMartingaleProblemLaw a b Q) (hR : IsLocalMartingaleProblemLaw a b R) :
    IsLocalMartingaleProblemLaw a b ((2 : ℝ≥0∞)⁻¹ • Q + (2 : ℝ≥0∞)⁻¹ • R) := by
  let instQ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let instR : IsProbabilityMeasure R := hR.isProbabilityMeasure
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hctop : (2 : ℝ≥0∞)⁻¹ ≠ ∞ := by finiteness
  let instFiniteQ : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Q) :=
    ⟨ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)⟩
  let instFiniteR : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • R) :=
    ⟨ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)⟩
  let instAverage : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Q + (2 : ℝ≥0∞)⁻¹ • R) :=
    ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  refine (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).2 ⟨fun n ↦ ?_, ?_⟩
  · rw [ae_add_measure_iff]
    exact ⟨(Measure.ae_ennreal_smul_measure_iff hc).2
        (((isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hQ).1 n),
      (Measure.ae_ennreal_smul_measure_iff hc).2
        (((isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hR).1 n)⟩
  · intro f hf n
    exact martingale_add_measure
      (martingale_smul_measure hc hctop
        (((isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hQ).2 f hf n))
      (martingale_smul_measure hc hctop
        (((isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hR).2 f hf n))

/-! ### The equation stopped at a fixed time -/

section Stopped

/-- The functional `1_{[0, T]} g` is progressive. -/
theorem isProgressiveFunctional_cutoff {d : ℕ} {F : Type*} [TopologicalSpace F] [Zero F] {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → F}
    (hg : IsProgressiveFunctional g) (T : ℝ≥0) : IsProgressiveFunctional fun t x ↦ if t ≤ T then g t x else 0 := by
  intro t
  have hset0 : MeasurableSet {s : Set.Iic t | (s : ℝ≥0) ≤ T} := measurableSet_le measurable_subtype_coe measurable_const
  have hset : MeasurableSet[@MeasurableSpace.prod (Set.Iic t) C(ℝ≥0, Fin d → ℝ) _ (evalFiltration (Fin d → ℝ) t)]
      ({s : Set.Iic t | (s : ℝ≥0) ≤ T} ×ˢ (Set.univ : Set C(ℝ≥0, Fin d → ℝ))) := hset0.prod MeasurableSet.univ
  have hi := (hg t).indicator hset
  convert hi using 1
  ext ⟨s, x⟩
  by_cases h : (s : ℝ≥0) ≤ T <;> simp [Set.indicator, h]

private lemma cutoff_stoppedPath {d : ℕ} {F : Type*} [TopologicalSpace F] [T2Space F] [Zero F] {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → F}
    (hg : IsProgressiveFunctional g) (T t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) :
    (if t ≤ T then g t (stoppedPath T x) else 0) = if t ≤ T then g t x else 0 := by
  split_ifs with h
  · exact eq_of_isProgressiveFunctional hg fun s hs ↦ by rw [stoppedPath_apply, min_eq_left (hs.trans h)]
  · rfl

private lemma setIntegral_cutoff (g : ℝ≥0 → ℝ) (T t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, (if s ≤ T then g s else 0) ∂lebesgueNNReal = ∫ s in Set.Ioc 0 (min t T), g s ∂lebesgueNNReal := by
  have hind : (fun s ↦ if s ≤ T then g s else 0) = (Set.Iic T).indicator g := by
    funext s
    by_cases h : s ≤ T <;> simp [Set.indicator, h]
  rw [hind, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

/-- If `(X, B)` solves the equation `(σ, b)`, then `(X^T, B)` solves the equation
`(1_{[0, T]} σ, 1_{[0, T]} b)`, where `X^T` is `X` stopped at the fixed time `T`. -/
theorem isSDESolution_stoppedPath {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X) (T : ℝ≥0) :
    IsSDESolution (fun t x ↦ if t ≤ T then σ t x else 0) (fun t x ↦ if t ≤ T then b t x else 0) 𝓕 P B fun ω ↦ stoppedPath T (X ω) := by
  obtain ⟨hRC, h𝓕, hB, hXa, hfin, J, hJ, heq⟩ := (isSDESolution_iff hσ hb).1 hX
  refine (isSDESolution_iff (isProgressiveFunctional_cutoff hσ T) (isProgressiveFunctional_cutoff hb T)).2
    ⟨hRC, h𝓕, hB, fun t ↦ (hXa (min t T)).mono (𝓕.mono (min_le_left t T)) le_rfl, ?_, fun i j t ω ↦ J i j (min t T) ω, fun i j ↦ ?_, ?_⟩
  · filter_upwards [hfin] with ω hω t
    refine (lintegral_mono fun s ↦ ?_).trans_lt (hω t)
    simp only [cutoff_stoppedPath hσ, cutoff_stoppedPath hb]
    split_ifs with h
    · exact le_rfl
    · simp
  · have h := isStochasticIntegral_indicator_const h𝓕 (hJ i j) T
    convert h using 1
    funext t ω
    simp only [cutoff_stoppedPath hσ]
    split_ifs <;> rfl
  · filter_upwards [heq] with ω hω t i
    have h1 : ∫ s in Set.Ioc 0 t, (if s ≤ T then b s (stoppedPath T (X ω)) else 0) i ∂lebesgueNNReal =
        ∫ s in Set.Ioc 0 (min t T), b s (X ω) i ∂lebesgueNNReal := by
      rw [← setIntegral_cutoff]
      simp only [cutoff_stoppedPath hb]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      change (if s ≤ T then b s (X ω) else 0) i = if s ≤ T then b s (X ω) i else 0
      split_ifs <;> rfl
    rw [h1, stoppedPath_apply, stoppedPath_apply, min_eq_left (zero_le : 0 ≤ T)]
    exact hω (min t T) i

end Stopped

/-! ### The logarithm of the density as a function of the path -/

section PathFunctional

/-- Truncation of a vector, with a factor `κ`. -/
private noncomputable def truncatedVector {d : ℕ} (κ : ℝ) (n : ℕ) (v : Fin d → ℝ) : Fin d → ℝ :=
  open scoped Classical in if ∀ i, |v i| ≤ n then κ • v else 0

private lemma measurable_truncatedVector {d : ℕ} (κ : ℝ) (n : ℕ) : Measurable (truncatedVector κ n : (Fin d → ℝ) → Fin d → ℝ) := by
  classical
  refine Measurable.ite ?_ (measurable_id.const_smul κ) measurable_const
  have h : {v : Fin d → ℝ | ∀ i, |v i| ≤ n} = ⋂ i, {v : Fin d → ℝ | |v i| ≤ (n : ℝ)} := by
    ext v
    simp
  rw [h]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const

private lemma abs_truncatedVector_le {d : ℕ} (κ : ℝ) (n : ℕ) (v : Fin d → ℝ) (i : Fin d) : |truncatedVector κ n v i| ≤ |κ| * n := by
  classical
  unfold truncatedVector
  split_ifs with h
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg κ)
  · simpa using mul_nonneg (abs_nonneg κ) n.cast_nonneg

private lemma sum_truncatedVector_mul {d r : ℕ} (κ : ℝ) (n : ℕ) (v : Fin d → ℝ) (M : Matrix (Fin d) (Fin r) ℝ) (j : Fin r) :
    ∑ i, truncatedVector κ n v i * M i j = open scoped Classical in if ∀ i, |v i| ≤ n then κ * M.transpose.mulVec v j else 0 := by
  classical
  unfold truncatedVector
  split_ifs with h
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp

/-- Step for [kallenberg2021], proof of Proposition 32.12: let `(X, B)` solve the equation `(σ, b)`,
and let `c = σ' h` be bounded, with `h` progressive and not necessarily bounded. Then
`∑_j ∫_0^T c_j(s, X) dB^j` is almost surely a function of `X`, measurable for the σ-field at `T` of
the evaluations. -/
theorem exists_measurable_functional_sum_integral {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hh : IsProgressiveFunctional h) (hbdd : ∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : IsSDESolution σ b 𝓕 P B X)
    {J : Fin r → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ j, IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun t ω ↦ (σ t (X ω)).transpose.mulVec (h t (X ω)) j) (J j)) (T : ℝ≥0) :
    ∃ ψ : C(ℝ≥0, Fin d → ℝ) → ℝ, Measurable[evalFiltration (Fin d → ℝ) T] ψ ∧ ∀ᵐ ω ∂P, ∑ j, J j T ω = ψ (X ω) := by
  classical
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 1
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_right _ _)
  let c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ := fun t x ↦ (σ t x).transpose.mulVec (h t x)
  have hc : IsProgressiveFunctional c := isProgressiveFunctional_transpose_mulVec hσ hh
  have hcb (t x j) : |K'⁻¹ * c t x j| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hK'), inv_mul_le_iff₀ hK', mul_one]
    exact (hK t x j).trans (le_max_left _ _)
  have hsum (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) (j : Fin r) :
      ∑ i, truncatedVector K'⁻¹ n (h t x) i * (if t ≤ T then σ t x else 0) i j =
        if t ≤ T then if ∀ i, |h t x i| ≤ n then K'⁻¹ * c t x j else 0 else 0 := by
    by_cases h1 : t ≤ T
    · simp only [h1, ite_true]
      exact sum_truncatedVector_mul _ _ _ _ _
    · simp [h1]
  obtain ⟨H, hHm, hH⟩ := exists_measurable_functional_of_tendsto.{u} (isProgressiveFunctional_cutoff hσ T) (isProgressiveFunctional_cutoff hb T)
    (f := fun n t x ↦ truncatedVector K'⁻¹ n (h t x)) (C := fun n ↦ |K'⁻¹| * n)
    (R := fun t x j ↦ if t ≤ T then K'⁻¹ * c t x j else 0)
    (fun n t ↦ ((measurable_truncatedVector K'⁻¹ n).comp (hh t).measurable).stronglyMeasurable)
    (fun n t x i ↦ abs_truncatedVector_le _ _ _ _)
    (fun n t x j ↦ by
      rw [hsum]
      split_ifs
      · exact hcb t x j
      · simp
      · simp)
    (fun t x j ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (∑ i, |h t x i|)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 (i : Fin d) : |h t x i| ≤ n := (Finset.single_le_sum (f := fun i ↦ |h t x i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (hN.trans (by exact_mod_cast hn))
      rw [hsum, ite_eq_left h1])
  have hXT := isSDESolution_stoppedPath hσ hb hX T
  obtain ⟨hRC, h𝓕, -, hXa, -⟩ := (isSDESolution_iff (isProgressiveFunctional_cutoff hσ T) (isProgressiveFunctional_cutoff hb T)).1 hXT
  have hXm : Measurable fun ω ↦ stoppedPath T (X ω) := measurable_of_adapted_eval hXa
  let μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := ⟨P.map fun ω ↦ stoppedPath T (X ω),
    (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance⟩
  have hint (j : Fin r) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j)
      (fun t ω ↦ if t ≤ T then K'⁻¹ * c t (stoppedPath T (X ω)) j else 0) fun t ω ↦ K'⁻¹ * J j (min t T) ω := by
    have h1 := isStochasticIntegral_indicator_const h𝓕 (hJ j) T
    have h2 := Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 h1 h1 K'⁻¹ 0
    convert h2 using 1
    · funext t ω
      by_cases ht : t ≤ T
      · have h3 : c t (stoppedPath T (X ω)) = c t (X ω) :=
          eq_of_isProgressiveFunctional hc fun s hs ↦ by rw [stoppedPath_apply, min_eq_left (hs.trans ht)]
        simp only [ht, ite_true, h3, zero_mul, add_zero]
        rfl
      · simp only [ht, ite_false, mul_zero, add_zero]
    · funext t ω
      simp
  refine ⟨fun x ↦ K' * H (μ, stoppedPath T x) T, ?_, ?_⟩
  · have h1 : Measurable fun x : C(ℝ≥0, Fin d → ℝ) ↦ K' * H (μ, x) T :=
      ((measurable_eval T).comp (hHm.comp (measurable_const.prodMk measurable_id))).const_mul K'
    exact h1.comp (measurable_stoppedPath T)
  · filter_upwards [hH Ω m P 𝓕 B (fun ω ↦ stoppedPath T (X ω)) μ _ inferInstance hXT rfl hint] with ω hω
    rw [← hω T, min_self, ← Finset.mul_sum, mul_inv_cancel_left₀ hK'.ne']

end PathFunctional

/-! ### Paths with a constant flag -/

section Flag

variable {d r : ℕ}

/-- The path `(x, u)` in `ℝ^{d + 1}`, with the constant last coordinate `u`. -/
def flagPath (u : ℝ) (x : C(ℝ≥0, Fin d → ℝ)) : C(ℝ≥0, Fin (d + 1) → ℝ) := joinPath (x, ContinuousMap.const _ (WithLp.toLp 2 fun _ ↦ u))

private lemma flagPath_castAdd (u : ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) (i : Fin d) : flagPath u x t (Fin.castAdd 1 i) = x t i :=
  joinPath_castAdd _ t i

private lemma flagPath_natAdd (u : ℝ) (x : C(ℝ≥0, Fin d → ℝ)) (t : ℝ≥0) (k : Fin 1) : flagPath u x t (Fin.natAdd d k) = u :=
  joinPath_natAdd _ t k

private lemma leftPath_flagPath (u : ℝ) (x : C(ℝ≥0, Fin d → ℝ)) : leftPath (flagPath u x) = x := leftPath_joinPath _

private lemma measurable_flagPath (u : ℝ) : Measurable (flagPath u : C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, Fin (d + 1) → ℝ)) :=
  measurable_joinPath.comp (measurable_id.prodMk measurable_const)

private lemma adapted_leftPath : Adapted (evalFiltration (Fin (d + 1) → ℝ)) fun t (z : C(ℝ≥0, Fin (d + 1) → ℝ)) ↦ leftPath z t := fun t ↦
  measurable_pi_of_measurable_apply fun i ↦ (measurable_pi_apply (Fin.castAdd 1 i)).comp (measurable_eval_evalFiltration t)

private lemma measurable_leftPath : Measurable (leftPath : C(ℝ≥0, Fin (d + 1) → ℝ) → C(ℝ≥0, Fin d → ℝ)) :=
  measurable_of_adapted_eval adapted_leftPath

/-- The coefficient `σ` for the paths with a flag, with a last row equal to `0`. -/
def flagMatrix (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ)) :
    Matrix (Fin (d + 1)) (Fin r) ℝ :=
  fun i j ↦ (Fin.append (fun i ↦ σ t (leftPath z) i j) 0 : Fin (d + 1) → ℝ) i

/-- The coefficient `b` for the paths with a flag, with a last coordinate equal to `0`. -/
def flagVector (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ)) : Fin (d + 1) → ℝ :=
  Fin.append (b t (leftPath z)) 0

private lemma flagMatrix_castAdd (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ))
    (i : Fin d) (j : Fin r) : flagMatrix σ t z (Fin.castAdd 1 i) j = σ t (leftPath z) i j := Fin.append_left _ _ i

private lemma flagMatrix_natAdd (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ))
    (k : Fin 1) (j : Fin r) : flagMatrix σ t z (Fin.natAdd d k) j = 0 := Fin.append_right _ _ k

private lemma flagVector_castAdd (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ)) (i : Fin d) :
    flagVector b t z (Fin.castAdd 1 i) = b t (leftPath z) i := Fin.append_left _ _ i

private lemma flagVector_natAdd (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (t : ℝ≥0) (z : C(ℝ≥0, Fin (d + 1) → ℝ)) (k : Fin 1) :
    flagVector b t z (Fin.natAdd d k) = 0 := Fin.append_right _ _ k

private lemma isProgressiveFunctional_flagMatrix {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} (hσ : IsProgressiveFunctional σ) :
    IsProgressiveFunctional (flagMatrix σ) := by
  refine (isProgressiveFunctional_leftPath (r := 1) hσ).apply
    (f := fun M : Matrix (Fin d) (Fin r) ℝ ↦ (fun i j ↦ (Fin.append (fun i ↦ M i j) 0 : Fin (d + 1) → ℝ) i : Matrix (Fin (d + 1)) (Fin r) ℝ))
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · simpa only [Fin.append_left, id] using continuous_id.matrix_elem i j
  · simpa only [Fin.append_right] using continuous_const

private lemma isProgressiveFunctional_flagVector {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hb : IsProgressiveFunctional b) :
    IsProgressiveFunctional (flagVector b) := by
  refine (isProgressiveFunctional_leftPath (r := 1) hb).apply (f := fun v : Fin d → ℝ ↦ (Fin.append v 0 : Fin (d + 1) → ℝ))
    (continuous_pi fun i ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · simpa only [Fin.append_left] using continuous_apply i
  · simpa only [Fin.append_right] using continuous_const

private lemma sum_flag (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ) (s : ℝ≥0)
    (z : C(ℝ≥0, Fin (d + 1) → ℝ)) : ∑ i, ∑ j, ‖flagMatrix σ s z i j‖ₑ ^ 2 + ∑ i, ‖flagVector b s z i‖ₑ =
      ∑ i, ∑ j, ‖σ s (leftPath z) i j‖ₑ ^ 2 + ∑ i, ‖b s (leftPath z) i‖ₑ := by
  simp [Fin.sum_univ_add, flagMatrix_castAdd, flagMatrix_natAdd, flagVector_castAdd, flagVector_natAdd, -Fin.natAdd_eq_addNat,
    -Finset.univ_unique]

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}

/-- A solution of the equation with a flag gives a solution of the equation `(σ, b)`, without the
flag. -/
theorem isSDESolution_leftPath (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {Z : Ω → C(ℝ≥0, Fin (d + 1) → ℝ)}
    (hZ : IsSDESolution (flagMatrix σ) (flagVector b) 𝓕 P B Z) : IsSDESolution σ b 𝓕 P B fun ω ↦ leftPath (Z ω) := by
  obtain ⟨hRC, h𝓕, hB, hZa, hfin, J, hJ, heq⟩ :=
    (isSDESolution_iff (isProgressiveFunctional_flagMatrix hσ) (isProgressiveFunctional_flagVector hb)).1 hZ
  refine (isSDESolution_iff hσ hb).2 ⟨hRC, h𝓕, hB, fun t ↦ measurable_pi_of_measurable_apply fun i ↦ (measurable_pi_apply (Fin.castAdd 1 i)).comp (hZa t),
    ?_, fun i j ↦ J (Fin.castAdd 1 i) j, fun i j ↦ ?_, ?_⟩
  · simpa only [sum_flag] using hfin
  · simpa only [flagMatrix_castAdd] using hJ (Fin.castAdd 1 i) j
  · filter_upwards [heq] with ω hω t i
    have h := hω t (Fin.castAdd 1 i)
    simp only [flagVector_castAdd] at h
    exact h

/-- A solution of the equation `(σ, b)`, with a constant flag, solves the equation with a flag. -/
theorem isSDESolution_flagPath (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) (u : ℝ) : IsSDESolution (flagMatrix σ) (flagVector b) 𝓕 P B fun ω ↦ flagPath u (X ω) := by
  obtain ⟨hRC, h𝓕, hB, hXa, hfin, J, hJ, heq⟩ := (isSDESolution_iff hσ hb).1 hX
  have hBc := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB).1
  have hzero (j : Fin r) : IsStochasticIntegral 𝓕 P (fun t ω ↦ B ω t j) (fun _ _ ↦ (0 : ℝ)) fun _ _ ↦ 0 := by
    obtain ⟨I, hI, -⟩ := Kallenberg.exists_isStochasticIntegral h𝓕 (hBc j) (Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕
      (hBc j) (isStronglyProgressive_const 𝓕 (0 : ℝ)) (.of_forall fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩))
    simpa using Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_linear_integrand h𝓕 hI hI 0 0
  let J' : Fin (d + 1) → Fin r → ℝ≥0 → Ω → ℝ := Fin.append J fun _ _ _ _ ↦ 0
  have hJ1 (i : Fin d) : J' (Fin.castAdd 1 i) = J i := Fin.append_left _ _ i
  have hJ2 (k : Fin 1) : J' (Fin.natAdd d k) = fun _ _ _ ↦ 0 := Fin.append_right _ _ k
  refine (isSDESolution_iff (isProgressiveFunctional_flagMatrix hσ) (isProgressiveFunctional_flagVector hb)).2 ⟨hRC, h𝓕, hB,
    fun t ↦ measurable_pi_of_measurable_apply fun i ↦ ?_, ?_, J', fun i j ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [flagPath_castAdd]
      exact (measurable_pi_apply i).comp (hXa t)
    · simp only [flagPath_natAdd]
      exact measurable_const
  · simpa only [sum_flag, leftPath_flagPath] using hfin
  · refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simpa only [flagMatrix_castAdd, leftPath_flagPath, hJ1] using hJ i j
    · simpa only [flagMatrix_natAdd, hJ2] using hzero j
  · filter_upwards [heq] with ω hω t i
    refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
    · simp only [flagPath_castAdd, flagVector_castAdd, leftPath_flagPath, hJ1]
      exact hω t i
    · simp only [flagPath_natAdd, flagVector_natAdd, hJ2, Finset.sum_const_zero, integral_zero, add_zero]

end Flag

/-! ### Conditioning on an initial event -/

section Conditioning

private lemma martingale_restrict {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ℝ≥0 m}
    {f : ℝ≥0 → Ω → ℝ} (hf : Martingale f 𝓕 μ) {F : Set Ω} (hF : MeasurableSet[𝓕 0] F) : Martingale f 𝓕 (μ.restrict F) := by
  refine ⟨hf.stronglyAdapted, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hf.integrable t).restrict
    (fun A _ _ ↦ (hf.integrable s).restrict.integrableOn) ?_ (hf.stronglyMeasurable s).aestronglyMeasurable).symm
  intro A hA _
  have hAF : MeasurableSet[𝓕 s] (A ∩ F) := hA.inter (𝓕.mono zero_le F hF)
  rw [Measure.restrict_restrict (𝓕.le s A hA)]
  exact hf.setIntegral_eq hst hAF

/-- A solution of the local martingale problem, conditioned on an event of the σ-field at time `0`,
solves the same problem. -/
theorem isLocalMartingaleProblemLaw_cond {d : ℕ} {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} (hQ : IsLocalMartingaleProblemLaw a b Q)
    {F : Set C(ℝ≥0, Fin d → ℝ)} (hF : MeasurableSet[evalFiltration (Fin d → ℝ) 0] F) (hF0 : Q F ≠ 0) :
    IsLocalMartingaleProblemLaw a b ((Q F)⁻¹ • Q.restrict F) := by
  have ha := hQ.isLocalMartingaleProblemSolution.isProgressiveFunctional_a
  have hb := hQ.isLocalMartingaleProblemSolution.isProgressiveFunctional_b
  let instQ : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let instCond : IsProbabilityMeasure ((Q F)⁻¹ • Q.restrict F) :=
    ⟨by simp [ENNReal.inv_mul_cancel hF0 (measure_ne_top Q F)]⟩
  have hc : (Q F)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top Q F)
  have hctop : (Q F)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hF0
  obtain ⟨h1, h2⟩ := (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).1 hQ
  exact (isLocalMartingaleProblemLaw_iff_forall_martingale ha hb).2
    ⟨fun n ↦ (Measure.ae_ennreal_smul_measure_iff hc).2 (ae_restrict_of_ae (h1 n)),
      fun f hf n ↦ martingale_smul_measure hc hctop (martingale_restrict (h2 f hf n) hF)⟩

end Conditioning

/-! ### The change of the drift and uniqueness in law -/

section Uniqueness

variable {d r : ℕ}

private lemma flagVector_add_mulVec (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ) (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ) :
    (fun t z ↦ flagVector b t z + (flagMatrix σ t z).mulVec (c t (leftPath z))) =
      flagVector fun t x ↦ b t x + (σ t x).mulVec (c t x) := by
  funext t z i
  refine Fin.addCases (fun i ↦ ?_) (fun k ↦ ?_) i
  · simp only [Pi.add_apply, flagVector_castAdd, Matrix.mulVec, dotProduct, flagMatrix_castAdd]
  · simp only [Pi.add_apply, flagVector_natAdd, Matrix.mulVec, dotProduct, flagMatrix_natAdd, zero_mul, Finset.sum_const_zero, add_zero]

private lemma measurableSet_flag (u : ℝ) : MeasurableSet {v : Fin (d + 1) → ℝ | v (Fin.natAdd d (0 : Fin 1)) = u} := by
  have h : Measurable fun v : Fin (d + 1) → ℝ ↦ v (Fin.natAdd d (0 : Fin 1)) := measurable_pi_apply _
  exact h (measurableSet_singleton u)

/-- The average of the laws of the paths with the flags `u ≠ v`, restricted to the flag `u`. -/
private lemma map_leftPath_restrict_average {Q Q' : Measure C(ℝ≥0, Fin d → ℝ)} {u v : ℝ} (huv : v ≠ u) :
    (((2 : ℝ≥0∞)⁻¹ • Q.map (flagPath u) + (2 : ℝ≥0∞)⁻¹ • Q'.map (flagPath v)).restrict
      {z | z 0 (Fin.natAdd d (0 : Fin 1)) = u}).map leftPath = (2 : ℝ≥0∞)⁻¹ • Q := by
  have hF : MeasurableSet {z : C(ℝ≥0, Fin (d + 1) → ℝ) | z 0 (Fin.natAdd d (0 : Fin 1)) = u} :=
    measurable_eval 0 (measurableSet_flag u)
  refine Measure.ext fun A hA ↦ ?_
  have hA' := measurable_leftPath hA
  have h1 : flagPath u ⁻¹' (leftPath ⁻¹' A ∩ {z | z 0 (Fin.natAdd d (0 : Fin 1)) = u}) = A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, leftPath_flagPath, flagPath_natAdd, and_true]
  have h2 : flagPath v ⁻¹' (leftPath ⁻¹' A ∩ {z | z 0 (Fin.natAdd d (0 : Fin 1)) = u}) = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, flagPath_natAdd, huv, and_false, Set.mem_empty_iff_false]
  rw [Measure.map_apply measurable_leftPath hA, Measure.restrict_apply hA', Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (measurable_flagPath u) (hA'.inter hF), Measure.map_apply (measurable_flagPath v) (hA'.inter hF), h1, h2,
    measure_empty, smul_zero, add_zero, Measure.smul_apply]

/-- One of the two laws of the flagged problem. The law `R'` is that of the flagged solution, `Q'`
is its transformed law, with the density `ζ_t` at the time `t`, and `Q` is the law of the path given
the event `F`. -/
private lemma exists_law_of_flag {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {β : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hβ : IsProgressiveFunctional β) {R' Q' : Measure C(ℝ≥0, Fin (d + 1) → ℝ)}
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q] {F : Set C(ℝ≥0, Fin (d + 1) → ℝ)}
    {S : Set (Fin (d + 1) → ℝ)} (hS : MeasurableSet S) (hFS : F = {z | z 0 ∈ S}) (hR : (R'.restrict F).map leftPath = (2 : ℝ≥0∞)⁻¹ • Q)
    (hQ' : IsLocalMartingaleProblemLaw (fun t z ↦ flagMatrix σ t z * (flagMatrix σ t z).transpose) (flagVector β) Q')
    (h0 : Q'.map (fun z ↦ z 0) = R'.map fun z ↦ z 0) {ζ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ}
    (hζ : ∀ t : ℝ≥0, Measurable[evalFiltration (Fin d → ℝ) t] (ζ t))
    (hden : ∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin (d + 1) → ℝ)), MeasurableSet[evalFiltration (Fin (d + 1) → ℝ) t] A →
      Q' A = ∫⁻ z in A, ENNReal.ofReal (ζ t (leftPath z)) ∂R') :
    ∃ Q₁ : Measure C(ℝ≥0, Fin d → ℝ), IsWeakSolutionLaw σ β Q₁ ∧ Q₁.map (fun x ↦ x 0) = Q.map (fun x ↦ x 0) ∧
      ∀ (t : ℝ≥0) (A : Set C(ℝ≥0, Fin d → ℝ)), MeasurableSet[evalFiltration (Fin d → ℝ) t] A →
        Q₁ A = ∫⁻ x in A, ENNReal.ofReal (ζ t x) ∂Q := by
  have hF0 : MeasurableSet[evalFiltration (Fin (d + 1) → ℝ) 0] F := by
    rw [hFS]
    exact measurable_eval_evalFiltration 0 hS
  have hF : MeasurableSet F := (evalFiltration _).le 0 F hF0
  have hinit (V : Set (Fin (d + 1) → ℝ)) (hV : MeasurableSet V) : Q' {z | z 0 ∈ V} = R' {z | z 0 ∈ V} := by
    have h : Q'.map (fun z ↦ z 0) V = R'.map (fun z ↦ z 0) V := by rw [h0]
    rw [Measure.map_apply (measurable_eval 0) hV, Measure.map_apply (measurable_eval 0) hV] at h
    exact h
  have hhalf (A : Set C(ℝ≥0, Fin d → ℝ)) (hA : MeasurableSet A) : R' (leftPath ⁻¹' A ∩ F) = 2⁻¹ * Q A := by
    have h := congrArg (fun ν ↦ ν A) hR
    simpa only [Measure.map_apply measurable_leftPath hA, Measure.restrict_apply (measurable_leftPath hA), Measure.smul_apply, smul_eq_mul]
      using h
  have hQF : Q' F = 2⁻¹ := by
    rw [hFS, hinit S hS, ← hFS]
    simpa using hhalf Set.univ MeasurableSet.univ
  have hlaw := isLocalMartingaleProblemLaw_cond hQ' hF0 (by rw [hQF]; simp)
  rw [hQF, inv_inv] at hlaw
  obtain ⟨Ω, m, P, 𝓕, B, Z, hP, hZ, hPZ⟩ :=
    isWeakSolutionLaw_of_isLocalMartingaleProblemLaw (isProgressiveFunctional_flagMatrix hσ) (isProgressiveFunctional_flagVector hβ) hlaw
  have hZm : Measurable Z := measurable_of_adapted_eval
    ((isSDESolution_iff (isProgressiveFunctional_flagMatrix hσ) (isProgressiveFunctional_flagVector hβ)).1 hZ).2.2.2.1
  have hval (A : Set C(ℝ≥0, Fin d → ℝ)) (hA : MeasurableSet A) : ((2 : ℝ≥0∞) • Q'.restrict F).map leftPath A = 2 * Q' (leftPath ⁻¹' A ∩ F) := by
    rw [Measure.map_apply measurable_leftPath hA, Measure.smul_apply, Measure.restrict_apply (measurable_leftPath hA), smul_eq_mul]
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  refine ⟨((2 : ℝ≥0∞) • Q'.restrict F).map leftPath, ⟨Ω, m, P, 𝓕, B, fun ω ↦ leftPath (Z ω), hP, isSDESolution_leftPath hσ hβ hZ, ?_⟩, ?_, ?_⟩
  · rw [← hPZ, Measure.map_map measurable_leftPath hZm]
    rfl
  · refine Measure.ext fun V hV ↦ ?_
    have hV' : MeasurableSet {x : C(ℝ≥0, Fin d → ℝ) | x 0 ∈ V} := measurable_eval 0 hV
    let W : Set (Fin (d + 1) → ℝ) := (fun v i ↦ v (Fin.castAdd 1 i)) ⁻¹' V ∩ S
    have hW : MeasurableSet W := ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply _) hV).inter hS
    have hWF : leftPath ⁻¹' {x : C(ℝ≥0, Fin d → ℝ) | x 0 ∈ V} ∩ F = {z | z 0 ∈ W} := by
      rw [hFS]
      rfl
    rw [Measure.map_apply (measurable_eval 0) hV, Measure.map_apply (measurable_eval 0) hV]
    change ((2 : ℝ≥0∞) • Q'.restrict F).map leftPath {x | x 0 ∈ V} = Q {x | x 0 ∈ V}
    rw [hval _ hV', hWF, hinit W hW, ← hWF, hhalf _ hV', ← mul_assoc, h2, one_mul]
  · intro t A hA
    have hA' : MeasurableSet A := (evalFiltration _).le t A hA
    have hζm : Measurable fun x ↦ ENNReal.ofReal (ζ t x) := ((hζ t).mono ((evalFiltration _).le t) le_rfl).ennreal_ofReal
    have hAt : MeasurableSet[evalFiltration (Fin (d + 1) → ℝ) t] (leftPath ⁻¹' A ∩ F) :=
      (measurable_evalFiltration_of_adapted adapted_leftPath t hA).inter ((evalFiltration _).mono zero_le F hF0)
    rw [hval A hA', hden t _ hAt, ← Measure.restrict_restrict (measurable_leftPath hA'), ← setLIntegral_map hA' hζm measurable_leftPath, hR,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, h2, one_mul]

private lemma uniquenessInLaw_of_add_mulVec {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hh : IsProgressiveFunctional h) (hbdd : ∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K) {μ : Measure (Fin d → ℝ)}
    (hU : UniquenessInLaw σ (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) μ) : UniquenessInLaw σ b μ := by
  rintro Q Q' hQ hQ' hQ0 hQ'0
  have hσ' := isProgressiveFunctional_flagMatrix hσ
  have hb' := isProgressiveFunctional_flagVector hb
  let c : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin r → ℝ := fun t x ↦ (σ t x).transpose.mulVec (h t x)
  have hc : IsProgressiveFunctional c := isProgressiveFunctional_transpose_mulVec hσ hh
  have hc' : IsProgressiveFunctional fun t (z : C(ℝ≥0, Fin (d + 1) → ℝ)) ↦ c t (leftPath z) := isProgressiveFunctional_leftPath hc
  -- the laws of the paths with a flag
  have hflag (Q : Measure C(ℝ≥0, Fin d → ℝ)) (hQ : IsWeakSolutionLaw σ b Q) (u : ℝ) : IsProbabilityMeasure Q ∧
      IsLocalMartingaleProblemLaw (fun t z ↦ flagMatrix σ t z * (flagMatrix σ t z).transpose) (flagVector b) (Q.map (flagPath u)) := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, hX, rfl⟩ := hQ
    have hXm : Measurable X := measurable_of_adapted_eval ((isSDESolution_iff hσ hb).1 hX).2.2.2.1
    refine ⟨(Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 hP,
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ' hb' _).1 ⟨Ω, m, P, 𝓕, B, _, hP, isSDESolution_flagPath hσ hb hX u, ?_⟩⟩
    rw [Measure.map_map (measurable_flagPath u) hXm]
    rfl
  obtain ⟨hQp, hQf⟩ := hflag Q hQ 0
  obtain ⟨hQ'p, hQ'f⟩ := hflag Q' hQ' 1
  obtain ⟨Ω, m, P, 𝓕, B, Z, hP, hZ, hPZ⟩ := isWeakSolutionLaw_of_isLocalMartingaleProblemLaw hσ' hb'
    (isLocalMartingaleProblemLaw_average (isProgressiveFunctional_mul_transpose hσ') hb' hQf hQ'f)
  have hZm : Measurable Z := measurable_of_adapted_eval ((isSDESolution_iff hσ' hb').1 hZ).2.2.2.1
  -- the change of the drift, and its density as a function of the path without the flag
  obtain ⟨⟨J, hJ⟩, hG⟩ := exists_girsanov_law hσ' hb' hc' (hbdd.imp fun K hK t z j ↦ hK t (leftPath z) j) hZ
  obtain ⟨-, S, -, hSd, hS0, hSlaw⟩ := hG J hJ _ rfl
  rw [flagVector_add_mulVec σ b c] at hSlaw
  choose ψ hψm hψ using exists_measurable_functional_sum_integral hσ hb hh hbdd (isSDESolution_leftPath hσ hb hZ) hJ
  let ζ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ := fun t x ↦
    Real.exp (ψ t x - (∫ s in Set.Ioc 0 t, ‖WithLp.toLp 2 (c s x)‖ ^ 2 ∂lebesgueNNReal) / 2)
  have hcn : IsProgressiveFunctional fun t x ↦ ‖WithLp.toLp 2 (c t x)‖ ^ 2 :=
    hc.apply (f := fun v : Fin r → ℝ ↦ ‖WithLp.toLp 2 v‖ ^ 2) ((PiLp.continuous_toLp 2 _).norm.pow 2)
  have hζm (t : ℝ≥0) : Measurable[evalFiltration (Fin d → ℝ) t] (ζ t) :=
    Real.measurable_exp.comp ((hψm t).sub (((isStronglyProgressive_integral_Ioc hcn).stronglyAdapted t).measurable.div_const 2))
  have hden (t : ℝ≥0) (A : Set C(ℝ≥0, Fin (d + 1) → ℝ)) (hA : MeasurableSet[evalFiltration (Fin (d + 1) → ℝ) t] A) :
      S A = ∫⁻ z in A, ENNReal.ofReal (ζ t (leftPath z)) ∂((2 : ℝ≥0∞)⁻¹ • Q.map (flagPath 0) + (2 : ℝ≥0∞)⁻¹ • Q'.map (flagPath 1)) := by
    have h1 : Measurable fun z : C(ℝ≥0, Fin (d + 1) → ℝ) ↦ ENNReal.ofReal (ζ t (leftPath z)) :=
      (((hζm t).mono ((evalFiltration _).le t) le_rfl).comp measurable_leftPath).ennreal_ofReal
    rw [hSd t A hA, ← hPZ, setLIntegral_map ((evalFiltration _).le t A hA) h1 hZm]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hψ t] with ω hω
    simp only [realExponential, ζ, ← hω]
  have hS0' : S.map (fun z ↦ z 0) =
      ((2 : ℝ≥0∞)⁻¹ • Q.map (flagPath 0) + (2 : ℝ≥0∞)⁻¹ • Q'.map (flagPath 1)).map fun z ↦ z 0 := by
    rw [hS0, ← hPZ, Measure.map_map (measurable_eval 0) hZm]
    rfl
  have hβ := isProgressiveFunctional_add_mulVec hσ hb hc
  have hR1 := map_leftPath_restrict_average (Q := Q) (Q' := Q') (u := 0) (v := 1) one_ne_zero
  have hR2 := map_leftPath_restrict_average (Q := Q') (Q' := Q) (u := 1) (v := 0) zero_ne_one
  rw [add_comm ((2 : ℝ≥0∞)⁻¹ • Q'.map (flagPath 1))] at hR2
  obtain ⟨S₁, h1, h10, h1d⟩ := exists_law_of_flag hσ hβ (measurableSet_flag 0) rfl hR1 hSlaw hS0' hζm hden
  obtain ⟨S₂, h2, h20, h2d⟩ := exists_law_of_flag hσ hβ (measurableSet_flag 1) rfl hR2 hSlaw hS0' hζm hden
  have h12 : S₁ = S₂ := hU S₁ S₂ h1 h2 (h10.trans hQ0) (h20.trans hQ'0)
  subst h12
  exact measure_eq_of_same_local_density hζm (fun t x ↦ Real.exp_pos _) h1d h2d

/-- [kallenberg2021], Proposition 32.12 (ii): let `σ`, `b` and `h` be progressive, such that
`c = σ' h` is bounded. For every initial law, uniqueness in law holds for the equation `(σ, b)` iff
it holds for `(σ, b + σ c)`. The function `h` need not be bounded. -/
theorem uniquenessInLaw_add_mulVec_iff {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b h : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hh : IsProgressiveFunctional h) (hbdd : ∃ K : ℝ, ∀ t x j, |(σ t x).transpose.mulVec (h t x) j| ≤ K) (μ : Measure (Fin d → ℝ)) :
    UniquenessInLaw σ b μ ↔ UniquenessInLaw σ (fun t x ↦ b t x + (σ t x).mulVec ((σ t x).transpose.mulVec (h t x))) μ :=
  uniquenessInLaw_add_mulVec_iff_of_forward hσ μ (fun _ _ hb hh hbdd hU ↦ uniquenessInLaw_of_add_mulVec hσ hb hh hbdd hU) hb hh hbdd

end Uniqueness

end Kallenberg.Internal.StochasticEquations
