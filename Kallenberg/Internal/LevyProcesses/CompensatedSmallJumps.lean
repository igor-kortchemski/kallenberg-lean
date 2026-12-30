/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure
public import Kallenberg.Internal.LevyProcesses.CompensatedJumpTightness
public import Mathlib.Probability.ConditionalExpectation

/-! # The compensated Poisson integral of the small jumps

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses

universe v

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

private lemma aemeasurable_compensatedJumpSum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    AEMeasurable (fun ω ↦ compensatedJumpSum (η ω) μ
      (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) P := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  let A := jumpShell E r t ∪ largeJumps E t
  let mm : E := ∫ p in jumpShell E r t, p.2.val ∂μ
  have hAmeas : MeasurableSet A := (measurableSet_jumpShell E r t).union (measurableSet_largeJumps E t)
  have hμA : μ A ≠ ∞ :=
    (hμ.measure_lt_top_of_isBounded (isBounded_jumpShell_union_largeJumps E hr t)).ne
  have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hInt := (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hAmeas hμA hf
    (0 : E)).1
  have hRHS : AEMeasurable (fun ω ↦ (∫ p in A, p.2.val ∂η ω) - mm) P :=
    hInt.sub_const mm
  have hae := ae_compensatedJumpSum_eq_integral_union hη hμ hr t
  have hae' : (fun ω ↦ (∫ p in A, p.2.val ∂η ω) - mm) =ᵐ[P]
      fun ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove E r) t := by
    filter_upwards [hae] with ω hω
    simpa [mm, A] using hω.symm
  exact hRHS.congr hae'

private lemma dominated_of_ge {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    {r₀ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ ≤ 1) (t : ℝ≥0) :
    ∃ Z : Ω → ℝ, AEMeasurable Z P ∧ (∀ᵐ ω ∂P, 0 ≤ Z ω) ∧
      ∀ r : ℝ, r₀ ≤ r → ∀ᵐ ω ∂P,
        ‖compensatedJumpSum (η ω) μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t‖ ≤ Z ω := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  let K : Set (ℝ≥0 × JumpVector E) := {p | p.1 ∈ Set.Ioc 0 t ∧ r₀ < ‖p.2.val‖}
  have hKmeas : MeasurableSet K := by
    have hEq : K = Set.Ioc 0 t ×ˢ {x : JumpVector E | r₀ < ‖x.val‖} := by
      ext p; simp [K]
    rw [hEq]
    refine measurableSet_Ioc.prod ?_
    have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
      continuous_norm.measurable.comp JumpVector.measurable_val
    exact measurableSet_lt measurable_const hnorm
  have hKbdd : Bornology.IsBounded K := by
    have hEq : K = Set.Ioc 0 t ×ˢ {x : JumpVector E | r₀ < ‖x.val‖} := by
      ext p; simp [K]
    rw [hEq]
    refine (Metric.isBounded_Ioc (0 : ℝ≥0) t).prod ?_
    exact (isBounded_setOf_le_norm hr₀0).subset (fun x hx ↦ by
      change r₀ ≤ ‖x.val‖
      exact le_of_lt hx)
  have hKfin : μ K ≠ ∞ := (hμ.measure_lt_top_of_isBounded hKbdd).ne
  have hf : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hIntK := (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη hKmeas hKfin hf
    (0 : E)).2.1
  let C : ℝ := ∫ p in jumpShell E r₀ t, ‖p.2.val‖ ∂μ
  have hC_nonneg : 0 ≤ C := integral_nonneg (fun p => norm_nonneg p.2.val)
  have hshell_meas : MeasurableSet (jumpShell E r₀ t) := measurableSet_jumpShell E r₀ t
  have hshell_bdd : Bornology.IsBounded (jumpShell E r₀ t) :=
    isBounded_jumpShell E hr₀0 t
  have hshell_fin : μ (jumpShell E r₀ t) ≠ ∞ :=
    (hμ.measure_lt_top_of_isBounded hshell_bdd).ne
  let _ : IsFiniteMeasure (μ.restrict (jumpShell E r₀ t)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hshell_fin⟩
  have hμ_shell_int : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val)
      (jumpShell E r₀ t) μ := by
    refine Integrable.of_bound (hf.aestronglyMeasurable (μ := μ.restrict (jumpShell E r₀ t))) 1 ?_
    filter_upwards [ae_restrict_mem hshell_meas] with p hp
    have hle : ‖p.2.val‖ ≤ 1 := hp.2.2
    exact hle
  let Z : Ω → ℝ := fun ω => (∫ p in K, ‖p.2.val‖ ∂η ω) + C
  have hnm_meas : Measurable fun p : ℝ≥0 × JumpVector E => ‖p.2.val‖ :=
    continuous_norm.measurable.comp hf
  have hInt_meas : Measurable fun ω => ∫ p in K, ‖p.2.val‖ ∂η ω :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hnm_meas hKmeas).comp
      hη.measurable
  have hZAEM : AEMeasurable Z P := (hInt_meas.add measurable_const).aemeasurable
  refine ⟨Z, hZAEM, ?_, ?_⟩
  · filter_upwards with ω
    exact add_nonneg (integral_nonneg (fun p => norm_nonneg p.2.val)) hC_nonneg
  · intro r hr
    have hrpos : 0 < r := lt_of_lt_of_le hr₀0 hr
    have hae := ae_compensatedJumpSum_eq_integral_union hη hμ hrpos t
    filter_upwards [hae, hIntK] with ω hω hIntKω
    let A := jumpShell E r t ∪ largeJumps E t
    let mm : E := ∫ p in jumpShell E r t, p.2.val ∂μ
    have hAK : A ⊆ K := by
      intro p hp
      rcases hp with hp | hp
      · exact ⟨hp.1, lt_of_le_of_lt hr hp.2.1⟩
      · exact ⟨hp.1, lt_of_le_of_lt hr₀1 hp.2⟩
    have hintK_norm : IntegrableOn (fun p : ℝ≥0 × JumpVector E => ‖p.2.val‖) K (η ω) :=
      hIntKω.norm
    have hintA_norm : IntegrableOn (fun p : ℝ≥0 × JumpVector E => ‖p.2.val‖) A (η ω) :=
      hintK_norm.mono_set hAK
    have hnormA : ‖∫ p in A, p.2.val ∂η ω‖ ≤ ∫ p in A, ‖p.2.val‖ ∂η ω :=
      norm_integral_le_integral_norm _
    have hmonoAK : ∫ p in A, ‖p.2.val‖ ∂η ω ≤ ∫ p in K, ‖p.2.val‖ ∂η ω := by
      refine setIntegral_mono_set hintK_norm (Filter.Eventually.of_forall fun p => norm_nonneg _) ?_
      exact Filter.Eventually.of_forall fun p hp => hAK hp
    have hshell_sub : jumpShell E r t ⊆ jumpShell E r₀ t := by
      intro p hp
      exact ⟨hp.1, lt_of_le_of_lt hr hp.2.1, hp.2.2⟩
    have hnormm : ‖mm‖ ≤ C := by
      calc ‖∫ p in jumpShell E r t, p.2.val ∂μ‖
          ≤ ∫ p in jumpShell E r t, ‖p.2.val‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ p in jumpShell E r₀ t, ‖p.2.val‖ ∂μ := by
          refine setIntegral_mono_set hμ_shell_int.norm
            (Filter.Eventually.of_forall fun p => norm_nonneg _) ?_
          exact Filter.Eventually.of_forall fun p hp => hshell_sub hp
        _ = C := rfl
    have hY : ‖compensatedJumpSum (η ω) μ (jumpsAbove E r) t‖ ≤ Z ω := by
      rw [hω]
      calc ‖(∫ p in A, p.2.val ∂η ω) - mm‖
          ≤ ‖∫ p in A, p.2.val ∂η ω‖ + ‖mm‖ := norm_sub_le _ _
        _ ≤ (∫ p in A, ‖p.2.val‖ ∂η ω) + C := add_le_add hnormA hnormm
        _ ≤ (∫ p in K, ‖p.2.val‖ ∂η ω) + C := by linarith [hmonoAK]
        _ = Z ω := rfl
    exact hY

private lemma symmetrizedLaw_norm_gt_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (R : ℝ) :
    symmetrizedLaw μ {x | 2 * R < ‖x‖} ≤ 2 * μ {x | R < ‖x‖} := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set E := {x | R < ‖x‖}
  let B : Set E := {x | 2 * R < ‖x‖}
  have hB : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hsub : Measurable fun p : E × E ↦ p.1 - p.2 := measurable_fst.sub measurable_snd
  unfold symmetrizedLaw
  rw [Measure.map_apply hsub hB]
  have hpre : (fun p : E × E ↦ p.1 - p.2) ⁻¹' B ⊆
      (A ×ˢ (Set.univ : Set E)) ∪ ((Set.univ : Set E) ×ˢ A) := by
    intro p hp
    have hp' : 2 * R < ‖p.1 - p.2‖ := hp
    have htri : ‖p.1 - p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := norm_sub_le _ _
    by_contra hnot
    have h1 : ¬ (R < ‖p.1‖) := fun h => hnot (Or.inl ⟨h, Set.mem_univ _⟩)
    have h2 : ¬ (R < ‖p.2‖) := fun h => hnot (Or.inr ⟨Set.mem_univ _, h⟩)
    have h1' : ‖p.1‖ ≤ R := le_of_not_gt h1
    have h2' : ‖p.2‖ ≤ R := le_of_not_gt h2
    linarith
  have hmeas1 : MeasurableSet (A ×ˢ (Set.univ : Set E)) :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.prod MeasurableSet.univ
  have hmeas2 : MeasurableSet ((Set.univ : Set E) ×ˢ A) :=
    MeasurableSet.univ.prod (isOpen_lt continuous_const continuous_norm).measurableSet
  calc (μ.prod μ) ((fun p : E × E ↦ p.1 - p.2) ⁻¹' B)
      ≤ (μ.prod μ) ((A ×ˢ (Set.univ : Set E)) ∪ ((Set.univ : Set E) ×ˢ A)) := measure_mono hpre
    _ ≤ (μ.prod μ) (A ×ˢ (Set.univ : Set E)) + (μ.prod μ) ((Set.univ : Set E) ×ˢ A) :=
        measure_union_le _ _
    _ = μ A + μ A := by
        rw [Measure.prod_prod, Measure.prod_prod]
        simp [measure_univ]
    _ = 2 * μ A := by rw [two_mul]

private lemma tendstoInMeasure_compensatedJumpSum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (hYconv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun r : ℝ ↦ ⨆ s ≤ t,
      ‖compensatedJumpSum (η ω) μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s - Y s ω‖ₑ)
      (𝓝[>] 0) (𝓝 0))
    (t : ℝ≥0) :
    Tendsto (fun r : ℝ ↦ P {ω | (1 : ℝ≥0∞) ≤
      ‖compensatedJumpSum (η ω) μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t - Y t ω‖ₑ})
      (𝓝[>] 0) (𝓝 0) := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  let E := EuclideanSpace ℝ (Fin d)
  refine Filter.tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  let v : ℕ → ℝ := fun n => if 0 < u n then u n else 1 / ((n : ℝ) + 1)
  have hu_pos : ∀ᶠ n in atTop, 0 < u n := (tendsto_nhdsWithin_iff.mp hu).2
  have heq : ∀ᶠ n in atTop, v n = u n := by
    filter_upwards [hu_pos] with n hn
    simp [v, hn]
  have heq_eq : v =ᶠ[atTop] u := heq
  have hv : Tendsto v atTop (𝓝[>] (0 : ℝ)) := hu.congr' heq_eq.symm
  have hv_pos : ∀ n, 0 < v n := by
    intro n
    by_cases h : 0 < u n
    · simp [v, h]
    · simp [v, h]
      positivity
  have hfg : ∀ᵐ ω ∂P, Tendsto
      (fun n => compensatedJumpSum (η ω) μ (jumpsAbove E (v n)) t) atTop (𝓝 (Y t ω)) := by
    filter_upwards [hYconv] with ω hω
    have hcomp := (hω t).comp hv
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun n => zero_le) ?_
    intro n
    exact le_iSup₂ (f := fun s (_ : s ≤ t) =>
      ‖compensatedJumpSum (η ω) μ (jumpsAbove E (v n)) s - Y s ω‖ₑ) t le_rfl
  have hf_ae : ∀ n, AEStronglyMeasurable
      (fun ω => compensatedJumpSum (η ω) μ (jumpsAbove E (v n)) t) P := fun n =>
    (aemeasurable_compensatedJumpSum hη hμ (hv_pos n) t).aestronglyMeasurable
  have hTIM := MeasureTheory.tendstoInMeasure_of_tendsto_ae hf_ae hfg
  have hTIM_enorm := (MeasureTheory.tendstoInMeasure_iff_enorm.mp hTIM)
    1 (by norm_num) (by simp)
  refine hTIM_enorm.congr' ?_
  filter_upwards [heq] with n hn
  dsimp only [Function.comp_apply]
  rw [hn]

/-- [kallenberg2021], Proposition 16.4, (iii) implies (i): if there is a process `Y` such that the
compensated jump sums `Y^r` converge to `Y` uniformly on compact time intervals, then for every time
`t` the laws of the symmetrizations of `Y^r_t`, `r > 0`, are tight. -/
theorem isTightMeasureSet_symmetrizedLaw_compensatedJumpSum_of_exists_cadlag_limit {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (h3 : ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ ↦ ⨆ s ≤ t,
        ‖compensatedJumpSum (η ω) μ (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s - Y s ω‖ₑ)
        (𝓝[>] 0) (𝓝 0)) :
    ∀ t : ℝ≥0, IsTightMeasureSet
      ((fun r : ℝ ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)) '' Set.Ioi 0) := by
  let _ : IsProbabilityMeasure P := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  obtain ⟨Y, hYm, _, hYconv⟩ := h3
  intro t
  let E := EuclideanSpace ℝ (Fin d)
  let ν : ℝ → Measure E := fun r =>
    symmetrizedLaw (P.map fun ω => compensatedJumpSum (η ω) μ (jumpsAbove E r) t)
  rw [isTightMeasureSet_iff_tendsto_measure_norm_gt]
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact Filter.Eventually.of_forall fun _ => le_top
  let C : ℝ≥0∞ := ε / 4
  have hCpos : 0 < C := ENNReal.div_pos hε.ne' (by norm_num)
  have hconv := tendstoInMeasure_compensatedJumpSum hη hμ hYconv t
  obtain ⟨r₀, hr₀pos, hr₀1, hhsmall⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r < r₀ →
        P {ω | (1 : ℝ≥0∞) ≤ ‖compensatedJumpSum (η ω) μ
          (jumpsAbove E r) t - Y t ω‖ₑ} ≤ C := by
    have hev := (ENNReal.tendsto_nhds_zero.mp hconv) C hCpos
    rw [eventually_nhdsWithin_iff] at hev
    have hmem : {r : ℝ | r ∈ Set.Ioi (0 : ℝ) →
        P {ω | (1 : ℝ≥0∞) ≤ ‖compensatedJumpSum (η ω) μ
          (jumpsAbove E r) t - Y t ω‖ₑ} ≤ C} ∈ 𝓝 (0 : ℝ) := hev
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨min δ 1, lt_min hδpos zero_lt_one, min_le_right _ _, ?_⟩
    intro r hr hlt
    have hrball : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.le]
      exact lt_of_lt_of_le hlt (min_le_left _ _)
    exact hball hrball hr
  obtain ⟨Z, hZAEM, hZnonneg, hZdom⟩ := dominated_of_ge hη hμ hr₀pos hr₀1 t
  have hZtail : Tendsto (fun R : ℝ => P {ω | R < ‖Z ω‖}) atTop (𝓝 0) :=
    tendsto_measure_norm_gt hZAEM
  have hYtail : Tendsto (fun R : ℝ => P {ω | R < ‖Y t ω‖}) atTop (𝓝 0) := by
    have h := tendsto_measure_norm_gt (Z := fun ω => ‖Y t ω‖) (hYm t).norm
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  obtain ⟨RZ, hRZ⟩ := Filter.eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hZtail) C hCpos)
  obtain ⟨RY, hRY⟩ := Filter.eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hYtail) C hCpos)
  refine Filter.eventually_atTop.mpr ⟨max (max (2 * RZ) (2 * (RY + 1))) 0, ?_⟩
  intro R hR
  have hRZle : RZ ≤ R / 2 := by
    have h2 : 2 * RZ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    linarith
  have hRYle : RY ≤ R / 2 - 1 := by
    have h2 : 2 * (RY + 1) ≤ R :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
    linarith
  have hZbound : P {ω | R / 2 < ‖Z ω‖} ≤ C := hRZ (R / 2) hRZle
  have hYbound : P {ω | R / 2 - 1 < ‖Y t ω‖} ≤ C := hRY (R / 2 - 1) hRYle
  refine iSup₂_le fun μ' hμ' => ?_
  obtain ⟨r, hr, rfl⟩ := hμ'
  have hrpos : 0 < r := hr
  let X : Ω → E := fun ω => compensatedJumpSum (η ω) μ (jumpsAbove E r) t
  have hXae : AEMeasurable X P := aemeasurable_compensatedJumpSum hη hμ hrpos t
  have hsym := symmetrizedLaw_norm_gt_le (μ := P.map X) (R / 2)
  have hmapsym : 2 * (R / 2) = R := by ring
  rw [hmapsym] at hsym
  have hmapX : (P.map X) {x : E | R / 2 < ‖x‖} = P {ω | R / 2 < ‖X ω‖} := by
    rw [Measure.map_apply_of_aemeasurable hXae]
    · rfl
    · exact (isOpen_lt continuous_const continuous_norm).measurableSet
  have hXtail :
      P {ω | R / 2 < ‖X ω‖} ≤ 2 * C := by
    by_cases hrlt : r < r₀
    · have hdiff := hhsmall r hrpos hrlt
      have hsub : {ω : Ω | R / 2 < ‖X ω‖} ⊆
          {ω | (1 : ℝ≥0∞) ≤ ‖X ω - Y t ω‖ₑ} ∪ {ω | R / 2 - 1 < ‖Y t ω‖} := by
        intro ω hω
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
        have hdiff_le : ‖X ω - Y t ω‖ < 1 := by
          have h1 : ‖X ω - Y t ω‖ₑ < 1 := lt_of_not_ge hnot.1
          rw [← ofReal_norm] at h1
          have h1' : ENNReal.ofReal ‖X ω - Y t ω‖ < ENNReal.ofReal 1 := by simpa using h1
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1'
        have hYle : ‖Y t ω‖ ≤ R / 2 - 1 := le_of_not_gt hnot.2
        have htri : ‖X ω‖ ≤ ‖X ω - Y t ω‖ + ‖Y t ω‖ := by
          calc ‖X ω‖ = ‖(X ω - Y t ω) + Y t ω‖ := by rw [sub_add_cancel]
            _ ≤ ‖X ω - Y t ω‖ + ‖Y t ω‖ := norm_add_le (X ω - Y t ω) (Y t ω)
        have hω' : R / 2 < ‖X ω‖ := hω
        linarith
      calc P {ω | R / 2 < ‖X ω‖}
          ≤ P ({ω | (1 : ℝ≥0∞) ≤ ‖X ω - Y t ω‖ₑ} ∪ {ω | R / 2 - 1 < ‖Y t ω‖}) :=
            measure_mono hsub
        _ ≤ P {ω | (1 : ℝ≥0∞) ≤ ‖X ω - Y t ω‖ₑ} + P {ω | R / 2 - 1 < ‖Y t ω‖} :=
            measure_union_le _ _
        _ ≤ C + C := add_le_add hdiff hYbound
        _ = 2 * C := by rw [two_mul]
    · have hrge : r₀ ≤ r := le_of_not_gt hrlt
      have hdom := hZdom r hrge
      have hsub : {ω : Ω | R / 2 < ‖X ω‖} ≤ᵐ[P] {ω | R / 2 < ‖Z ω‖} := by
        filter_upwards [hdom, hZnonneg] with ω hdomω hZnn
        intro hω
        have hXleZ : ‖X ω‖ ≤ Z ω := hdomω
        have hZnorm : ‖Z ω‖ = Z ω := abs_of_nonneg hZnn
        have : R / 2 < Z ω := lt_of_lt_of_le hω hXleZ
        simpa [hZnorm] using this
      calc P {ω | R / 2 < ‖X ω‖} ≤ P {ω | R / 2 < ‖Z ω‖} := measure_mono_ae hsub
        _ ≤ C := hZbound
        _ ≤ 2 * C := by rw [two_mul]; exact le_self_add
  calc ν r {x : E | R < ‖x‖}
      ≤ 2 * (P.map X) {x : E | R / 2 < ‖x‖} := hsym
    _ = 2 * P {ω | R / 2 < ‖X ω‖} := by rw [hmapX]
    _ ≤ 2 * (2 * C) := mul_le_mul_right hXtail 2
    _ = ε := by
        dsimp [C]
        rw [ENNReal.div_eq_inv_mul]
        ring_nf
        rw [mul_comm (4⁻¹) ε, mul_assoc,
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        simp

private def jumpAnnulus (E : Type*) [NormedAddCommGroup E] (r r' : ℝ) (t : ℝ≥0) :
    Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r'}

private lemma measurableSet_jumpAnnulus (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (r r' : ℝ) (t : ℝ≥0) :
    MeasurableSet (jumpAnnulus E r r' t) := by
  have hEq : jumpAnnulus E r r' t =
      Set.Ioc 0 t ×ˢ {x : JumpVector E | r < ‖x.val‖ ∧ ‖x.val‖ ≤ r'} := by
    ext p; simp [jumpAnnulus]
  rw [hEq]
  refine measurableSet_Ioc.prod ?_
  have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
    continuous_norm.measurable.comp JumpVector.measurable_val
  exact (measurableSet_lt measurable_const hnorm).inter (measurableSet_le hnorm measurable_const)

private lemma isBounded_jumpAnnulus (E : Type*) [NormedAddCommGroup E] {r r' : ℝ} (hr : 0 < r)
    (hr'1 : r' ≤ 1) (t : ℝ≥0) : Bornology.IsBounded (jumpAnnulus E r r' t) :=
  (isBounded_jumpShell E hr t).subset (fun _ hp ↦ ⟨hp.1, hp.2.1, le_trans hp.2.2 hr'1⟩)

private lemma jumpShell_sdiff_jumpShell (E : Type*) [NormedAddCommGroup E] {r r' : ℝ}
    (hr'1 : r' ≤ 1) (t : ℝ≥0) :
    jumpShell E r t \ jumpShell E r' t = jumpAnnulus E r r' t := by
  ext p
  simp only [jumpShell, jumpAnnulus, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hs, hrx, hx1⟩, hnot⟩
    refine ⟨hs, hrx, ?_⟩
    by_contra hgt
    exact hnot ⟨hs, lt_of_not_ge hgt, hx1⟩
  · rintro ⟨hs, hrx, hxr'⟩
    refine ⟨⟨hs, hrx, le_trans hxr' hr'1⟩, ?_⟩
    rintro ⟨_, hgt, _⟩
    exact not_lt_of_ge hxr' hgt

private lemma jumpShell_union_largeJumps_sdiff (E : Type*) [NormedAddCommGroup E]
    {r r' : ℝ} (hr'1 : r' ≤ 1) (t : ℝ≥0) :
    (jumpShell E r t ∪ largeJumps E t) \ (jumpShell E r' t ∪ largeJumps E t) =
      jumpAnnulus E r r' t := by
  ext p
  simp only [jumpShell, largeJumps, jumpAnnulus, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hfirst, hnot⟩
    rcases hfirst with ⟨hs, hrx, hx1⟩ | ⟨hs, hx1⟩
    · refine ⟨hs, hrx, ?_⟩
      by_contra hgt
      exact hnot (Or.inl ⟨hs, lt_of_not_ge hgt, hx1⟩)
    · exact False.elim (hnot (Or.inr ⟨hs, hx1⟩))
  · rintro ⟨hs, hrx, hxr'⟩
    refine ⟨Or.inl ⟨hs, hrx, le_trans hxr' hr'1⟩, ?_⟩
    rintro (⟨_, hgt, _⟩ | ⟨_, hgt⟩)
    · exact not_lt_of_ge hxr' hgt
    · linarith

private lemma compensatedJumpSum_sub_eq_integral_jumpAnnulus (E : Type*) [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [NormedSpace ℝ E]
    (ρ μ : Measure (ℝ≥0 × JumpVector E)) {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    (hr'1 : r' ≤ 1) (t : ℝ≥0)
    (hintρ : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (jumpShell E r t ∪ largeJumps E t) ρ)
    (hintρ' : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val)
      (jumpShell E r' t ∪ largeJumps E t) ρ)
    (hintμ : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) (jumpShell E r t) μ)
 :
    compensatedJumpSum ρ μ (jumpsAbove E r) t - compensatedJumpSum ρ μ (jumpsAbove E r') t =
      (∫ p in jumpAnnulus E r r' t, p.2.val ∂ρ) - ∫ p in jumpAnnulus E r r' t, p.2.val ∂μ := by
  have hrr'0 : 0 < r' := lt_of_lt_of_le hr hrr'
  have hU_r := compensatedJumpSum_eq_integral_union E ρ μ r t hintρ
  have hU_r' := compensatedJumpSum_eq_integral_union E ρ μ r' t hintρ'
  have hsubU : jumpShell E r' t ∪ largeJumps E t ⊆ jumpShell E r t ∪ largeJumps E t := by
    intro p hp
    rcases hp with hp | hp
    · exact Or.inl ⟨hp.1, lt_of_le_of_lt hrr' hp.2.1, hp.2.2⟩
    · exact Or.inr hp
  have hsubS : jumpShell E r' t ⊆ jumpShell E r t := by
    intro p hp
    exact ⟨hp.1, lt_of_le_of_lt hrr' hp.2.1, hp.2.2⟩
  have hmeasU' : MeasurableSet (jumpShell E r' t ∪ largeJumps E t) :=
    (measurableSet_jumpShell E r' t).union (measurableSet_largeJumps E t)
  have hmeasS' : MeasurableSet (jumpShell E r' t) := measurableSet_jumpShell E r' t
  have hdiffρ : (∫ p in jumpShell E r t ∪ largeJumps E t, p.2.val ∂ρ) -
        (∫ p in jumpShell E r' t ∪ largeJumps E t, p.2.val ∂ρ) =
      ∫ p in jumpAnnulus E r r' t, p.2.val ∂ρ := by
    rw [← setIntegral_sdiff hmeasU' hintρ hsubU,
      jumpShell_union_largeJumps_sdiff E hr'1 t]
  have hdiffμ : (∫ p in jumpShell E r t, p.2.val ∂μ) -
        (∫ p in jumpShell E r' t, p.2.val ∂μ) =
      ∫ p in jumpAnnulus E r r' t, p.2.val ∂μ := by
    rw [← setIntegral_sdiff hmeasS' hintμ hsubS,
      jumpShell_sdiff_jumpShell E hr'1 t]
  rw [hU_r, hU_r']
  have hrearr :
      ((∫ p in jumpShell E r t ∪ largeJumps E t, p.2.val ∂ρ) -
          (∫ p in jumpShell E r t, p.2.val ∂μ)) -
        ((∫ p in jumpShell E r' t ∪ largeJumps E t, p.2.val ∂ρ) -
          (∫ p in jumpShell E r' t, p.2.val ∂μ)) =
      ((∫ p in jumpShell E r t ∪ largeJumps E t, p.2.val ∂ρ) -
          (∫ p in jumpShell E r' t ∪ largeJumps E t, p.2.val ∂ρ)) -
        ((∫ p in jumpShell E r t, p.2.val ∂μ) -
          (∫ p in jumpShell E r' t, p.2.val ∂μ)) := by abel
  rw [hrearr, hdiffρ, hdiffμ]

/-! ### General lemmas for the convergence of the processes -/

/-- The supremum of the norm of a right-continuous path up to `t` is at most the one at the rational
times up to `T > t`. -/
private lemma iSup_enorm_le_iSup_nnrat {F : Type*} [NormedAddCommGroup F] {x : ℝ≥0 → F} (hx : IsRightContinuous x)
    {t : ℝ≥0} {T : ℚ≥0} (htT : t < T) :
    ⨆ s ≤ t, ‖x s‖ₑ ≤ ⨆ q : {q : ℚ≥0 // q ≤ T}, ‖x ((q : ℚ≥0) : ℝ≥0)‖ₑ := by
  refine iSup₂_le fun s hs ↦ le_of_forall_lt fun a ha ↦ ?_
  have h1 : ∀ᶠ u in 𝓝[>] s, a < ‖x u‖ₑ := (Tendsto.enorm (hx s)).eventually_const_lt ha
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (show s < s + 1 by simp)).1
    (inter_mem h1 (Ioo_mem_nhdsGT (hs.trans_lt htT)))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (s : ℝ) < b from hb)
  have hq0 : 0 ≤ q := by exact_mod_cast s.2.trans hq1.le
  let q' : ℚ≥0 := ⟨q, hq0⟩
  have hqm := hsub (show (q' : ℝ≥0) ∈ Set.Ioo s b from
    ⟨by rw [← NNReal.coe_lt_coe]; exact_mod_cast hq1, by rw [← NNReal.coe_lt_coe]; exact_mod_cast hq2⟩)
  exact lt_of_lt_of_le hqm.1 (le_iSup (fun q : {q : ℚ≥0 // q ≤ T} ↦ ‖x ((q : ℚ≥0) : ℝ≥0)‖ₑ)
    ⟨q', by exact_mod_cast hqm.2.2.le⟩)

/-- A maximal inequality for the integral of `f` with respect to a compensated Poisson process on
`ℝ≥0 × T`: this integral is a martingale in the time. -/
private lemma mul_measure_iSup_compensated_le {Ω T F ι : Type*} {m : MeasurableSpace Ω} [MeasurableSpace T]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [LinearOrder ι] [Countable ι]
    {η : Ω → Measure (ℝ≥0 × T)} {μ : Measure (ℝ≥0 × T)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η μ P) {f : ℝ≥0 × T → F} (hfm : Measurable f)
    {A : Set (ℝ≥0 × T)} (hA : MeasurableSet A) (hf : ∀ t, IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) μ)
    (hfη : ∀ t, ∀ᵐ ω ∂P, IntegrableOn f (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) (η ω))
    {c : ι → ℝ≥0} (hc : Monotone c) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | (ε : ℝ≥0∞) ≤ ⨆ i, ‖(∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂η ω) -
        ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂μ‖ₑ} ≤
      3 * ⨆ i, ∫⁻ ω, ‖(∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂η ω) -
        ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂μ‖ₑ ∂P := by
  let M : ι → Ω → F := fun i ω ↦ (∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂η ω) -
        ∫ p in A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}, f p ∂μ
  have hB : ∀ t : ℝ≥0, MeasurableSet {p : ℝ≥0 × T | p.1 ≤ t} := fun t ↦ measurable_fst measurableSet_Iic
  have hm : ∀ t : ℝ≥0, MeasurableSet (A ∩ {p : ℝ≥0 × T | p.1 ∈ Set.Ioc 0 t}) := fun t ↦
    hA.inter (measurable_fst measurableSet_Ioc)
  have hR : ∀ B : Set (ℝ≥0 × T), MeasurableSet B → Measurable fun ω ↦ (η ω).restrict B := fun B hB ↦
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp hη.measurable
  -- an integral over a subset of `B` is a function of the restriction to `B`
  have hfac : ∀ {B C : Set (ℝ≥0 × T)}, MeasurableSet C → C ⊆ B →
      Measurable[MeasurableSpace.comap (fun ω ↦ (η ω).restrict B) inferInstance] fun ω ↦ ∫ p in C, f p ∂η ω := by
    intro B C hC hCB
    have h1 : (fun ω ↦ ∫ p in C, f p ∂η ω) =
        (fun ρ : Measure (ℝ≥0 × T) ↦ ∫ p in C, f p ∂ρ) ∘ fun ω ↦ (η ω).restrict B := by
      funext ω
      simp only [Function.comp_apply]
      rw [Measure.restrict_restrict hC, Set.inter_eq_left.2 hCB]
    rw [h1]
    exact (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hfm hC).comp (comap_measurable _)
  let 𝓕 : Filtration ι m :=
    { seq := fun i ↦ MeasurableSpace.comap (fun ω ↦ (η ω).restrict {p | p.1 ≤ c i}) inferInstance
      mono' := by
        intro i j hij
        refine Measurable.comap_le ?_
        have h1 : (fun ω ↦ (η ω).restrict {p | p.1 ≤ c i}) =
            (fun ρ : Measure (ℝ≥0 × T) ↦ ρ.restrict {p | p.1 ≤ c i}) ∘ fun ω ↦ (η ω).restrict {p | p.1 ≤ c j} := by
          funext ω
          simp only [Function.comp_apply]
          rw [Measure.restrict_restrict (hB _), Set.inter_eq_left.2]
          exact fun p hp ↦ le_trans hp (hc hij)
        rw [h1]
        exact (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hB _)).comp (comap_measurable _)
      le' := fun i ↦ (hR _ (hB _)).comap_le }
  have hint : ∀ i, Integrable (M i) P := fun i ↦
    (integral_setIntegral_poisson hη (hm _) (hf _)).1.sub (integrable_const _)
  have hMm : ∀ i, StronglyMeasurable[𝓕 i] (M i) := fun i ↦
    ((hfac (hm _) fun p hp ↦ hp.2.2).sub_const _).stronglyMeasurable
  have hmart : ∀ i j, i ≤ j → P[M j | 𝓕 i] =ᵐ[P] M i := by
    intro i j hij
    let C : Set (ℝ≥0 × T) := A ∩ {p | p.1 ∈ Set.Ioc (c i) (c j)}
    have hC : MeasurableSet C := hA.inter (measurable_fst measurableSet_Ioc)
    have hCj : C ⊆ A ∩ {p | p.1 ∈ Set.Ioc 0 (c j)} := fun p hp ↦ ⟨hp.1, bot_le.trans_lt hp.2.1, hp.2.2⟩
    have hU : A ∩ {p : ℝ≥0 × T | p.1 ∈ Set.Ioc 0 (c j)} = (A ∩ {p | p.1 ∈ Set.Ioc 0 (c i)}) ∪ C := by
      rw [← Set.inter_union_distrib_left]
      congr 1
      ext p
      exact Iff.of_eq (congrArg (p.1 ∈ ·) (Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := c i)) (hc hij)).symm)
    have hd : Disjoint (A ∩ {p : ℝ≥0 × T | p.1 ∈ Set.Ioc 0 (c i)}) C :=
      Set.disjoint_left.2 fun p hp hq ↦ absurd hp.2.2 (not_le.2 hq.2.1)
    let N : Ω → F := fun ω ↦ (∫ p in C, f p ∂η ω) - ∫ p in C, f p ∂μ
    have hNi := integral_setIntegral_poisson hη hC ((hf (c j)).mono_set hCj)
    have hN : Integrable N P := hNi.1.sub (integrable_const _)
    have hN0 : ∫ ω, N ω ∂P = 0 := by
      rw [integral_sub hNi.1 (integrable_const _), hNi.2]
      simp
    have hdec : M j =ᵐ[P] M i + N := by
      filter_upwards [hfη (c j)] with ω hω
      simp only [M, N, Pi.add_apply]
      rw [hU] at hω ⊢
      have hj := hf (c j)
      rw [hU] at hj
      rw [setIntegral_union hd hC (hω.mono_set Set.subset_union_left) (hω.mono_set Set.subset_union_right),
        setIntegral_union hd hC (hj.mono_set Set.subset_union_left) (hj.mono_set Set.subset_union_right)]
      abel
    have hind : Indep (MeasurableSpace.comap (fun ω ↦ (η ω).restrict {p | c i < p.1}) inferInstance) (𝓕 i) P :=
      Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hη (measurable_fst measurableSet_Ioi) (hB _)
        (Set.disjoint_left.2 fun p (hp : c i < p.1) (hq : p.1 ≤ c i) ↦ absurd hq (not_le.2 hp))
    have hNc : P[N | 𝓕 i] =ᵐ[P] fun _ ↦ ∫ ω, N ω ∂P :=
      condExp_indep_eq (hR _ (measurable_fst measurableSet_Ioi)).comap_le (𝓕.le i)
        ((hfac hC fun p hp ↦ hp.2.1).sub_const _).stronglyMeasurable hind
    filter_upwards [condExp_congr_ae (m := 𝓕 i) hdec, condExp_add (hint i) hN (𝓕 i), hNc] with ω h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3, hN0, add_zero, condExp_of_stronglyMeasurable (𝓕.le i) (hMm i) (hint i)]
  have hsub : Submartingale (fun i ω ↦ ‖M i ω‖) 𝓕 P := by
    refine ⟨fun i ↦ (hMm i).norm, fun i j hij ↦ ?_, fun i ↦ (hint i).norm⟩
    filter_upwards [hmart i j hij, norm_condExp_le (m := 𝓕 i) (μ := P) (M j)] with ω h1 h2
    rwa [h1] at h2
  have h := Kallenberg.mul_measure_iSup_enorm_ge_le hsub ε
  simpa only [enorm_norm] using h

/-! ### The paths of the compensated jump sums -/

section Limit

variable {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

local notation "𝔼" => EuclideanSpace ℝ (Fin d)

/-- The set of the points `(s, x)` with `r < |x| ≤ r'`. -/
private def normBand (E : Type*) [NormedAddCommGroup E] (r r' : ℝ) : Set (ℝ≥0 × JumpVector E) :=
  {p | r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ r'}

private lemma measurableSet_normBand (r r' : ℝ) : MeasurableSet (normBand 𝔼 r r') :=
  (measurableSet_jumpsAbove _ r).inter (measurableSet_le measurable_jump_val.norm measurable_const)

private lemma jumpAnnulus_eq_inter (r r' : ℝ) (t : ℝ≥0) :
    jumpAnnulus 𝔼 r r' t = normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 t} := by
  ext p
  exact and_comm

/-- Almost surely, the jumps above any level up to any time are summable. -/
private lemma ae_forall_integrableOn_jump (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite) :
    ∀ᵐ ω ∂P, ∀ r : ℝ, 0 < r → ∀ t,
      IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t ∪ largeJumps 𝔼 t) (η ω) := by
  have := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  have h : ∀ n : ℕ, ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val)
      (jumpShell 𝔼 (1 / ((n : ℝ) + 1)) n ∪ largeJumps 𝔼 n) (η ω) := fun n ↦
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη
      ((measurableSet_jumpShell _ _ _).union (measurableSet_largeJumps _ _))
      (hμ.measure_lt_top_of_isBounded (isBounded_jumpShell_union_largeJumps _ (by positivity) _)).ne measurable_jump_val 0).2.1
  filter_upwards [ae_all_iff.2 h] with ω hω r hr t
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  obtain ⟨l, hl⟩ := exists_nat_ge t
  refine (hω (max k l)).mono_set ?_
  have hn : (1 : ℝ) / (((max k l : ℕ) : ℝ) + 1) ≤ r :=
    (one_div_le_one_div_of_le (by positivity) (by gcongr; exact le_max_left k l)).trans hk.le
  have ht : t ≤ ((max k l : ℕ) : ℝ≥0) := hl.trans (by exact_mod_cast le_max_right k l)
  rintro p (hp | hp)
  · exact Or.inl ⟨⟨hp.1.1, hp.1.2.trans ht⟩, hn.trans_lt hp.2.1, hp.2.2⟩
  · exact Or.inr ⟨⟨hp.1.1, hp.1.2.trans ht⟩, hp.2⟩

private lemma isCadlag_compensatedJumpSum {ρ : Measure (ℝ≥0 × JumpVector 𝔼)} {r : ℝ}
    (hρ : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t ∪ largeJumps 𝔼 t) ρ)
    (hμ : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t) μ) :
    IsCadlag (compensatedJumpSum ρ μ (jumpsAbove 𝔼 r)) := by
  have h1 : ∀ t, jumpShell 𝔼 r t = normBand 𝔼 r 1 ∩ {p | p.1 ∈ Set.Ioc 0 t} := fun t ↦ by
    ext p
    exact and_comm
  have h2 : ∀ t, largeJumps 𝔼 t = jumpsAbove 𝔼 1 ∩ {p | p.1 ∈ Set.Ioc 0 t} := fun t ↦ by
    ext p
    exact and_comm
  have h : compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) = fun t ↦
      (∫ p in normBand 𝔼 r 1 ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ) -
        (∫ p in normBand 𝔼 r 1 ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂μ) +
          ∫ p in jumpsAbove 𝔼 1 ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ := by
    funext t
    rw [compensatedJumpSum, jumpsAbove_inter_smallJumps, h1, h2]
  rw [h]
  refine ((isCadlag_setIntegral (measurableSet_normBand r 1) fun t ↦ ?_).sub
    (isCadlag_setIntegral (measurableSet_normBand r 1) fun t ↦ ?_)).add
      (isCadlag_setIntegral (measurableSet_jumpsAbove _ 1) fun t ↦ ?_)
  · rw [← h1]
    exact (hρ t).mono_set Set.subset_union_left
  · rw [← h1]
    exact hμ t
  · rw [← h2]
    exact (hρ t).mono_set Set.subset_union_right

/-- The compensated jump sums are right-continuous in the radius. -/
private lemma tendsto_compensatedJumpSum_radius {ρ : Measure (ℝ≥0 × JumpVector 𝔼)} {r : ℝ} {t : ℝ≥0}
    (hρ : IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t) ρ)
    (hμ : IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t) μ) :
    Tendsto (fun R ↦ compensatedJumpSum ρ μ (jumpsAbove 𝔼 R) t) (𝓝[>] r)
      (𝓝 (compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) t)) := by
  have h : ∀ ν : Measure (ℝ≥0 × JumpVector 𝔼),
      IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (jumpShell 𝔼 r t) ν →
      Tendsto (fun R ↦ ∫ p in jumpsAbove 𝔼 R ∩ smallJumps 𝔼 t, p.2.val ∂ν) (𝓝[>] r)
        (𝓝 (∫ p in jumpsAbove 𝔼 r ∩ smallJumps 𝔼 t, p.2.val ∂ν)) := by
    intro ν hν
    simp only [jumpsAbove_inter_smallJumps]
    refine tendsto_setIntegral_of_eventually_mem (fun R ↦ measurableSet_jumpShell 𝔼 R t) (measurableSet_jumpShell 𝔼 r t)
      (measurableSet_jumpShell 𝔼 r t) hν ?_ subset_rfl ?_
    · filter_upwards [self_mem_nhdsWithin] with R hR p hp
      exact ⟨hp.1, lt_trans hR hp.2.1, hp.2.2⟩
    · intro p hp
      filter_upwards [Ioo_mem_nhdsGT hp.2.1] with R hR
      exact ⟨fun _ ↦ hp, fun _ ↦ ⟨hp.1, hR.2, hp.2.2⟩⟩
  exact ((h ρ hρ).sub (h μ hμ)).add_const _

/-- The compensated jump sum for the radius `r` only depends on the jumps above a level `s ≤ r`. -/
private lemma compensatedJumpSum_restrict {ρ : Measure (ℝ≥0 × JumpVector 𝔼)} {s r : ℝ} (hsr : s ≤ r) (hs : s ≤ 1)
    (t : ℝ≥0) :
    compensatedJumpSum (ρ.restrict (jumpsAbove 𝔼 s)) μ (jumpsAbove 𝔼 r) t =
      compensatedJumpSum ρ μ (jumpsAbove 𝔼 r) t := by
  have h1 : MeasurableSet (jumpsAbove 𝔼 r ∩ smallJumps 𝔼 t) := by
    rw [jumpsAbove_inter_smallJumps]
    exact measurableSet_jumpShell 𝔼 r t
  have h2 : jumpsAbove 𝔼 r ∩ smallJumps 𝔼 t ⊆ jumpsAbove 𝔼 s := fun p hp ↦ lt_of_le_of_lt hsr hp.1
  have h3 : largeJumps 𝔼 t ⊆ jumpsAbove 𝔼 s := fun p hp ↦ lt_of_le_of_lt hs hp.2
  unfold compensatedJumpSum
  rw [Measure.restrict_restrict h1, Measure.restrict_restrict (measurableSet_largeJumps 𝔼 t),
    Set.inter_eq_left.2 h2, Set.inter_eq_left.2 h3]

/-! ### The radii `exp (-q)` for the rationals `q ≥ 0` -/

/-- The radius `exp (-q)`, which decreases from `1` to `0`. -/
private noncomputable def expRadius (q : ℚ≥0) : ℝ := Real.exp (-(q : ℝ))

private lemma expRadius_pos (q : ℚ≥0) : 0 < expRadius q := Real.exp_pos _

private lemma expRadius_le_one (q : ℚ≥0) : expRadius q ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

private lemma expRadius_anti {p q : ℚ≥0} (h : p ≤ q) : expRadius q ≤ expRadius p :=
  Real.exp_le_exp.2 (neg_le_neg (by exact_mod_cast h))

private lemma tendsto_expRadius : Tendsto expRadius atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall expRadius_pos⟩
  refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop.2 fun b ↦ ?_)
  obtain ⟨n, hn⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (n : ℚ≥0)] with q hq
  exact hn.trans (by exact_mod_cast hq)

/-- The increments in the radius are independent, as processes in the time. -/
private lemma hasIndepIncrements_compensatedJumpSum (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite) :
    HasIndepIncrements (fun (q : ℚ≥0) ω (t : ℝ≥0) ↦ compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius q)) t) P := by
  have := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  have hC : ∀ q, Measurable fun (ρ : Measure (ℝ≥0 × JumpVector 𝔼)) (t : ℝ≥0) ↦
      compensatedJumpSum ρ μ (jumpsAbove 𝔼 (expRadius q)) t := fun q ↦
    measurable_pi_iff.2 fun t ↦ measurable_compensatedJumpSum _ (measurableSet_jumpsAbove 𝔼 _) t
  refine hasIndepIncrements_of_indep_past (fun q ↦ (hC q).comp hη.measurable) fun s t hst ↦ ?_
  let Φ : Measure (ℝ≥0 × JumpVector 𝔼) → ℝ≥0 → 𝔼 := fun ρ u ↦
    (∫ p in jumpAnnulus 𝔼 (expRadius t) (expRadius s) u, p.2.val ∂ρ) -
      ∫ p in jumpAnnulus 𝔼 (expRadius t) (expRadius s) u, p.2.val ∂μ
  have hΦ : Measurable Φ := measurable_pi_iff.2 fun u ↦
    (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure measurable_jump_val
      (measurableSet_jumpAnnulus 𝔼 _ _ u)).sub_const _
  have hind := (Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hη (measurableSet_normBand (expRadius t) (expRadius s))
    (measurableSet_jumpsAbove _ (expRadius s))
    (Set.disjoint_left.2 fun p hp hq ↦ absurd hp.2 (not_le.2 hq))).comp hΦ measurable_id
  have hV : Φ ∘ (fun ω ↦ (η ω).restrict (normBand 𝔼 (expRadius t) (expRadius s))) =ᵐ[P] fun ω ↦
      (fun u ↦ compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius t)) u) -
        fun u ↦ compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius s)) u := by
    filter_upwards [ae_forall_integrableOn_jump hη hμ] with ω hω
    funext u
    have hsub : jumpAnnulus 𝔼 (expRadius t) (expRadius s) u ⊆ normBand 𝔼 (expRadius t) (expRadius s) :=
      fun p hp ↦ hp.2
    simp only [Function.comp_apply, Φ, Pi.sub_apply]
    rw [Measure.restrict_restrict (measurableSet_jumpAnnulus 𝔼 _ _ u), Set.inter_eq_left.2 hsub]
    exact (compensatedJumpSum_sub_eq_integral_jumpAnnulus 𝔼 (η ω) μ (expRadius_pos t) (expRadius_anti hst)
      (expRadius_le_one s) u (hω _ (expRadius_pos t) u) (hω _ (expRadius_pos s) u)
      (integrableOn_jumpShell_of_isBoundedlyFinite hμ (expRadius_pos t) u)).symm
  refine indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 (hind.congr hV (ae_eq_refl _))) ?_
  refine iSup₂_le fun q hq ↦ Measurable.comap_le ?_
  have h1 : (fun ω (t : ℝ≥0) ↦ compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius q)) t) =
      (fun (ρ : Measure (ℝ≥0 × JumpVector 𝔼)) (t : ℝ≥0) ↦ compensatedJumpSum ρ μ (jumpsAbove 𝔼 (expRadius q)) t) ∘
        fun ω ↦ (η ω).restrict (jumpsAbove 𝔼 (expRadius s)) := by
    funext ω u
    exact (compensatedJumpSum_restrict (expRadius_anti hq) (expRadius_le_one s) u).symm
  have h2 := (hC q).comp (comap_measurable fun ω ↦ (η ω).restrict (jumpsAbove 𝔼 (expRadius s)))
  rw [← h1] at h2
  exact h2

/-! ### The Cauchy property -/

/-- The second moment of the jumps of size at most `R` tends to `0` as `R → 0`. -/
private lemma tendsto_integral_sq_annulus {T : ℝ≥0}
    (h2 : ∫⁻ p in Set.Ioc 0 T ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞) :
    Tendsto (fun R ↦ ∫ p in jumpAnnulus 𝔼 0 R T, ‖p.2.val‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hset : ∀ R, jumpAnnulus 𝔼 0 R T = {p | p.1 ∈ Set.Ioc 0 T ∧ ‖p.2.val‖ ≤ R} := fun R ↦
    Set.ext fun p ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, norm_pos_iff.2 p.2.2, h.2⟩⟩
  simp only [hset]
  exact tendsto_setIntegral_norm_sq_of_norm_le h2

/-- The maximal inequality for the difference of two compensated jump sums. -/
private lemma mul_measure_iSup_compensatedJumpSum_sub_le (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞) {r r' : ℝ} (hr : 0 < r)
    (hrr' : r ≤ r') (hr' : r' ≤ 1) {t : ℝ≥0} {T : ℚ≥0} (htT : t < T) (ε : ℝ≥0) :
    (ε : ℝ≥0∞) * P {ω | (ε : ℝ≥0∞) ≤ ⨆ s ≤ t, ‖compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 r) s -
        compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 r') s‖ₑ} ≤
      3 * ENNReal.ofReal √(∫ p in jumpAnnulus 𝔼 0 r' T, ‖p.2.val‖ ^ 2 ∂μ) := by
  have := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  have hr0' : 0 < r' := hr.trans_le hrr'
  have hsub : ∀ u, normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 u} ⊆ jumpShell 𝔼 r u := fun u p hp ↦
    ⟨hp.2, hp.1.1, hp.1.2.trans hr'⟩
  have hiμ : ∀ u, IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val) (normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 u}) μ :=
    fun u ↦ (integrableOn_jumpShell_of_isBoundedlyFinite hμ hr u).mono_set (hsub u)
  have hiη : ∀ᵐ ω ∂P, ∀ u, IntegrableOn (fun p : ℝ≥0 × JumpVector 𝔼 ↦ p.2.val)
      (normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 u}) (η ω) := by
    filter_upwards [ae_forall_integrableOn_jump hη hμ] with ω hω u
    exact (hω r hr u).mono_set ((hsub u).trans Set.subset_union_left)
  have hmax := mul_measure_iSup_compensated_le hη measurable_jump_val (measurableSet_normBand r r') hiμ
    (fun u ↦ hiη.mono fun ω h ↦ h u) (c := fun q : {q : ℚ≥0 // q ≤ T} ↦ ((q : ℚ≥0) : ℝ≥0))
    (fun p q hpq ↦ NNRat.cast_le.2 hpq) ε
  refine le_trans (mul_le_mul_right (measure_mono_ae ?_) _) (hmax.trans (mul_le_mul_right (iSup_le fun q ↦ ?_) _))
  · filter_upwards [ae_forall_integrableOn_jump hη hμ, hiη] with ω hω hω'
    intro (h : (ε : ℝ≥0∞) ≤ _)
    refine h.trans ?_
    have h3 : ∀ s, compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 r) s - compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 r') s =
        (∫ p in normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 s}, p.2.val ∂η ω) -
          ∫ p in normBand 𝔼 r r' ∩ {p | p.1 ∈ Set.Ioc 0 s}, p.2.val ∂μ := fun s ↦ by
      rw [← jumpAnnulus_eq_inter]
      exact compensatedJumpSum_sub_eq_integral_jumpAnnulus 𝔼 (η ω) μ hr hrr' hr' s (hω r hr s) (hω r' hr0' s)
        (integrableOn_jumpShell_of_isBoundedlyFinite hμ hr s)
    simp only [h3]
    exact iSup_enorm_le_iSup_nnrat ((isCadlag_setIntegral (measurableSet_normBand r r') hω').sub
      (isCadlag_setIntegral (measurableSet_normBand r r') hiμ)).isRightContinuous htT
  · have hqT : ((q : ℚ≥0) : ℝ≥0) ≤ T := by exact_mod_cast q.2
    have hAsub : jumpAnnulus 𝔼 r r' (q : ℚ≥0) ⊆ jumpAnnulus 𝔼 0 r' T := fun p hp ↦
      ⟨⟨hp.1.1, hp.1.2.trans hqT⟩, hr.trans hp.2.1, hp.2.2⟩
    have hL2 := eLpNorm_poissonIntegral_sub_integral hη (measurableSet_jumpAnnulus 𝔼 r r' (q : ℚ≥0))
      (hμ.measure_lt_top_of_isBounded (isBounded_jumpAnnulus 𝔼 hr hr' _)).ne measurable_jump_val
      (setLIntegral_enorm_sq_lt_top (h2 _) fun _ hp ↦ ⟨hp.1, hp.2.2.trans hr'⟩)
    simp only [← jumpAnnulus_eq_inter]
    refine lintegral_enorm_le_eLpNorm_one.trans ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans ?_)
    rw [hL2]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    exact setIntegral_mono_set (integrableOn_norm_sq_of_norm_le_one (h2 T) fun p hp ↦ ⟨hp.1, hp.2.2.trans hr'⟩)
      (.of_forall fun p ↦ by positivity) (.of_forall hAsub)

private lemma tendsto_measure_iSup_compensatedJumpSum_sub (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞) (t : ℝ≥0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    Tendsto (fun p : ℚ≥0 × ℚ≥0 ↦ P {ω | ε < ⨆ s ≤ t, ‖compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius p.1)) s -
      compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius p.2)) s‖ₑ}) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have htT : t < ((n : ℚ≥0) : ℝ≥0) := by exact_mod_cast hn
  let g : ℝ → ℝ≥0∞ := fun R ↦
    3 * ENNReal.ofReal √(∫ p in jumpAnnulus 𝔼 0 R ((n : ℚ≥0) : ℝ≥0), ‖p.2.val‖ ^ 2 ∂μ) / δ
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h3 := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
      (tendsto_integral_sq_annulus (h2 ((n : ℚ≥0) : ℝ≥0)))
    have h4 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (a := 3) h3 (Or.inr (by simp)))
      (b := (δ : ℝ≥0∞)) (Or.inr hδ0.ne')
    simpa [g] using h4
  have hle : ∀ p q : ℚ≥0, p ≤ q → P {ω | (δ : ℝ≥0∞) ≤ ⨆ s ≤ t,
      ‖compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius q)) s -
        compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius p)) s‖ₑ} ≤ g (expRadius p) := by
    intro p q hpq
    rw [ENNReal.le_div_iff_mul_le (Or.inl hδ0.ne') (Or.inl ENNReal.coe_ne_top), mul_comm]
    exact mul_measure_iSup_compensatedJumpSum_sub_le hη hμ h2 (expRadius_pos q) (expRadius_anti hpq)
      (expRadius_le_one p) htT δ
  have h1 : Tendsto (fun p : ℚ≥0 × ℚ≥0 ↦ g (expRadius p.1) + g (expRadius p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((hg.comp tendsto_expRadius).comp tendsto_fst).add ((hg.comp tendsto_expRadius).comp tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun p ↦ ?_
  rcases le_total p.1 p.2 with h | h
  · refine (measure_mono fun ω hω ↦ ?_).trans ((hle _ _ h).trans le_self_add)
    simp only [enorm_sub_rev (compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius p.2)) _), Set.mem_ofPred_eq]
    exact (hδ.trans hω).le
  · exact (measure_mono fun ω hω ↦ (hδ.trans hω).le).trans ((hle _ _ h).trans le_add_self)

/-! ### The limit process -/

/-- [kallenberg2021], Proposition 16.4, (ii) implies (iii): if `∫_0^t ∫ (|x|² ∧ 1) μ(ds dx) < ∞` for
every `t`, then there is a process `Y`, with almost surely right-continuous paths with left limits,
such that the compensated jump sums `Y^r` almost surely converge to `Y` as `r → 0`, uniformly on
compact time intervals. -/
theorem exists_isCadlag_tendsto_iSup_compensatedJumpSum (hη : IsPoissonProcess η μ P) (hμ : μ.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ ↦ ⨆ s ≤ t, ‖compensatedJumpSum (η ω) μ (jumpsAbove _ r) s - Y s ω‖ₑ)
        (𝓝[>] 0) (𝓝 0) := by
  have := Kallenberg.Internal.PointProcesses.isProbabilityMeasure_of_isPoissonProcess hη
  obtain ⟨Y, hYm, hYc, hY⟩ := Kallenberg.exists_isCadlag_tendsto_iSup_of_indep_increments
    (X := fun q t ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius q)) t)
    (fun q t ↦ (measurable_compensatedJumpSum _ (measurableSet_jumpsAbove 𝔼 _) t).comp hη.measurable)
    (fun q ↦ (ae_forall_integrableOn_jump hη hμ).mono fun ω hω ↦
      isCadlag_compensatedJumpSum (hω _ (expRadius_pos q)) (integrableOn_jumpShell_of_isBoundedlyFinite hμ (expRadius_pos q)))
    (hasIndepIncrements_compensatedJumpSum hη hμ)
    (fun t _ ε hε ↦ tendsto_measure_iSup_compensatedJumpSum_sub hη hμ h2 t hε)
  refine ⟨Y, fun t ↦ (hYm t).aemeasurable, .of_forall hYc, ?_⟩
  filter_upwards [hY, ae_forall_integrableOn_jump hη hμ] with ω h1 hω t
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 (h1 t) ε hε)
  filter_upwards [Ioo_mem_nhdsGT (expRadius_pos q₀)] with r hr
  refine iSup₂_le fun s hs ↦ ?_
  have h3 := ((tendsto_compensatedJumpSum_radius ((hω r hr.1 s).mono_set Set.subset_union_left)
    (integrableOn_jumpShell_of_isBoundedlyFinite hμ hr.1 s)).sub_const (Y s ω)).enorm
  refine le_of_tendsto_of_frequently h3 (frequently_iff.2 fun {U} hU ↦ ?_)
  -- a radius `exp (-q)` in `U`, with `q ≥ q₀` rational
  obtain ⟨b, hb, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hr.2).1 hU
  have hm : r < min b (expRadius q₀) := lt_min hb hr.2
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (neg_lt_neg (Real.log_lt_log hr.1 hm))
  have hxq : (q₀ : ℝ) ≤ x := by
    have h4 := Real.log_le_log (hr.1.trans hm) (min_le_right b (expRadius q₀))
    have h5 : Real.log (expRadius q₀) = -(q₀ : ℝ) := Real.log_exp _
    linarith
  have hx0 : 0 ≤ x := by
    have h5 : (0 : ℝ) ≤ q₀ := by positivity
    exact_mod_cast h5.trans hxq
  have hcast : ((x.toNNRat : ℚ≥0) : ℝ) = x := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (Rat.coe_toNNRat x hx0)
  have hq : q₀ ≤ x.toNNRat := by
    rw [← hcast] at hxq
    exact_mod_cast hxq
  have hR1 : r < expRadius x.toNNRat := by
    rw [expRadius, hcast]
    exact (Real.log_lt_iff_lt_exp hr.1).1 (by linarith)
  have hR2 : expRadius x.toNNRat < min b (expRadius q₀) := by
    rw [expRadius, hcast]
    exact (Real.lt_log_iff_exp_lt (hr.1.trans hm)).1 (by linarith)
  refine ⟨expRadius x.toNNRat, hsub ⟨hR1, hR2.trans_le (min_le_left _ _)⟩, le_trans ?_ (hq₀ _ hq)⟩
  exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦
    ‖compensatedJumpSum (η ω) μ (jumpsAbove 𝔼 (expRadius x.toNNRat)) s - Y s ω‖ₑ) s hs

end Limit

/-- [kallenberg2021], Proposition 16.4: let `η` be a Poisson process on `ℝ₊ × (ℝᵈ \ {0})` whose
intensity `μ` is finite on bounded sets, with fixed sites or not, and let
`Y^r_t = ∫_0^t ∫_{r < |x| ≤ 1} x (η - μ)(ds dx) + ∫_0^t ∫_{|x| > 1} x η(ds dx)`. There is
equivalence between: for every `t`, the laws of the symmetrizations of the `Y^r_t`, `r > 0`, are
tight; `∫_0^t ∫ (|x|² ∧ 1) μ(ds dx) < ∞` for every `t`; there is a process `Y`, with almost surely
right-continuous paths with left limits, such that almost surely `sup_{s ≤ t} |Y^r_s - Y_s| → 0` as
`r → 0`, for all `t`. -/
theorem isTightMeasureSet_symmetrizedLaw_compensatedJumpSum_tfae {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsPoissonProcess η μ P)
    (hμ : μ.IsBoundedlyFinite) :
    [∀ t, IsTightMeasureSet
        ((fun r : ℝ ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove _ r) t)) '' Set.Ioi 0),
      ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ ↦ ⨆ s ≤ t, ‖compensatedJumpSum (η ω) μ (jumpsAbove _ r) s - Y s ω‖ₑ)
          (𝓝[>] 0) (𝓝 0)].TFAE := by
  tfae_have 1 → 2 := lintegral_lt_top_of_isTightMeasureSet_symmetrizedLaw_compensatedJumpSum hη hμ
  tfae_have 2 → 3 := exists_isCadlag_tendsto_iSup_compensatedJumpSum hη hμ
  tfae_have 3 → 1 := isTightMeasureSet_symmetrizedLaw_compensatedJumpSum_of_exists_cadlag_limit hη hμ
  tfae_finish

end Kallenberg.Internal.LevyProcesses
