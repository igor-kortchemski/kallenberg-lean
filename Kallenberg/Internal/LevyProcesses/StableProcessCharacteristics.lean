/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.ProcessDefinitionChecks
public import Kallenberg.Internal.InfinitelyDivisible.Extremes
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.StableLevyMeasures

/-! # The characteristics of weakly stable processes

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg.Internal.InfinitelyDivisible
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses

private lemma isLevyProcess_timeScale {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] {X : ℝ≥0 → Ω → E}
    (hX : IsLevyProcess X P) (r : ℝ≥0) :
    IsLevyProcess (fun t ω ↦ X (r * t) ω) P where
  zero := by
    filter_upwards [hX.zero] with ω hω
    simpa using hω
  hasStationaryIncrements := by
    intro s t h
    simpa only [mul_add] using hX.hasStationaryIncrements (r * s) (r * t) (r * h)
  hasIndepIncrements := by
    intro n t ht
    simpa only [mul_add] using hX.hasIndepIncrements n (fun i ↦ r * t i)
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (ht hij) r.coe_nonneg)
  tendstoInMeasure := by
    intro t
    exact (hX.tendstoInMeasure (r * t)).comp
      (continuous_const.mul continuous_id).continuousAt

private lemma identDistrib_process_of_identDistrib_one {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hYm : ∀ t, Measurable (Y t)) (hY : IsLevyProcess Y P')
    (h : IdentDistrib (X 1) (Y 1) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' := by
  have hXE : IsLevyProcess (fun t ω ↦ toEuclideanOne (X t ω)) P :=
    isLevyProcess_toEuclideanOne hX
  have hYE : IsLevyProcess (fun t ω ↦ toEuclideanOne (Y t ω)) P' :=
    isLevyProcess_toEuclideanOne hY
  have hXmE : ∀ t, Measurable (fun ω ↦ toEuclideanOne (X t ω)) := fun t ↦
    continuous_toEuclideanOne.measurable.comp (hXm t)
  have hYmE : ∀ t, Measurable (fun ω ↦ toEuclideanOne (Y t ω)) := fun t ↦
    continuous_toEuclideanOne.measurable.comp (hYm t)
  have hE := h.comp continuous_toEuclideanOne.measurable
  change IdentDistrib (fun ω ↦ toEuclideanOne (X 1 ω)) (fun ω ↦ toEuclideanOne (Y 1 ω)) P P' at hE
  have hpath := identDistrib_of_isLevyProcess_of_identDistrib_one hXmE hXE hYmE hYE hE
  have hmeas : Measurable (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin 1) ↦ fun t ↦ f t 0) :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply 0).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply t))
  have hcoord := hpath.comp hmeas
  change IdentDistrib (fun ω t ↦ (toEuclideanOne (X t ω)) 0)
    (fun ω t ↦ (toEuclideanOne (Y t ω)) 0) P P' at hcoord
  simpa only [toEuclideanOne_apply] using hcoord

private lemma identDistrib_process_iff_identDistrib_one {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hYm : ∀ t, Measurable (Y t)) (hY : IsLevyProcess Y P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' ↔ IdentDistrib (X 1) (Y 1) P P' := by
  constructor
  · intro h
    have heval := h.comp (measurable_pi_apply 1)
    change IdentDistrib (X 1) (Y 1) P P' at heval
    exact heval
  · exact identDistrib_process_of_identDistrib_one hXm hX hYm hY

/-- [kallenberg2021], before Corollary 16.11: a Lévy process is weakly `p`-stable iff, for every
positive `r`, its value at time `r` agrees in law with the scaled and centred value at time one. -/
theorem isWeaklyStable_iff_law_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) (p : ℝ) :
    IsWeaklyStable X p P ↔ ∀ r : ℝ≥0, 0 < r → ∃ b : ℝ,
      IdentDistrib (X r) (fun ω ↦ (r : ℝ) ^ p⁻¹ * X 1 ω + b) P P := by
  constructor
  · intro h r hr
    obtain ⟨b, hb⟩ := h r hr
    refine ⟨b, ?_⟩
    have heval := hb.comp (measurable_pi_apply 1)
    change IdentDistrib (X (r * 1)) (fun ω ↦ (r : ℝ) ^ p⁻¹ * X 1 ω + b * ((1 : ℝ≥0) : ℝ)) P P at heval
    simpa only [mul_one, NNReal.coe_one] using heval
  · intro h r hr
    obtain ⟨b, hb⟩ := h r hr
    refine ⟨b, ?_⟩
    apply (identDistrib_process_iff_identDistrib_one
      (fun t ↦ hXm (r * t)) (isLevyProcess_timeScale hX r)
      (fun t ↦ ((hXm t).const_mul _).add measurable_const) (isLevyProcess_smul_add hX _ b)).2
    have heq : ((fun x ↦ (r : ℝ) ^ p⁻¹ * X 1 x) + fun x ↦ b * ((1 : ℝ≥0) : ℝ)) =
        (fun ω ↦ (r : ℝ) ^ p⁻¹ * X 1 ω + b) := by
      funext ω
      simp
    rw [mul_one, heq]
    exact hb

/-- [kallenberg2021], before Corollary 16.11: a Lévy process is strictly `p`-stable iff, for every
positive `r`, its value at time `r` agrees in law with the scaled value at time one. -/
theorem isStrictlyStable_iff_law_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) (p : ℝ) :
    IsStrictlyStable X p P ↔ ∀ r : ℝ≥0, 0 < r →
      IdentDistrib (X r) (fun ω ↦ (r : ℝ) ^ p⁻¹ * X 1 ω) P P := by
  constructor
  · intro h r hr
    have heval := (h r hr).comp (measurable_pi_apply 1)
    change IdentDistrib (X (r * 1)) (fun ω ↦ (r : ℝ) ^ p⁻¹ * X 1 ω) P P at heval
    simpa only [mul_one] using heval
  · intro h r hr
    apply (identDistrib_process_iff_identDistrib_one
      (fun t ↦ hXm (r * t)) (isLevyProcess_timeScale hX r)
      (fun t ↦ (hXm t).const_mul _) (by
        simpa using isLevyProcess_smul_add hX ((r : ℝ) ^ p⁻¹) 0)).2
    simpa only [mul_one, mul_zero, add_zero] using h r hr

private lemma isLevyMeasure_map_smul {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) {s : ℝ} (hs : 0 < s) :
    (ν.map (s • ·)).IsLevyMeasure := by
  constructor
  · rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have hpre : (s • ·) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) = {0} := by
      ext x
      simp [hs.ne']
    rw [hpre, hν.zero]
  · rw [lintegral_map (by fun_prop) (by fun_prop)]
    let C : ℝ≥0∞ := ENNReal.ofReal (max (s ^ 2) 1)
    have hC : C ≠ ∞ := ENNReal.ofReal_ne_top
    have hsC : ‖s‖ₑ ^ 2 ≤ C := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg s) 2, show C = ENNReal.ofReal (max (s ^ 2) 1) from rfl, ENNReal.ofReal_max]
      simpa only [Real.norm_eq_abs, sq_abs] using
        le_max_left (ENNReal.ofReal (s ^ 2)) (ENNReal.ofReal 1)
    have hC1 : 1 ≤ C := by
      rw [show C = ENNReal.ofReal (max (s ^ 2) 1) from rfl, ENNReal.ofReal_max]
      simpa only [ENNReal.ofReal_one] using
        le_max_right (ENNReal.ofReal (s ^ 2)) (ENNReal.ofReal 1)
    have hpoint (x : EuclideanSpace ℝ (Fin d)) :
        min (‖s • x‖ₑ ^ 2) 1 ≤ C * min (‖x‖ₑ ^ 2) 1 := by
      by_cases hx : ‖x‖ₑ ^ 2 ≤ 1
      · rw [min_eq_left hx]
        calc
          min (‖s • x‖ₑ ^ 2) 1 ≤ ‖s • x‖ₑ ^ 2 := min_le_left _ _
          _ = ‖s‖ₑ ^ 2 * ‖x‖ₑ ^ 2 := by rw [enorm_smul, mul_pow]
          _ ≤ C * ‖x‖ₑ ^ 2 := mul_le_mul_of_nonneg_right hsC (zero_le : 0 ≤ ‖x‖ₑ ^ 2)
      · have hx' : 1 ≤ ‖x‖ₑ ^ 2 := (lt_of_not_ge hx).le
        rw [min_eq_right hx']
        exact (min_le_right _ _).trans (by simpa using mul_le_mul_of_nonneg_right hC1 (zero_le : 0 ≤ (1 : ℝ≥0∞)))
    calc
      (∫⁻ x, min (‖s • x‖ₑ ^ 2) 1 ∂ν) ≤ ∫⁻ x, C * min (‖x‖ₑ ^ 2) 1 ∂ν :=
        lintegral_mono hpoint
      _ = C * ∫⁻ x, min (‖x‖ₑ ^ 2) 1 ∂ν := lintegral_const_mul' _ _ hC
      _ < ∞ := ENNReal.mul_lt_top hC.lt_top hν.lintegral_lt_top

private noncomputable def scaleCharacteristics {d : ℕ} (T : LevyTriple d) {s : ℝ}
    (hs : 0 < s) : LevyTriple d where
  cov := (s ^ 2) • T.cov
  drift := 0
  levy := T.levy.map (s • ·)
  posSemidef := T.posSemidef.smul (sq_nonneg s)
  isLevyMeasure := isLevyMeasure_map_smul T.isLevyMeasure hs

private lemma isInfinitelyDivisible_affine {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hdiv : μ.IsInfinitelyDivisible) (s : ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    (μ.map (fun x ↦ s • x + b)).IsInfinitelyDivisible := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.map (fun x ↦ s • x + b)
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = μ.map (fun x ↦ s • x + b) from rfl,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  intro n hn
  obtain ⟨ρ, hρ, hroot⟩ := hdiv n hn
  let c : EuclideanSpace ℝ (Fin d) := ((n : ℝ)⁻¹) • b
  let ρ' : Measure (EuclideanSpace ℝ (Fin d)) := ρ.map (fun x ↦ s • x + c)
  have hρ'prob : IsProbabilityMeasure ρ' := by
    constructor
    rw [show ρ' = ρ.map (fun x ↦ s • x + c) from rfl,
      Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp [hρ.measure_univ]
  refine ⟨ρ', hρ'prob, ?_⟩
  have hνprob : IsProbabilityMeasure ν := hν
  have := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower ρ' n
  apply Measure.ext_of_charFun
  funext u
  have hρmap : ρ' = (ρ.map (s • ·)).map (· + c) := by
    rw [show ρ' = ρ.map (fun x ↦ s • x + c) from rfl, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
  have hνmap : ν = (μ.map (s • ·)).map (· + b) := by
    rw [show ν = μ.map (fun x ↦ s • x + b) from rfl, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
  calc
    charFun (ρ'.convPower n) u = (charFun ρ' u) ^ n :=
      Kallenberg.Internal.InfinitelyDivisible.charFun_convPower ρ' n u
    _ = (charFun ρ (s • u) * cexp (⟪c, u⟫ * I)) ^ n := by
      rw [hρmap, charFun_map_add_const, charFun_map_smul]
    _ = charFun (ρ.convPower n) (s • u) * cexp ((n : ℂ) * (⟪c, u⟫ * I)) := by
      rw [mul_pow, ← Complex.exp_nat_mul, Kallenberg.Internal.InfinitelyDivisible.charFun_convPower]
    _ = charFun μ (s • u) * cexp (⟪b, u⟫ * I) := by
      rw [hroot]
      congr 1
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)
      rw [show c = ((n : ℝ)⁻¹) • b from rfl, real_inner_smul_left]
      push_cast
      field_simp
    _ = charFun ν u := by rw [hνmap, charFun_map_add_const, charFun_map_smul]

private lemma isDiscrete_two_pi_I_mul_int :
    IsDiscrete (Set.range fun n : ℤ ↦ (n : ℂ) * (2 * Real.pi * I)) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro y ⟨n, rfl⟩
  refine ⟨Metric.ball ((n : ℂ) * (2 * Real.pi * I)) (2 * Real.pi), Metric.isOpen_ball, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz, m, rfl⟩
    simp only [Metric.mem_ball, dist_eq_norm] at hz
    by_contra hne
    have hmne : m ≠ n := by
      intro hmn
      apply hne
      rw [hmn]
    have hnorm : ‖(m : ℂ) * (2 * Real.pi * I) - (n : ℂ) * (2 * Real.pi * I)‖ =
        (|(m - n : ℤ)| : ℝ) * (2 * Real.pi) := by
      have hsub : (m : ℂ) * (2 * Real.pi * I) - (n : ℂ) * (2 * Real.pi * I) =
          (((m - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) * I)) := by
        push_cast
        ring
      have hnorm_real : ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hsub, Complex.norm_mul, Complex.norm_mul, hnorm_real, Complex.norm_I, mul_one]
      simp only [Complex.norm_intCast]
    rw [hnorm] at hz
    have hle : (1 : ℝ) ≤ |(m - n : ℤ)| := by
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmne)
      exact_mod_cast h1
    have hpos : 0 ≤ 2 * Real.pi := by positivity
    have hle' : 2 * Real.pi ≤ (|(m - n : ℤ)| : ℝ) * (2 * Real.pi) := by
      simpa using mul_le_mul_of_nonneg_right hle hpos
    linarith
  · intro hz
    subst hz
    refine ⟨?_, n, rfl⟩
    rw [Metric.mem_ball, dist_self]
    positivity

private lemma eq_of_cexp_eq_of_continuous {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hzero : f 0 = g 0) (h : ∀ u, cexp (f u) = cexp (g u)) : f = g := by
  let F : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ f u - g u
  have hF_cont : Continuous F := hf.sub hg
  have hF0 : F 0 = 0 := by simp [F, hzero]
  have hFmaps : Set.MapsTo F Set.univ (Set.range fun n : ℤ ↦ (n : ℂ) * (2 * Real.pi * I)) := by
    intro u _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (h u)
    exact ⟨n, by simp only [F, hn]; ring⟩
  funext u
  have hconst := IsPreconnected.constant_of_mapsTo isPreconnected_univ
    isDiscrete_two_pi_I_mul_int hF_cont.continuousOn hFmaps (Set.mem_univ u) (Set.mem_univ 0)
  have hz : F u = 0 := by simpa [hF0] using hconst
  exact sub_eq_zero.mp hz

private lemma secondDiffMeasure_eq_scaleCharacteristics {d : ℕ} {T T' : LevyTriple d}
    {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin d))
    (hExp : ∀ u, levyExponent T' u = levyExponent T (s • u) + ⟪b, u⟫ * I) :
    secondDiffMeasure T' = secondDiffMeasure (scaleCharacteristics T hs) := by
  have := isFiniteMeasure_secondDiffMeasure T'
  have := isFiniteMeasure_secondDiffMeasure (scaleCharacteristics T hs)
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_secondDiffMeasure, charFun_secondDiffMeasure]
  have h_int :
      (∫ v, (levyExponent T' u - (levyExponent T' (u + v) + levyExponent T' (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∫ v, (levyExponent (scaleCharacteristics T hs) u -
        (levyExponent (scaleCharacteristics T hs) (u + v) +
          levyExponent (scaleCharacteristics T hs) (u - v)) / 2)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hT := levyExponent_secondDiff T (s • u) (s • v)
    have hS := levyExponent_secondDiff (scaleCharacteristics T hs) u v
    have hcov : (∑ i, ∑ j, (s • v) i * T.cov i j * (s • v) j : ℝ) =
        ∑ i, ∑ j, v i * (scaleCharacteristics T hs).cov i j * v j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [PiLp.smul_apply, scaleCharacteristics, Matrix.smul_apply, smul_eq_mul]
      ring
    have hint :
        (∫ x, cexp (⟪s • u, x⟫ * I) * ((1 - Real.cos ⟪s • v, x⟫ : ℝ) : ℂ) ∂T.levy) =
          ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ)
            ∂(scaleCharacteristics T hs).levy := by
      change _ = ∫ x, _ ∂T.levy.map (s • ·)
      rw [integral_map (by fun_prop) (by fun_prop)]
      simp only [real_inner_smul_left, real_inner_smul_right]
    calc
      levyExponent T' u - (levyExponent T' (u + v) + levyExponent T' (u - v)) / 2 =
          levyExponent T (s • u) -
            (levyExponent T (s • (u + v)) + levyExponent T (s • (u - v))) / 2 := by
        rw [hExp u, hExp (u + v), hExp (u - v)]
        simp only [inner_add_right, inner_sub_right]
        push_cast
        ring
      _ = levyExponent T (s • u) -
            (levyExponent T (s • u + s • v) + levyExponent T (s • u - s • v)) / 2 := by
        rw [smul_add, smul_sub]
      _ = ((∑ i, ∑ j, (s • v) i * T.cov i j * (s • v) j : ℝ) : ℂ) / 2 +
          ∫ x, cexp (⟪s • u, x⟫ * I) * ((1 - Real.cos ⟪s • v, x⟫ : ℝ) : ℂ) ∂T.levy := hT
      _ = ((∑ i, ∑ j, v i * (scaleCharacteristics T hs).cov i j * v j : ℝ) : ℂ) / 2 +
          ∫ x, cexp (⟪u, x⟫ * I) * ((1 - Real.cos ⟪v, x⟫ : ℝ) : ℂ)
            ∂(scaleCharacteristics T hs).levy := by rw [hcov, hint]
      _ = levyExponent (scaleCharacteristics T hs) u -
          (levyExponent (scaleCharacteristics T hs) (u + v) +
            levyExponent (scaleCharacteristics T hs) (u - v)) / 2 := hS.symm
  rw [integral_levyExponent_secondDiff T' u,
    integral_levyExponent_secondDiff (scaleCharacteristics T hs) u] at h_int
  exact h_int

/-- Step for [kallenberg2021], Corollary 16.11: let `μ` be a law on the line with characteristics
`(a, b, ν)`. For `s > 0`, the image of `μ` under `x ↦ s x + b'` has characteristics with variance
`s² a` and with the image of `ν` under `x ↦ s x` as Lévy measure. -/
theorem hasCharacteristics_map_smul_add {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] {T : LevyTriple 1} (hchar : HasCharacteristics μ T)
    {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin 1)) :
    ∃ T' : LevyTriple 1, HasCharacteristics (μ.map (fun x ↦ s • x + b)) T' ∧
      T'.cov 0 0 = s ^ 2 * T.cov 0 0 ∧ T'.levy = T.levy.map (s • ·) := by
  have hν : IsProbabilityMeasure (μ.map (fun x ↦ s • x + b)) := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  have hdiv : μ.IsInfinitelyDivisible :=
    (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics μ).mpr ⟨T, hchar⟩
  obtain ⟨T', hT'⟩ := (Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics
    (μ.map (fun x ↦ s • x + b))).mp (isInfinitelyDivisible_affine hdiv s b)
  refine ⟨T', hT', ?_, ?_⟩
  · have hcexp : ∀ u, cexp (levyExponent T' u) =
        cexp (levyExponent T (s • u) + ⟪b, u⟫ * I) := by
      intro u
      have hmap : μ.map (fun x ↦ s • x + b) = (μ.map (s • ·)).map (· + b) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
      rw [← charFun_eq_cexp_levyExponent hT' u, hmap, charFun_map_add_const,
        charFun_map_smul, charFun_eq_cexp_levyExponent hchar, ← Complex.exp_add]
    let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun u ↦ levyExponent T (s • u) + ⟪b, u⟫ * I
    have hg : Continuous g := by
      have hscale : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ s • u) := by fun_prop
      exact ((continuous_levyExponent T).comp hscale).add
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
    have hg0 : levyExponent T' 0 = g 0 := by simp [g, levyExponent_zero]
    have hExp : ∀ u, levyExponent T' u = levyExponent T (s • u) + ⟪b, u⟫ * I := by
      have heq := eq_of_cexp_eq_of_continuous (continuous_levyExponent T') hg hg0 hcexp
      exact congrFun heq
    have hmeas := secondDiffMeasure_eq_scaleCharacteristics hs b hExp
    have htrace := trace_eq_of_secondDiffMeasure_eq hmeas
    calc
      T'.cov 0 0 = ∑ i, T'.cov i i := (Fin.sum_univ_one _).symm
      _ = ∑ i, (scaleCharacteristics T hs).cov i i := htrace
      _ = s ^ 2 * T.cov 0 0 := by simp [scaleCharacteristics]
  · have hcexp : ∀ u, cexp (levyExponent T' u) =
        cexp (levyExponent T (s • u) + ⟪b, u⟫ * I) := by
      intro u
      have hmap : μ.map (fun x ↦ s • x + b) = (μ.map (s • ·)).map (· + b) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
      rw [← charFun_eq_cexp_levyExponent hT' u, hmap, charFun_map_add_const,
        charFun_map_smul, charFun_eq_cexp_levyExponent hchar, ← Complex.exp_add]
    let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun u ↦ levyExponent T (s • u) + ⟪b, u⟫ * I
    have hg : Continuous g := by
      have hscale : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ s • u) := by fun_prop
      exact ((continuous_levyExponent T).comp hscale).add
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
    have hg0 : levyExponent T' 0 = g 0 := by simp [g, levyExponent_zero]
    have hExp : ∀ u, levyExponent T' u = levyExponent T (s • u) + ⟪b, u⟫ * I := by
      have heq := eq_of_cexp_eq_of_continuous (continuous_levyExponent T') hg hg0 hcexp
      exact congrFun heq
    exact levy_eq_of_secondDiffMeasure_eq (secondDiffMeasure_eq_scaleCharacteristics hs b hExp)

private lemma levyExponent_affine {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {T T' : LevyTriple d} (hchar : HasCharacteristics μ T)
    {s : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    (hT' : HasCharacteristics (μ.map (fun x ↦ s • x + b)) T') :
    ∀ u, levyExponent T' u = levyExponent T (s • u) + ⟪b, u⟫ * I := by
  have hcexp : ∀ u, cexp (levyExponent T' u) =
      cexp (levyExponent T (s • u) + ⟪b, u⟫ * I) := by
    intro u
    have hmap : μ.map (fun x ↦ s • x + b) = (μ.map (s • ·)).map (· + b) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
    rw [← charFun_eq_cexp_levyExponent hT' u, hmap, charFun_map_add_const,
      charFun_map_smul, charFun_eq_cexp_levyExponent hchar, ← Complex.exp_add]
  let g : EuclideanSpace ℝ (Fin d) → ℂ := fun u ↦ levyExponent T (s • u) + ⟪b, u⟫ * I
  have hg : Continuous g := by
    have hscale : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ s • u) := by fun_prop
    exact ((continuous_levyExponent T).comp hscale).add
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const)
  have hg0 : levyExponent T' 0 = g 0 := by simp [g, levyExponent_zero]
  have heq := eq_of_cexp_eq_of_continuous (continuous_levyExponent T') hg hg0 hcexp
  exact congrFun heq

private lemma exists_hasCharacteristics_affine {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    [IsProbabilityMeasure μ] {T U : LevyTriple 1} (hchar : HasCharacteristics μ T)
    {s : ℝ} (hs : 0 < s) (hcov : U.cov 0 0 = s ^ 2 * T.cov 0 0)
    (hlevy : U.levy = T.levy.map (s • ·)) :
    ∃ b : EuclideanSpace ℝ (Fin 1), HasCharacteristics (μ.map (fun x ↦ s • x + b)) U := by
  obtain ⟨T₀, hT₀, hcov₀, hlevy₀⟩ := hasCharacteristics_map_smul_add hchar hs 0
  let b : EuclideanSpace ℝ (Fin 1) := U.drift - T₀.drift
  obtain ⟨T₁, hT₁, hcov₁, hlevy₁⟩ := hasCharacteristics_map_smul_add hchar hs b
  have hν : IsProbabilityMeasure (μ.map (fun x ↦ s • x + b)) := by
    constructor
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  let V : LevyTriple 1 := {T₀ with drift := U.drift}
  have hExp : levyExponent T₁ = levyExponent V := by
    have h₀ := levyExponent_affine hchar hT₀
    have h₁ := levyExponent_affine hchar hT₁
    funext u
    calc
      levyExponent T₁ u = levyExponent T (s • u) + ⟪b, u⟫ * I := h₁ u
      _ = levyExponent T₀ u + ⟪b, u⟫ * I := by rw [h₀ u]; simp
      _ = levyExponent V u := by
        simp only [V, levyExponent]
        rw [show b = U.drift - T₀.drift from rfl, inner_sub_left,
          real_inner_comm T₀.drift u, real_inner_comm U.drift u]
        push_cast
        ring
  have hV : HasCharacteristics (μ.map (fun x ↦ s • x + b)) V := by
    apply hasCharacteristics_of_charFun_eq
    intro u
    rw [charFun_eq_cexp_levyExponent hT₁ u, hExp]
  have hUV : U = V := by
    change U = {T₀ with drift := U.drift}
    cases U with
    | mk Ucov Udrift Ulevy hpos hlevyU =>
      simp only [LevyTriple.mk.injEq]
      refine ⟨?_, by simp, ?_⟩
      · ext i j
        fin_cases i
        fin_cases j
        change Ucov 0 0 = T₀.cov 0 0
        exact hcov.trans hcov₀.symm
      · exact hlevy.trans hlevy₀.symm
  exact ⟨b, hUV ▸ hV⟩

/-- The law at time `r` of a real Lévy process with characteristics `T` at time `1` has the
characteristics `scaleLevyTriple T r`. -/
lemma hasCharacteristics_toEuclideanOne_of_isLevyProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) {T : LevyTriple 1}
    (hT : HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) T) (r : ℝ≥0) :
    HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X r ω))) (Kallenberg.Internal.Feller.scaleLevyTriple T r) := by
  have hν : IsProbabilityMeasure (P.map (fun ω ↦ toEuclideanOne (X r ω))) := by
    constructor
    change (P.map (toEuclideanOne ∘ X r)) Set.univ = 1
    rw [Measure.map_apply (continuous_toEuclideanOne.measurable.comp (hXm r)) MeasurableSet.univ]
    simp
  apply hasCharacteristics_of_charFun_eq
  intro u
  have hXE := isLevyProcess_toEuclideanOne hX
  rw [Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hXE hT r u,
    Kallenberg.Internal.Feller.levyExponent_scaleLevyTriple]

private lemma map_smul_add_toEuclideanOne {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    (X : Ω → ℝ) (hX : Measurable X) (s b : ℝ) :
    P.map (fun ω ↦ toEuclideanOne (s * X ω + b)) =
      (P.map (fun ω ↦ toEuclideanOne (X ω))).map (fun y ↦ s • y + toEuclideanOne b) := by
  have hinner : P.map (fun ω ↦ toEuclideanOne (X ω)) = (P.map X).map toEuclideanOne := by
    rw [Measure.map_map continuous_toEuclideanOne.measurable hX]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
  rw [hinner, Measure.map_map (by fun_prop) continuous_toEuclideanOne.measurable,
    Measure.map_map ((by fun_prop : Measurable
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ s • y + toEuclideanOne b)).comp
      continuous_toEuclideanOne.measurable) hX]
  refine Measure.map_congr (μ := P) (f := fun ω ↦ toEuclideanOne (s * X ω + b))
    (g := ((fun y ↦ s • y + toEuclideanOne b) ∘ toEuclideanOne) ∘ X) (ae_of_all _ fun ω ↦ ?_)
  change toEuclideanOne (s * X ω + b) = s • toEuclideanOne (X ω) + toEuclideanOne b
  calc
    toEuclideanOne (s * X ω + b) = realToEuclidean (s * X ω + b) := rfl
    _ = realToEuclidean (s * X ω) + realToEuclidean b := map_add realToEuclidean _ _
    _ = s • realToEuclidean (X ω) + realToEuclidean b := by
      rw [show s * X ω = s • X ω from rfl, map_smul]
    _ = s • toEuclideanOne (X ω) + toEuclideanOne b := rfl

private lemma isWeaklyStable_iff_scale {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) {T : LevyTriple 1}
    (hT : HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) T)
    {p : ℝ} :
    IsWeaklyStable X p P ↔ ∀ r : ℝ≥0, 0 < r →
      (r : ℝ) • T.cov = ((r : ℝ) ^ p⁻¹) ^ 2 • T.cov ∧
        ENNReal.ofReal (r : ℝ) • T.levy = T.levy.map (((r : ℝ) ^ p⁻¹) • ·) := by
  constructor
  · intro h r hr
    obtain ⟨b, hb⟩ := (isWeaklyStable_iff_law_one hXm hX p).mp h r hr
    let s : ℝ := (r : ℝ) ^ p⁻¹
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hs : 0 < s := Real.rpow_pos_of_pos hrR _
    have hR := hasCharacteristics_toEuclideanOne_of_isLevyProcess hXm hX hT r
    obtain ⟨A, hA, hcovA, hlevyA⟩ := hasCharacteristics_map_smul_add hT hs (toEuclideanOne b)
    have hvec := hb.comp continuous_toEuclideanOne.measurable
    change IdentDistrib (fun ω ↦ toEuclideanOne (X r ω))
      (fun ω ↦ toEuclideanOne (s * X 1 ω + b)) P P at hvec
    have hA' : HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X r ω))) A := by
      rw [hvec.map_eq, map_smul_add_toEuclideanOne (X 1) (hXm 1) s b]
      exact hA
    have hEq := HasCharacteristics.unique hR hA'
    constructor
    · calc
        (r : ℝ) • T.cov = (Kallenberg.Internal.Feller.scaleLevyTriple T r).cov := rfl
        _ = A.cov := congrArg LevyTriple.cov hEq
        _ = s ^ 2 • T.cov := by
          ext i j
          fin_cases i
          fin_cases j
          exact hcovA
    · calc
        ENNReal.ofReal (r : ℝ) • T.levy = (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy := rfl
        _ = A.levy := congrArg LevyTriple.levy hEq
        _ = T.levy.map (s • ·) := hlevyA
  · intro h
    apply (isWeaklyStable_iff_law_one hXm hX p).2
    intro r hr
    let s : ℝ := (r : ℝ) ^ p⁻¹
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hs : 0 < s := Real.rpow_pos_of_pos hrR _
    obtain ⟨hcov, hlevy⟩ := h r hr
    have hcov00 : (Kallenberg.Internal.Feller.scaleLevyTriple T r).cov 0 0 = s ^ 2 * T.cov 0 0 := by
      have hm := congrFun (congrFun hcov 0) 0
      simpa [Kallenberg.Internal.Feller.scaleLevyTriple, s] using hm
    have hlevy' : (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy = T.levy.map (s • ·) := hlevy
    obtain ⟨c, hA⟩ := exists_hasCharacteristics_affine hT hs hcov00 hlevy'
    rw [← toEuclideanOne_coordinate c] at hA
    have hR := hasCharacteristics_toEuclideanOne_of_isLevyProcess hXm hX hT r
    have hleft : IsProbabilityMeasure (P.map (fun ω ↦ toEuclideanOne (X r ω))) := by
      constructor
      change (P.map (toEuclideanOne ∘ X r)) Set.univ = 1
      rw [Measure.map_apply (continuous_toEuclideanOne.measurable.comp (hXm r)) MeasurableSet.univ]
      simp
    have hright : IsProbabilityMeasure ((P.map (fun ω ↦ toEuclideanOne (X 1 ω))).map
        (fun y ↦ s • y + toEuclideanOne (c 0))) := by
      constructor
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      simp
    have hLaws : P.map (fun ω ↦ toEuclideanOne (X r ω)) =
        (P.map (fun ω ↦ toEuclideanOne (X 1 ω))).map (fun y ↦ s • y + toEuclideanOne (c 0)) := by
      apply Measure.ext_of_charFun
      funext u
      rw [charFun_eq_cexp_levyExponent hR u, charFun_eq_cexp_levyExponent hA u]
    refine ⟨c 0, ?_⟩
    have hvec : IdentDistrib (fun ω ↦ toEuclideanOne (X r ω))
        (fun ω ↦ toEuclideanOne (s * X 1 ω + c 0)) P P :=
      ⟨(continuous_toEuclideanOne.measurable.comp (hXm r)).aemeasurable,
        (continuous_toEuclideanOne.measurable.comp
          (((hXm 1).const_mul s).add measurable_const)).aemeasurable,
        hLaws.trans (map_smul_add_toEuclideanOne (X 1) (hXm 1) s (c 0)).symm⟩
    have hcoord := hvec.comp ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _))
    change IdentDistrib (X r) (fun ω ↦ s * X 1 ω + c 0) P P at hcoord
    exact hcoord

private lemma tail_scale {ν : Measure ℝ} {p : ℝ}
    (hscale : ∀ r : ℝ≥0, 0 < r → ENNReal.ofReal (r : ℝ) • ν =
      ν.map (((r : ℝ) ^ p⁻¹) • ·)) (r : ℝ≥0) (hr : 0 < r) (y : ℝ) :
    ENNReal.ofReal (r : ℝ) * ν (Set.Ioi y) = ν (Set.Ioi (y / (r : ℝ) ^ p⁻¹)) := by
  let s : ℝ := (r : ℝ) ^ p⁻¹
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hs : 0 < s := Real.rpow_pos_of_pos hrR _
  have hm := congrArg (fun μ : Measure ℝ ↦ μ (Set.Ioi y)) (hscale r hr)
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (by fun_prop) measurableSet_Ioi] at hm
  have hpre : (s • ·) ⁻¹' Set.Ioi y = Set.Ioi (y / s) := by
    change (s * ·) ⁻¹' Set.Ioi y = Set.Ioi (y / s)
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi]
    simpa [mul_comm] using (div_lt_iff₀ (a := x) (b := y) (c := s) hs).symm
  rw [hpre] at hm
  exact hm

private lemma exists_restrict_Ioi_stable {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {p : ℝ} (hp : 0 < p)
    (hscale : ∀ r : ℝ≥0, 0 < r → ENNReal.ofReal (r : ℝ) • ν =
      ν.map (((r : ℝ) ^ p⁻¹) • ·)) :
    ∃ cpos : ℝ≥0, ν.restrict (Set.Ioi 0) = (stableLevyMeasure p cpos 0).restrict (Set.Ioi 0) := by
  have hfin : ∀ y : ℝ, 0 < y → ν (Set.Ioi y) ≠ ∞ := by
    intro y hy
    have hsub : Set.Ioi y ⊆ {z : ℝ | y ≤ |z|} := by
      intro z hz
      change y ≤ |z|
      rw [abs_of_pos (hy.trans hz)]
      exact hz.le
    exact (lt_of_le_of_lt (measure_mono hsub) (isLevyMeasure_measure_norm_ge_lt_top hν hy)).ne
  let cpos : ℝ≥0 := ⟨p * (ν (Set.Ioi 1)).toReal, mul_nonneg hp.le ENNReal.toReal_nonneg⟩
  have hpower : ∀ x : ℝ, 0 < x →
      ENNReal.ofReal (x ^ (-p)) * ν (Set.Ioi 1) = ν (Set.Ioi x) := by
    intro x hx
    let r : ℝ≥0 := ⟨x ^ (-p), Real.rpow_nonneg hx.le _⟩
    have hr : 0 < r := by
      change 0 < (r : ℝ)
      exact Real.rpow_pos_of_pos hx _
    have hrpow : (r : ℝ) ^ p⁻¹ = x⁻¹ := by
      change (x ^ (-p)) ^ p⁻¹ = x⁻¹
      rw [← Real.rpow_mul hx.le, neg_mul, mul_inv_cancel₀ hp.ne', Real.rpow_neg_one]
    have ht := tail_scale hscale r hr 1
    change ENNReal.ofReal (x ^ (-p)) * ν (Set.Ioi 1) =
      ν (Set.Ioi (1 / (r : ℝ) ^ p⁻¹)) at ht
    rw [hrpow, one_div, inv_inv] at ht
    exact ht
  have hstable : ∀ x : ℝ, 0 < x → stableLevyMeasure p cpos 0 (Set.Ioi x) = ν (Set.Ioi x) := by
    intro x hx
    rw [stableLevyMeasure_Ioi hp _ _ hx]
    change ENNReal.ofReal ((p * (ν (Set.Ioi 1)).toReal) * x ^ (-p) / p) = _
    rw [show p * (ν (Set.Ioi 1)).toReal * x ^ (-p) / p =
      x ^ (-p) * (ν (Set.Ioi 1)).toReal by field_simp [hp.ne']]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), ENNReal.ofReal_toReal (hfin 1 zero_lt_one)]
    exact hpower x hx
  have hcomap : ν.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) =
      (stableLevyMeasure p cpos 0).comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) := by
    apply Measure.ext_of_generateFrom_of_iUnion
      (Set.range (Set.Ioi : Set.Ioi (0 : ℝ) → Set (Set.Ioi (0 : ℝ))))
      (fun n ↦ Set.Ioi (⟨1 / (n + 1), div_pos zero_lt_one (by positivity)⟩ : Set.Ioi (0 : ℝ)))
    · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi _)
    · exact isPiSystem_Ioi
    · ext x
      simp only [Set.mem_iUnion, Set.mem_Ioi, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt x.2
      exact ⟨n, hn⟩
    · intro n
      exact ⟨_, rfl⟩
    · intro n
      rw [comap_coe_Ioi]
      exact hfin _ (by positivity)
    · intro s hs
      obtain ⟨y, rfl⟩ := hs
      rw [comap_coe_Ioi, comap_coe_Ioi]
      exact (hstable y y.2).symm
  refine ⟨cpos, ?_⟩
  have hmap := congrArg (Measure.map ((↑) : Set.Ioi (0 : ℝ) → ℝ)) hcomap
  simpa only [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap,
    Subtype.range_val] using hmap

private lemma stableLevyMeasure_restrict_pos (p : ℝ) (cpos cneg : ℝ≥0) :
    (stableLevyMeasure p cpos 0).restrict (Set.Ioi 0) =
      (stableLevyMeasure p cpos cneg).restrict (Set.Ioi 0) := by
  apply Measure.ext
  intro A hA
  simp only [Measure.restrict_apply hA, stableLevyMeasure,
    withDensity_apply _ (hA.inter measurableSet_Ioi)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioi)] with x hx
  have hxpos : 0 < x := hx.2
  simp [hxpos]

private lemma stableLevyMeasure_restrict_neg (p : ℝ) (cpos cneg : ℝ≥0) :
    (stableLevyMeasure p 0 cneg).restrict (Set.Iio 0) =
      (stableLevyMeasure p cpos cneg).restrict (Set.Iio 0) := by
  apply Measure.ext
  intro A hA
  simp only [Measure.restrict_apply hA, stableLevyMeasure,
    withDensity_apply _ (hA.inter measurableSet_Iio)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hA.inter measurableSet_Iio)] with x hx
  have hxneg : x < 0 := hx.2
  have hnx : ¬0 < x := by linarith
  simp [hnx]

private lemma exists_stableLevyMeasure_of_scale {ν : Measure ℝ} (hν : ν.IsLevyMeasure)
    {p : ℝ} (hp : 0 < p)
    (hscale : ∀ r : ℝ≥0, 0 < r → ENNReal.ofReal (r : ℝ) • ν =
      ν.map (((r : ℝ) ^ p⁻¹) • ·)) :
    ∃ cpos cneg : ℝ≥0, ν = stableLevyMeasure p cpos cneg := by
  obtain ⟨cpos, hpos⟩ := exists_restrict_Ioi_stable hν hp hscale
  let μ : Measure ℝ := ν.map (fun x ↦ -x)
  have hμ : μ.IsLevyMeasure := isLevyMeasure_map_neg hν
  have hμscale : ∀ r : ℝ≥0, 0 < r → ENNReal.ofReal (r : ℝ) • μ =
      μ.map (((r : ℝ) ^ p⁻¹) • ·) := by
    intro r hr
    have hm := congrArg (fun ρ : Measure ℝ ↦ ρ.map (fun x : ℝ ↦ -x)) (hscale r hr)
    rw [Measure.map_smul _ measurable_neg.aemeasurable] at hm
    calc
      ENNReal.ofReal (r : ℝ) • μ = (ν.map (((r : ℝ) ^ p⁻¹) • ·)).map (fun x : ℝ ↦ -x) := hm
      _ = μ.map (((r : ℝ) ^ p⁻¹) • ·) := by
        rw [Measure.map_map measurable_neg (by fun_prop), Measure.map_map (by fun_prop) measurable_neg]
        apply Measure.map_congr
        filter_upwards with x
        simp [mul_comm]
  obtain ⟨cneg, hnegμ⟩ := exists_restrict_Ioi_stable hμ hp hμscale
  have hneg : ν.restrict (Set.Iio 0) = (stableLevyMeasure p 0 cneg).restrict (Set.Iio 0) := by
    have hm := congrArg (fun ρ : Measure ℝ ↦ ρ.map (fun x : ℝ ↦ -x)) hnegμ
    rw [map_neg_restrict_Ioi] at hm
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 := by
      ext x
      simp
    calc
      ν.restrict (Set.Iio 0) = ((stableLevyMeasure p cneg 0).restrict (Set.Ioi 0)).map
        (fun x : ℝ ↦ -x) := hm
      _ = ((stableLevyMeasure p cneg 0).map (fun x : ℝ ↦ -x)).restrict (Set.Iio 0) := by
        have hr := Measure.restrict_map (μ := stableLevyMeasure p cneg 0) (f := fun x : ℝ ↦ -x)
          measurable_neg (s := Set.Iio 0) measurableSet_Iio
        have hpre' : (fun x : ℝ ↦ -x) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by
          ext x
          simp
        rw [hpre'] at hr
        exact hr.symm
      _ = (stableLevyMeasure p 0 cneg).restrict (Set.Iio 0) := by
        rw [stableLevyMeasure_map_neg hp]
  have hpos' : ν.restrict (Set.Ioi 0) = (stableLevyMeasure p cpos cneg).restrict (Set.Ioi 0) :=
    hpos.trans (stableLevyMeasure_restrict_pos p cpos cneg)
  have hneg' : ν.restrict (Set.Iio 0) = (stableLevyMeasure p cpos cneg).restrict (Set.Iio 0) :=
    hneg.trans (stableLevyMeasure_restrict_neg p cpos cneg)
  have hzero : ν.restrict {0} = (stableLevyMeasure p cpos cneg).restrict {0} := by
    rw [Measure.restrict_singleton, Measure.restrict_singleton, hν.zero,
      stableLevyMeasure_singleton_zero]
  have hcover : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x < 0
    · exact Or.inl hx
    · by_cases hx0 : x = 0
      · exact Or.inr (Or.inl hx0)
      · exact Or.inr (Or.inr (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)))
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi] at hx hx'
    rcases hx' with rfl | hx'
    · exact (lt_irrefl 0 hx).elim
    · exact (lt_asymm hx hx').elim
  have hdisj' : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (lt_irrefl 0 hx').elim
  have hsplit (μ : Measure ℝ) :
      μ.restrict (Set.Iio 0) + μ.restrict {0} + μ.restrict (Set.Ioi 0) = μ := by
    calc
      μ.restrict (Set.Iio 0) + μ.restrict {0} + μ.restrict (Set.Ioi 0) =
          μ.restrict (Set.Iio 0) + (μ.restrict {0} + μ.restrict (Set.Ioi 0)) := add_assoc _ _ _
      _ = μ.restrict (Set.Iio 0) + μ.restrict ({0} ∪ Set.Ioi 0) := by
        rw [Measure.restrict_union hdisj' measurableSet_Ioi]
      _ = μ.restrict (Set.Iio 0 ∪ ({0} ∪ Set.Ioi 0)) := by
        rw [Measure.restrict_union hdisj ((measurableSet_singleton 0).union measurableSet_Ioi)]
      _ = μ := by rw [hcover, Measure.restrict_univ]
  refine ⟨cpos, cneg, ?_⟩
  calc
    ν = ν.restrict (Set.Iio 0) + ν.restrict {0} + ν.restrict (Set.Ioi 0) := (hsplit ν).symm
    _ = (stableLevyMeasure p cpos cneg).restrict (Set.Iio 0) +
        (stableLevyMeasure p cpos cneg).restrict {0} +
          (stableLevyMeasure p cpos cneg).restrict (Set.Ioi 0) := by rw [hneg', hzero, hpos']
    _ = stableLevyMeasure p cpos cneg := hsplit _

private lemma measure_scale_toEuclideanOne_iff {ν : Measure ℝ} {r s : ℝ} :
    ENNReal.ofReal r • ν.map toEuclideanOne = (ν.map toEuclideanOne).map (s • ·) ↔
      ENNReal.ofReal r • ν = ν.map (s • ·) := by
  constructor
  · intro h
    apply measurableEmbedding_toEuclideanOne.map_injective
    calc
      (ENNReal.ofReal r • ν).map toEuclideanOne = ENNReal.ofReal r • ν.map toEuclideanOne :=
        Measure.map_smul _ continuous_toEuclideanOne.measurable.aemeasurable
      _ = (ν.map toEuclideanOne).map (s • ·) := h
      _ = (ν.map (s • ·)).map toEuclideanOne := by
        rw [Measure.map_map continuous_toEuclideanOne.measurable (by fun_prop),
          Measure.map_map (by fun_prop) continuous_toEuclideanOne.measurable]
        apply Measure.map_congr
        filter_upwards with x
        simp only [Function.comp_apply]
        exact (map_smul realToEuclidean s x).symm
  · intro h
    calc
      ENNReal.ofReal r • ν.map toEuclideanOne = (ENNReal.ofReal r • ν).map toEuclideanOne :=
        (Measure.map_smul _ continuous_toEuclideanOne.measurable.aemeasurable).symm
      _ = (ν.map (s • ·)).map toEuclideanOne := congrArg (Measure.map toEuclideanOne) h
      _ = (ν.map toEuclideanOne).map (s • ·) := by
        rw [Measure.map_map continuous_toEuclideanOne.measurable (by fun_prop),
          Measure.map_map (by fun_prop) continuous_toEuclideanOne.measurable]
        apply Measure.map_congr
        filter_upwards with x
        simp only [Function.comp_apply]
        exact map_smul realToEuclidean s x

private lemma eq_two_of_cov_scale {a p : ℝ} (hp : 0 < p) (ha : a ≠ 0)
    (hscale : ∀ r : ℝ≥0, 0 < r → (r : ℝ) * a = ((r : ℝ) ^ p⁻¹) ^ 2 * a) : p = 2 := by
  have hs := hscale 2 (by norm_num)
  have hs2 : ((2 : ℝ) ^ p⁻¹) ^ 2 = 2 := by
    exact (mul_right_cancel₀ ha hs).symm
  have hlog := congrArg Real.log hs2
  rw [Real.log_pow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hpinv : p⁻¹ = 1 / 2 := by
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num at hlog
    nlinarith
  field_simp [hp.ne'] at hpinv
  linarith

/-- [kallenberg2021], Corollary 16.11 (i) and (ii): let `X` be a real Lévy process with
characteristics `(a, b, ν)`, where `a` is the variance of the Gaussian part, such that `X_1` is not
almost surely constant, and let `p > 0`. Then `X` is weakly `p`-stable iff either `p = 2` and
`ν = 0`, or `p < 2`, `a = 0` and `ν` has the density `c₊ x^{-p-1}` on `(0, ∞)` and `c₋ |x|^{-p-1}`
on `(-∞, 0)`, for some `c₊, c₋ ≥ 0`. -/
theorem isWeaklyStable_iff_of_isLevyProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c)
    {a : ℝ≥0} {b : ℝ} {ν : Measure ℝ} (hchar : HasRealCharacteristics (P.map (X 1)) a b ν)
    {p : ℝ} (hp : 0 < p) :
    IsWeaklyStable X p P ↔
      p = 2 ∧ ν = 0 ∨ p < 2 ∧ a = 0 ∧ ∃ cpos cneg : ℝ≥0, ν = stableLevyMeasure p cpos cneg := by
  obtain ⟨T, hcovT, hdriftT, hlevyT, hT₀⟩ := hchar
  have hmap : P.map (fun ω ↦ toEuclideanOne (X 1 ω)) = (P.map (X 1)).map toEuclideanOne := by
    rw [Measure.map_map continuous_toEuclideanOne.measurable (hXm 1)]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ rfl)
  have hT : HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) T := by
    rw [hmap]
    exact hT₀
  have hν : ν.IsLevyMeasure := isLevyMeasure_of_map_toEuclideanOne (hlevyT ▸ T.isLevyMeasure)
  have hreal : IsWeaklyStable X p P ↔ ∀ r : ℝ≥0, 0 < r →
      (r : ℝ) * (a : ℝ) = ((r : ℝ) ^ p⁻¹) ^ 2 * (a : ℝ) ∧
        ENNReal.ofReal (r : ℝ) • ν = ν.map (((r : ℝ) ^ p⁻¹) • ·) := by
    rw [isWeaklyStable_iff_scale hXm hX hT]
    apply forall_congr'
    intro r
    apply imp_congr_right
    intro _
    constructor
    · rintro ⟨hc, hμ⟩
      have hm := congrFun (congrFun hc 0) 0
      refine ⟨?_, measure_scale_toEuclideanOne_iff.mp (hlevyT ▸ hμ)⟩
      calc
        (r : ℝ) * (a : ℝ) = (r : ℝ) * T.cov 0 0 := by rw [hcovT]
        _ = ((r : ℝ) • T.cov) 0 0 := rfl
        _ = (((r : ℝ) ^ p⁻¹) ^ 2 • T.cov) 0 0 := hm
        _ = ((r : ℝ) ^ p⁻¹) ^ 2 * T.cov 0 0 := rfl
        _ = ((r : ℝ) ^ p⁻¹) ^ 2 * (a : ℝ) := by rw [hcovT]
    · rintro ⟨hc, hμ⟩
      refine ⟨?_, hlevyT ▸ measure_scale_toEuclideanOne_iff.mpr hμ⟩
      ext i j
      fin_cases i
      fin_cases j
      calc
        ((r : ℝ) • T.cov) 0 0 = (r : ℝ) * T.cov 0 0 := rfl
        _ = (r : ℝ) * (a : ℝ) := by rw [hcovT]
        _ = ((r : ℝ) ^ p⁻¹) ^ 2 * (a : ℝ) := hc
        _ = ((r : ℝ) ^ p⁻¹) ^ 2 * T.cov 0 0 := by rw [hcovT]
        _ = (((r : ℝ) ^ p⁻¹) ^ 2 • T.cov) 0 0 := rfl
  have hnondeg : ¬(a = 0 ∧ ν = 0) := by
    rintro ⟨ha, hν0⟩
    apply hnd
    have hleft : IsProbabilityMeasure (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) := by
      constructor
      change (P.map (toEuclideanOne ∘ X 1)) Set.univ = 1
      rw [Measure.map_apply (continuous_toEuclideanOne.measurable.comp (hXm 1)) MeasurableSet.univ]
      simp
    have hdirac : P.map (fun ω ↦ toEuclideanOne (X 1 ω)) = Measure.dirac (toEuclideanOne b) := by
      apply Measure.ext_of_charFun
      funext u
      rw [charFun_eq_cexp_levyExponent hT u, charFun_dirac]
      congr 1
      simp [levyExponent, ha, hν0, hcovT, hdriftT, hlevyT, real_inner_comm]
    have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
      (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    have hrealLaw : P.map (X 1) = Measure.dirac b := by
      have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ.map (fun u ↦ u 0)) hdirac
      rw [hmap, Measure.map_map hcoord continuous_toEuclideanOne.measurable, Measure.map_dirac' hcoord] at hm
      have hid : ((fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) ∘ toEuclideanOne) = id := by
        funext x
        exact toEuclideanOne_apply x
      rw [hid, Measure.map_id] at hm
      exact hm
    exact ⟨b, HasLaw.ae_eq_of_dirac ⟨(hXm 1).aemeasurable, hrealLaw⟩⟩
  constructor
  · intro hW
    have hs := hreal.mp hW
    by_cases hν0 : ν = 0
    · left
      have ha : a ≠ 0 := by
        intro ha
        exact hnondeg ⟨ha, hν0⟩
      have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      exact ⟨eq_two_of_cov_scale hp haR (fun r hr ↦ (hs r hr).1), hν0⟩
    · right
      obtain ⟨cpos, cneg, hstable⟩ := exists_stableLevyMeasure_of_scale hν hp
        (fun r hr ↦ (hs r hr).2)
      have hc : 0 < cpos ∨ 0 < cneg := by
        by_contra hn
        push Not at hn
        have hcp : cpos = 0 := le_antisymm hn.1 (zero_le : 0 ≤ cpos)
        have hcn : cneg = 0 := le_antisymm hn.2 (zero_le : 0 ≤ cneg)
        apply hν0
        rw [hstable, hcp, hcn]
        exact stableLevyMeasure_zero_zero p
      have hp2 : p < 2 := ((isLevyMeasure_stableLevyMeasure_iff p hc).mp (hstable ▸ hν)).2
      have ha0 : a = 0 := by
        by_contra ha
        have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
        have hp2eq := eq_two_of_cov_scale hp haR (fun r hr ↦ (hs r hr).1)
        linarith
      exact ⟨hp2, ha0, cpos, cneg, hstable⟩
  · rintro (⟨rfl, hν0⟩ | ⟨_hp2, rfl, cpos, cneg, hstable⟩)
    · apply hreal.mpr
      intro r hr
      have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
      constructor
      · have hs2 : ((r : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 = (r : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrR.le]
          norm_num
        rw [hs2]
      · rw [hν0]
        simp
    · apply hreal.mpr
      intro r hr
      constructor
      · simp
      · rw [hstable]
        exact smul_stableLevyMeasure hp cpos cneg hr

end Kallenberg.Internal.LevyProcesses
