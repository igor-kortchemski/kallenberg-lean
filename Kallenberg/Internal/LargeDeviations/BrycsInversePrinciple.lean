/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationExtendedReals
public import Kallenberg.Internal.LargeDeviations.WeakPrincipleTightness

/-! # Auxiliary results: Bryc's inverse principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

section CumulantBounds

private lemma cumulantFunctional_le_of_forall_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} {b : ℝ} (hb : ∀ x, f x ≤ b) :
    cumulantFunctional μ f ≤ (b : EReal) := by
  rw [cumulantFunctional]
  have h1 : (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.ofReal (Real.exp b) := by
    calc
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ∫⁻ _, ENNReal.ofReal (Real.exp b) ∂μ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact Real.exp_le_exp.2 (hb x)
      _ = ENNReal.ofReal (Real.exp b) * μ Set.univ := lintegral_const _
      _ = ENNReal.ofReal (Real.exp b) := by rw [measure_univ, mul_one]
  calc
    ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) ≤ ENNReal.log (ENNReal.ofReal (Real.exp b)) :=
      ENNReal.log_le_log h1
    _ = (b : EReal) := by rw [ENNReal.log_ofReal_of_pos (Real.exp_pos b), Real.log_exp]

private lemma le_cumulantFunctional_of_forall_le {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} {a : ℝ} (ha : ∀ x, a ≤ f x) :
    (a : EReal) ≤ cumulantFunctional μ f := by
  rw [cumulantFunctional]
  have h1 : ENNReal.ofReal (Real.exp a) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
    calc
      ENNReal.ofReal (Real.exp a) = ENNReal.ofReal (Real.exp a) * μ Set.univ := by rw [measure_univ, mul_one]
      _ = ∫⁻ _, ENNReal.ofReal (Real.exp a) ∂μ := (lintegral_const _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact Real.exp_le_exp.2 (ha x)
  calc
    (a : EReal) = ENNReal.log (ENNReal.ofReal (Real.exp a)) := by
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos a), Real.log_exp]
    _ ≤ ENNReal.log (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) := ENNReal.log_le_log h1

private lemma cumulantFunctional_zero {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] :
    cumulantFunctional μ (fun _ : S => (0 : ℝ)) = 0 := by
  rw [cumulantFunctional]
  have h : (fun x : S => ENNReal.ofReal (Real.exp ((fun _ : S => (0 : ℝ)) x))) = fun _ => (1 : ℝ≥0∞) := by
    funext x
    simp
  rw [h, lintegral_one, measure_univ, ENNReal.log_one]

private lemma mul_cumulantFunctional_le_norm {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (f : S →ᵇ ℝ) :
    (e : EReal) * cumulantFunctional μ (fun x ↦ f x / e) ≤ (‖f‖ : EReal) := by
  have hb : ∀ x : S, f x / e ≤ ‖f‖ / e := fun x => div_le_div_of_nonneg_right (f.apply_le_norm x) he.le
  have h := cumulantFunctional_le_of_forall_le (μ := μ) (f := fun x => f x / e) (b := ‖f‖ / e) hb
  calc
    (e : EReal) * cumulantFunctional μ (fun x ↦ f x / e) ≤ (e : EReal) * ((‖f‖ / e : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left h (by exact_mod_cast he.le)
    _ = ((e * (‖f‖ / e) : ℝ) : EReal) := by rw [← EReal.coe_mul]
    _ = (‖f‖ : EReal) := by
      rw [mul_comm, div_mul_cancel₀ _ he.ne']

private lemma neg_norm_le_mul_cumulantFunctional {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {e : ℝ} (he : 0 < e) (f : S →ᵇ ℝ) :
    (-‖f‖ : EReal) ≤ (e : EReal) * cumulantFunctional μ (fun x ↦ f x / e) := by
  have ha : ∀ x : S, -‖f‖ / e ≤ f x / e := fun x => div_le_div_of_nonneg_right (f.neg_norm_le_apply x) he.le
  have h := le_cumulantFunctional_of_forall_le (μ := μ) (f := fun x => f x / e) (a := -‖f‖ / e) ha
  calc
    ((-‖f‖ : ℝ) : EReal) = (e : EReal) * ((-‖f‖ / e : ℝ) : EReal) := by
      rw [← EReal.coe_mul, mul_comm, div_mul_cancel₀ _ he.ne']
    _ ≤ (e : EReal) * cumulantFunctional μ (fun x ↦ f x / e) :=
      mul_le_mul_of_nonneg_left h (by exact_mod_cast he.le)

variable {ι S : Type*} [MeasurableSpace S] [TopologicalSpace S]
  {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
  {Λ : (S →ᵇ ℝ) → EReal}

private lemma tendsto_cumulantFunctional_limit_mem_Icc (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (f : S →ᵇ ℝ) : ((-‖f‖ : ℝ) : EReal) ≤ Λ f ∧ Λ f ≤ ((‖f‖ : ℝ) : EReal) := by
  have hle : ∀ᶠ i in l, (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i) ≤ (‖f‖ : EReal) :=
    (eventually_speed_pos hε).mono fun i hi => mul_cumulantFunctional_le_norm hi f
  have hge : ∀ᶠ i in l, (-‖f‖ : EReal) ≤ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i) :=
    (eventually_speed_pos hε).mono fun i hi => neg_norm_le_mul_cumulantFunctional hi f
  exact ⟨ge_of_tendsto (hΛ f) hge, le_of_tendsto (hΛ f) hle⟩

private lemma coe_toReal_cumulantFunctional_limit (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (f : S →ᵇ ℝ) : Λ f = ((Λ f).toReal : EReal) := by
  obtain ⟨hge, hle⟩ := tendsto_cumulantFunctional_limit_mem_Icc hε hΛ f
  refine (EReal.coe_toReal ?_ ?_).symm
  · intro htop
    rw [htop] at hle
    exact (not_le_of_gt (EReal.coe_lt_top ‖f‖)) hle
  · intro hbot
    rw [hbot] at hge
    exact (not_le_of_gt (EReal.bot_lt_coe (-‖f‖))) hge

private lemma cumulantFunctional_limit_zero
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f))) :
    Λ 0 = 0 := by
  have hfun : (fun i => (ε i : EReal) * cumulantFunctional (μ i) (fun x => ((0 : S →ᵇ ℝ) x) / ε i)) =
      fun _ => (0 : EReal) := by
    funext i
    have hcf : cumulantFunctional (μ i) (fun x => ((0 : S →ᵇ ℝ) x) / ε i) = 0 := by
      rw [show (fun x : S => ((0 : S →ᵇ ℝ) x) / ε i) = fun _ => (0 : ℝ) by funext x; simp]
      exact cumulantFunctional_zero (μ i)
    rw [hcf, mul_zero]
  have h0 : Tendsto (fun _ : ι => (0 : EReal)) l (𝓝 (Λ 0)) := by
    rw [← hfun]
    exact hΛ 0
  exact tendsto_nhds_unique h0 tendsto_const_nhds

end CumulantBounds

section Semicontinuity

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
  {Λ : (S →ᵇ ℝ) → EReal}

private lemma nonneg_legendreFenchel
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (x : S) : 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x := by
  unfold legendreFenchel
  have h0 := le_iSup (fun f : S →ᵇ ℝ => ((f x : ℝ) : EReal) - Λ f) (0 : S →ᵇ ℝ)
  have hval : (((0 : S →ᵇ ℝ) x : ℝ) : EReal) - Λ 0 = 0 := by
    simp [cumulantFunctional_limit_zero hΛ]
  rwa [hval] at h0

private lemma continuous_sub_cumulantFunctional_limit (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (f : S →ᵇ ℝ) : Continuous (fun x : S => ((f x : ℝ) : EReal) - Λ f) := by
  rw [coe_toReal_cumulantFunctional_limit hε hΛ f]
  have h : (fun x : S => ((f x : ℝ) : EReal) - ((Λ f).toReal : EReal)) =
      fun x => ((f x - (Λ f).toReal : ℝ) : EReal) := by
    funext x
    rw [EReal.coe_sub]
  rw [h]
  exact continuous_coe_real_ereal.comp (f.continuous.sub continuous_const)

private lemma lowerSemicontinuous_legendreFenchel (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f))) :
    LowerSemicontinuous (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ) := by
  unfold legendreFenchel
  exact lowerSemicontinuous_iSup fun f => (continuous_sub_cumulantFunctional_limit hε hΛ f).lowerSemicontinuous

private lemma lowerSemicontinuous_toENNReal_legendreFenchel (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f))) :
    LowerSemicontinuous fun x => (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have hset : (fun x : S => (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal) ⁻¹' Set.Iic y =
      (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ) ⁻¹' Set.Iic (y : EReal) := by
    ext x
    exact toENNReal_le_iff
  rw [hset]
  exact (lowerSemicontinuous_legendreFenchel hε hΛ).isClosed_preimage (y : EReal)

end Semicontinuity

section Cutoff

variable {S : Type*} [PseudoMetricSpace S]

private noncomputable def cutoff (x : S) (ρ : ℝ) (n : ℕ) (y : S) : ℝ :=
  - (n : ℝ) * min 1 (dist y x / ρ)

private lemma cutoff_self (x : S) (ρ : ℝ) (n : ℕ) : cutoff x ρ n x = 0 := by
  simp [cutoff]

private lemma cutoff_nonpos (x : S) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (y : S) : cutoff x ρ n y ≤ 0 := by
  have h1 : 0 ≤ dist y x / ρ := div_nonneg dist_nonneg hρ.le
  have h2 : 0 ≤ min 1 (dist y x / ρ) := le_min zero_le_one h1
  have h3 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    cutoff x ρ n y = -((n : ℝ) * min 1 (dist y x / ρ)) := by rw [cutoff, neg_mul]
    _ ≤ 0 := neg_nonpos.2 (mul_nonneg h3 h2)

private lemma cutoff_neg_n_le (x : S) (ρ : ℝ) (n : ℕ) (y : S) : -(n : ℝ) ≤ cutoff x ρ n y := by
  have h : (n : ℝ) * min 1 (dist y x / ρ) ≤ (n : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (min_le_left 1 _) (Nat.cast_nonneg n)
  rw [mul_one] at h
  calc
    -(n : ℝ) ≤ -((n : ℝ) * min 1 (dist y x / ρ)) := neg_le_neg h
    _ = cutoff x ρ n y := by rw [cutoff, neg_mul]

private lemma continuous_cutoff (x : S) (ρ : ℝ) (n : ℕ) : Continuous (cutoff x ρ n) := by
  have hdist : Continuous fun y : S => dist y x :=
    continuous_id.dist continuous_const
  have hmin : Continuous fun y : S => min (1 : ℝ) (dist y x / ρ) :=
    continuous_const.min (hdist.div_const ρ)
  change Continuous fun y : S => -(n : ℝ) * min 1 (dist y x / ρ)
  exact continuous_const.mul hmin

private lemma cutoff_eq_neg_n_of_not_mem_ball (x : S) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) {y : S}
    (hy : y ∉ Metric.ball x ρ) : cutoff x ρ n y = -(n : ℝ) := by
  have h : ¬ (dist y x < ρ) := by simpa [Metric.mem_ball] using hy
  have hd : ρ ≤ dist y x := not_lt.1 h
  have h1 : 1 ≤ dist y x / ρ := (one_le_div hρ).2 hd
  have hmin : min 1 (dist y x / ρ) = 1 := min_eq_left h1
  simp [cutoff, hmin]

private noncomputable def cutoff_boundedContinuousFunction (x : S) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (cutoff x ρ n) (continuous_cutoff x ρ n) (n : ℝ) (by
    intro y
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨cutoff_neg_n_le x ρ n y, (cutoff_nonpos x hρ n y).trans (Nat.cast_nonneg n)⟩)

private lemma cutoff_boundedContinuousFunction_apply (x : S) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (y : S) :
    cutoff_boundedContinuousFunction x hρ n y = cutoff x ρ n y := by
  rw [cutoff_boundedContinuousFunction, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

end Cutoff

section Integrals

private lemma lintegral_exp_le_of_bounds {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {G : Set S} (hG : MeasurableSet G) {n : ℕ} {e : ℝ} (he : 0 < e) {g : S → ℝ}
    (hg_nonpos : ∀ y, g y ≤ 0) (hg_off : ∀ y ∉ G, g y = -(n : ℝ)) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (g y / e)) ∂μ ≤
      μ G + ENNReal.ofReal (Real.exp (-(n : ℝ) / e)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(n : ℝ) / e))
  have hpoint : ∀ y : S, ENNReal.ofReal (Real.exp (g y / e)) ≤
      G.indicator (1 : S → ℝ≥0∞) y + c := by
    intro y
    by_cases hy : y ∈ G
    · have hle : g y / e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hg_nonpos y) he.le
      have hexp : Real.exp (g y / e) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.2 hle
      have h1 : ENNReal.ofReal (Real.exp (g y / e)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal hexp
      rw [Set.indicator_of_mem hy]
      exact h1.trans (le_add_right le_rfl)
    · have hcut : g y = -(n : ℝ) := hg_off y hy
      have hc : ENNReal.ofReal (Real.exp (g y / e)) = c := by simp [c, hcut]
      rw [Set.indicator_of_notMem hy, zero_add]
      exact le_of_eq hc
  calc
    (∫⁻ y, ENNReal.ofReal (Real.exp (g y / e)) ∂μ)
      ≤ ∫⁻ y, G.indicator (1 : S → ℝ≥0∞) y + c ∂μ := lintegral_mono hpoint
    _ = ∫⁻ y, G.indicator (1 : S → ℝ≥0∞) y ∂μ + ∫⁻ _, c ∂μ :=
        lintegral_add_left (Measurable.indicator measurable_const hG) (fun _ => c)
    _ = μ G + c * μ Set.univ := by rw [lintegral_indicator_one hG, lintegral_const]
    _ = μ G + c := by rw [measure_univ, mul_one]

end Integrals

section LiminfEstimate

private lemma frequently_lt_exp_of_liminf_lt {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {a : ι → ℝ≥0∞}
    (hε : Tendsto ε l (𝓝[>] 0)) {r : ℝ}
    (h : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l < (r : EReal)) :
    ∃ᶠ i in l, 0 < ε i ∧ a i < ENNReal.ofReal (Real.exp (r / ε i)) := by
  have hnot : ¬ ((r : EReal) ≤ liminf (fun i ↦ (ε i : EReal) * ENNReal.log (a i)) l) :=
    not_le_of_gt h
  rw [le_liminf_mul_log_iff hε] at hnot
  push Not at hnot
  obtain ⟨s, hsr, hfreq⟩ := hnot
  have hsr' : s < r := EReal.coe_lt_coe_iff.1 hsr
  have hfreq' : ∃ᶠ i in l, a i < ENNReal.ofReal (Real.exp (s / ε i)) := by
    simpa using hfreq
  refine (hfreq'.and_eventually (eventually_speed_pos hε)).mono fun i hi => ?_
  obtain ⟨hlt, hpos⟩ := hi
  refine ⟨hpos, hlt.trans_le ?_⟩
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hsr'.le hpos.le))

private lemma cumulantFunctional_limit_le_max_liminf
    {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}
    [∀ i, IsProbabilityMeasure (μ i)] {Λ : (S →ᵇ ℝ) → EReal}
    (hε : Tendsto ε l (𝓝[>] 0))
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    {G : Set S} {g : S →ᵇ ℝ} {n : ℕ}
    (hint : ∀ i, 0 < ε i → ∫⁻ y, ENNReal.ofReal (Real.exp (g y / ε i)) ∂μ i ≤
      μ i G + ENNReal.ofReal (Real.exp (-(n : ℝ) / ε i))) :
    Λ g ≤ max (liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l) ((-(n : ℝ) : ℝ) : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
  have hLr : liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l < (r : EReal) :=
    lt_of_le_of_lt (le_max_left _ _) hr
  have hnr : ((-(n : ℝ) : ℝ) : EReal) < (r : EReal) :=
    lt_of_le_of_lt (le_max_right _ _) hr
  have hnr' : -(n : ℝ) < r := EReal.coe_lt_coe_iff.1 hnr
  by_contra hnot
  rw [not_le] at hnot
  obtain ⟨r₁, hr1, hr1Λ⟩ := EReal.lt_iff_exists_real_btwn.1 hnot
  have hfreq : ∃ᶠ i in l, 0 < ε i ∧ μ i G < ENNReal.ofReal (Real.exp (r / ε i)) :=
    frequently_lt_exp_of_liminf_lt hε hLr
  have hev_gt : ∀ᶠ i in l, (r₁ : EReal) < (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ g x / ε i) :=
    (hΛ g).eventually (Ioi_mem_nhds hr1Λ)
  have hev_lim : ∀ᶠ i in l, ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal) < (r₁ : EReal) := by
    have hε0 : Tendsto (fun i => ε i) l (𝓝 0) := hε.mono_right nhdsWithin_le_nhds
    have h1 : Tendsto (fun i => ε i * Real.log 2) l (𝓝 0) := by
      simpa using hε0.mul_const (Real.log 2)
    have hreal : Tendsto (fun i => ε i * Real.log 2 + r) l (𝓝 r) := by
      simpa using h1.add tendsto_const_nhds
    have h3 : Tendsto (fun i => ((ε i * Real.log 2 + r : ℝ) : EReal)) l (𝓝 (r : EReal)) :=
      (continuous_coe_real_ereal.tendsto r).comp hreal
    have h3' : Tendsto (fun i => ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal)) l (𝓝 (r : EReal)) := by
      simpa only [EReal.coe_add] using h3
    exact h3'.eventually (Iio_mem_nhds hr1)
  obtain ⟨i, ⟨hi_pos, hi_G⟩, hi_gt, hi_lim⟩ :=
    (hfreq.and_eventually (hev_gt.and hev_lim)).exists
  have htwo : ∫⁻ y, ENNReal.ofReal (Real.exp (g y / ε i)) ∂μ i ≤
      (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r / ε i)) := by
    have hneg : ENNReal.ofReal (Real.exp (-(n : ℝ) / ε i)) < ENNReal.ofReal (Real.exp (r / ε i)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right hnr' hi_pos)
    have hsum : μ i G + ENNReal.ofReal (Real.exp (-(n : ℝ) / ε i)) <
        ENNReal.ofReal (Real.exp (r / ε i)) + ENNReal.ofReal (Real.exp (r / ε i)) :=
      ENNReal.add_lt_add hi_G hneg
    calc
      ∫⁻ y, ENNReal.ofReal (Real.exp (g y / ε i)) ∂μ i
        ≤ μ i G + ENNReal.ofReal (Real.exp (-(n : ℝ) / ε i)) := hint i hi_pos
      _ ≤ ENNReal.ofReal (Real.exp (r / ε i)) + ENNReal.ofReal (Real.exp (r / ε i)) := le_of_lt hsum
      _ = (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r / ε i)) := (two_mul _).symm
  have hlog2 : ENNReal.log (2 : ℝ≥0∞) = (Real.log 2 : EReal) := by
    rw [← ENNReal.ofReal_ofNat 2, ENNReal.log_ofReal_of_pos (by norm_num)]
  have hlogexp : ENNReal.log (ENNReal.ofReal (Real.exp (r / ε i))) = ((r / ε i : ℝ) : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hcf_le : cumulantFunctional (μ i) (fun x ↦ g x / ε i) ≤
      (Real.log 2 : EReal) + ((r / ε i : ℝ) : EReal) := by
    calc
      cumulantFunctional (μ i) (fun x ↦ g x / ε i)
        = ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (g y / ε i)) ∂μ i) := rfl
      _ ≤ ENNReal.log ((2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (r / ε i))) := ENNReal.log_le_log htwo
      _ = ENNReal.log (2 : ℝ≥0∞) + ENNReal.log (ENNReal.ofReal (Real.exp (r / ε i))) := ENNReal.log_mul_add
      _ = (Real.log 2 : EReal) + ((r / ε i : ℝ) : EReal) := by rw [hlog2, hlogexp]
  have he_nonneg : (0 : EReal) ≤ (ε i : EReal) := by exact_mod_cast hi_pos.le
  have hdistrib : (ε i : EReal) * ((Real.log 2 : EReal) + ((r / ε i : ℝ) : EReal)) =
      ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal) := by
    calc
      (ε i : EReal) * ((Real.log 2 : EReal) + ((r / ε i : ℝ) : EReal))
        = (ε i : EReal) * (Real.log 2 : EReal) + (ε i : EReal) * ((r / ε i : ℝ) : EReal) := by
          rw [EReal.left_distrib_of_nonneg_of_ne_top he_nonneg (EReal.coe_lt_top (ε i)).ne]
      _ = ((ε i * Real.log 2 : ℝ) : EReal) + ((ε i * (r / ε i) : ℝ) : EReal) := by
          rw [EReal.coe_mul, EReal.coe_mul]
      _ = ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal) := by
          congr 1
          rw [mul_comm, div_mul_cancel₀ _ hi_pos.ne']
  have hfinal : (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ g x / ε i) ≤
      ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal) := by
    calc
      (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ g x / ε i)
        ≤ (ε i : EReal) * ((Real.log 2 : EReal) + ((r / ε i : ℝ) : EReal)) :=
          mul_le_mul_of_nonneg_left hcf_le he_nonneg
      _ = ((ε i * Real.log 2 : ℝ) : EReal) + (r : EReal) := hdistrib
  exact not_lt_of_ge (hfinal.trans hi_lim.le) hi_gt

end LiminfEstimate

section UpperBound

private lemma measure_le_exp_mul_lintegral {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {f : S → ℝ} {a δ e : ℝ} (he : 0 < e) (hU : MeasurableSet {y : S | a - δ < f y}) :
    μ {y : S | a - δ < f y} ≤ ENNReal.ofReal (Real.exp (-(a - δ) / e)) *
      ∫⁻ y, ENNReal.ofReal (Real.exp (f y / e)) ∂μ := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(a - δ) / e))
  have hpoint : ∀ y : S, ({y : S | a - δ < f y}.indicator (1 : S → ℝ≥0∞)) y ≤
      c * ENNReal.ofReal (Real.exp (f y / e)) := by
    intro y
    by_cases hy : a - δ < f y
    · have hind : ({y : S | a - δ < f y}.indicator (1 : S → ℝ≥0∞)) y = 1 := by
        simpa using Set.indicator_of_mem (show y ∈ {y : S | a - δ < f y} from hy) (1 : S → ℝ≥0∞)
      rw [hind]
      have hprod : c * ENNReal.ofReal (Real.exp (f y / e)) =
          ENNReal.ofReal (Real.exp ((f y - (a - δ)) / e)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 1
        field_simp [he.ne']
        ring_nf
      rw [hprod]
      have hexp : 1 ≤ Real.exp ((f y - (a - δ)) / e) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.2 (div_nonneg (by linarith) he.le)
      simpa using ENNReal.ofReal_le_ofReal hexp
    · have hind : ({y : S | a - δ < f y}.indicator (1 : S → ℝ≥0∞)) y = 0 := by
        simpa using Set.indicator_of_notMem (show y ∉ {y : S | a - δ < f y} from hy) (1 : S → ℝ≥0∞)
      rw [hind]
      exact zero_le
  calc
    μ {y : S | a - δ < f y} = ∫⁻ y, ({y : S | a - δ < f y}.indicator (1 : S → ℝ≥0∞)) y ∂μ :=
      (lintegral_indicator_one hU).symm
    _ ≤ ∫⁻ y, c * ENNReal.ofReal (Real.exp (f y / e)) ∂μ := lintegral_mono hpoint
    _ = c * ∫⁻ y, ENNReal.ofReal (Real.exp (f y / e)) ∂μ :=
      lintegral_const_mul' c _ ENNReal.ofReal_ne_top

private lemma limsup_mul_log_measure_le_of_isCompact_legendreFenchel
    {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot]
    (hε : Tendsto ε l (𝓝[>] 0))
    {Λ : (S →ᵇ ℝ) → EReal}
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (hI_nonneg : ∀ x, 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x)
    {K : Set S} (hK : IsCompact K) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i K)) l ≤
      -((⨅ x ∈ K, (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal : ℝ≥0∞) : EReal) := by
  let I' : S → EReal := fun x => legendreFenchel (fun (f : S →ᵇ ℝ) x => f x) Λ x
  let I : S → ℝ≥0∞ := fun x => (I' x).toENNReal
  let m : ℝ≥0∞ := ⨅ x ∈ K, I x
  refine EReal.le_of_forall_lt_iff_le.1 fun r hr => ?_
  apply limsup_mul_log_measure_le_of_isCompact hε hK
  intro x hxK
  have hm_gt : ((-r : ℝ) : EReal) < (m : EReal) := by
    have hneg : -((m : ℝ≥0∞) : EReal) < -((-r : ℝ) : EReal) := by
      rw [EReal.coe_neg, neg_neg]
      exact hr
    exact EReal.neg_lt_neg_iff.1 hneg
  have hm_le : m ≤ I x := iInf₂_le x hxK
  have hIr : ((-r : ℝ) : EReal) < I' x := by
    calc
      ((-r : ℝ) : EReal) < (m : EReal) := hm_gt
      _ ≤ (I x : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.2 hm_le
      _ = I' x := EReal.coe_toENNReal (hI_nonneg x)
  unfold I' at hIr
  obtain ⟨f, hfr⟩ := lt_iSup_iff.1 hIr
  let b : ℝ := (Λ f).toReal
  have hb_eq : Λ f = (b : EReal) := coe_toReal_cumulantFunctional_limit hε hΛ f
  have hD : -r < f x - b := by
    have hfr' : ((-r : ℝ) : EReal) < ((f x - b : ℝ) : EReal) := by
      simpa only [hb_eq, EReal.coe_sub] using hfr
    exact EReal.coe_lt_coe_iff.1 hfr'
  let δ : ℝ := (f x - b + r) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  let U : Set S := {y : S | f x - δ < f y}
  have hU_open : IsOpen U := isOpen_Ioi.preimage f.continuous
  have hxU : x ∈ U := by
    dsimp [U]
    linarith
  refine ⟨U, hU_open.mem_nhds hxU, ?_⟩
  have hlim : Tendsto (fun i => (ε i : EReal) * cumulantFunctional (μ i) (fun y => f y / ε i)) l (𝓝 (b : EReal)) := by
    rw [← hb_eq]
    exact hΛ f
  have hbδ : (b : EReal) < ((b + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
  have hev_laplace : ∀ᶠ i in l, (ε i : EReal) * cumulantFunctional (μ i) (fun y => f y / ε i) < ((b + δ : ℝ) : EReal) :=
    hlim.eventually (Iio_mem_nhds hbδ)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  refine limsup_mul_log_le_of_eventually_le hε (C := 1) (by norm_num) ?_
  filter_upwards [eventually_speed_pos hε, hev_laplace] with i hi_pos hi_laplace
  have hmarkov : μ i U ≤ ENNReal.ofReal (Real.exp (-(f x - δ) / ε i)) *
      ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i :=
    measure_le_exp_mul_lintegral (μ := μ i) (f := fun y => f y) (a := f x) (δ := δ) hi_pos hU_meas
  have hint_lt : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i <
      ENNReal.ofReal (Real.exp ((b + δ) / ε i)) := by
    have hlog_lt : (ε i : EReal) * ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i) <
        ((b + δ : ℝ) : EReal) := by
      simpa only [cumulantFunctional] using hi_laplace
    exact (mul_log_lt_iff hi_pos).1 hlog_lt
  have hint_le : ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i ≤
      ENNReal.ofReal (Real.exp ((b + δ) / ε i)) := le_of_lt hint_lt
  have hbound : μ i U ≤ ENNReal.ofReal (Real.exp (r / ε i)) := by
    calc
      μ i U ≤ ENNReal.ofReal (Real.exp (-(f x - δ) / ε i)) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i := hmarkov
      _ ≤ ENNReal.ofReal (Real.exp (-(f x - δ) / ε i)) *
          ENNReal.ofReal (Real.exp ((b + δ) / ε i)) :=
        mul_le_mul_right hint_le _
      _ = ENNReal.ofReal (Real.exp (r / ε i)) := by
        have hexp_eq : -(f x - δ) / ε i + (b + δ) / ε i = r / ε i := by
          have hδ' : 2 * δ = f x - b + r := by dsimp [δ]; ring
          field_simp [hi_pos.ne']
          linarith
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hexp_eq]
  simpa using hbound

end UpperBound

section LowerBound

private lemma le_liminf_of_isOpen_legendreFenchel
    {ι S : Type*} [TopologicalSpace S] [MetrizableSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} [∀ i, IsProbabilityMeasure (μ i)]
    (hε : Tendsto ε l (𝓝[>] 0))
    {Λ : (S →ᵇ ℝ) → EReal}
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f)))
    (hI_nonneg : ∀ x, 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x)
    {G : Set S} (hG : IsOpen G) :
    -((⨅ x ∈ G, (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l := by
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  let I' : S → EReal := fun x => legendreFenchel (fun (f : S →ᵇ ℝ) x => f x) Λ x
  let I : S → ℝ≥0∞ := fun x => (I' x).toENNReal
  let L : EReal := liminf (fun i => (ε i : EReal) * ENNReal.log (μ i G)) l
  change -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) ≤ L
  rw [neg_iInf_mem_le_iff]
  intro x hxG
  by_cases htop : I x = ⊤
  · have hbot : -(I x : EReal) = ⊥ := by
      rw [htop, EReal.coe_ennreal_top, EReal.neg_top]
    rw [hbot]
    exact bot_le
  · obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hG x hxG
    have hIeq : (I x : EReal) = I' x := EReal.coe_toENNReal (hI_nonneg x)
    have hle_limit : ∀ n : ℕ, -(I x : EReal) ≤ Λ (cutoff_boundedContinuousFunction x hρ n) := by
      intro n
      have hsup : ((cutoff_boundedContinuousFunction x hρ n x : ℝ) : EReal) -
          Λ (cutoff_boundedContinuousFunction x hρ n) ≤ I' x := by
        change ((cutoff_boundedContinuousFunction x hρ n x : ℝ) : EReal) -
            Λ (cutoff_boundedContinuousFunction x hρ n) ≤
          ⨆ f : S →ᵇ ℝ, ((f x : ℝ) : EReal) - Λ f
        exact le_iSup (fun f : S →ᵇ ℝ => ((f x : ℝ) : EReal) - Λ f)
          (cutoff_boundedContinuousFunction x hρ n)
      have hx0 : (cutoff_boundedContinuousFunction x hρ n x : ℝ) = 0 := by
        rw [cutoff_boundedContinuousFunction_apply, cutoff_self]
      simp only [hx0, EReal.coe_zero, zero_sub] at hsup
      have h : -I' x ≤ -(-Λ (cutoff_boundedContinuousFunction x hρ n)) :=
        EReal.neg_le_neg_iff.2 hsup
      rw [neg_neg] at h
      rwa [hIeq]
    have hle_max : ∀ n : ℕ, Λ (cutoff_boundedContinuousFunction x hρ n) ≤
        max L ((-(n : ℝ) : ℝ) : EReal) := by
      intro n
      refine cumulantFunctional_limit_le_max_liminf hε hΛ ?_
      intro i hi_pos
      have hbounded : ∀ y : S, cutoff_boundedContinuousFunction x hρ n y ≤ 0 := by
        intro y
        rw [cutoff_boundedContinuousFunction_apply]
        exact cutoff_nonpos x hρ n y
      have hoff : ∀ y : S, y ∉ G → cutoff_boundedContinuousFunction x hρ n y = -(n : ℝ) := by
        intro y hyG
        rw [cutoff_boundedContinuousFunction_apply]
        exact cutoff_eq_neg_n_of_not_mem_ball x hρ n (fun hxy => hyG (hball hxy))
      exact lintegral_exp_le_of_bounds hG.measurableSet hi_pos hbounded hoff
    by_contra hnot
    rw [not_le] at hnot
    have hreal : (I x : EReal) = (((I x).toReal : ℝ) : EReal) := (EReal.coe_ennreal_toReal htop).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (I x).toReal
    have h_neg_n : ((-(n : ℝ) : ℝ) : EReal) < -(I x : EReal) := by
      rw [hreal, ← EReal.coe_neg]
      exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hlt : max L ((-(n : ℝ) : ℝ) : EReal) < -(I x : EReal) := max_lt hnot h_neg_n
    exact not_le_of_gt hlt ((hle_limit n).trans (hle_max n))

end LowerBound

section Bryc

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι}

/-- [kallenberg2021], Theorem 24.10 (ii), Bryc's inverse principle: under sequential exponential
tightness, convergence of the scaled cumulant functionals of bounded continuous functions identifies
the large deviation rate as their Legendre–Fenchel transform, which is nonnegative, lower
semicontinuous and good. -/
theorem hasLargeDeviationPrinciple_of_tendsto_mul_cumulantFunctional [MetrizableSpace S] [OpensMeasurableSpace S]
    [∀ i, IsProbabilityMeasure (μ i)] [l.NeBot] [l.IsCountablyGenerated] (hε : Tendsto ε l (𝓝[>] 0))
    (hμ : IsSequentiallyExponentiallyTight μ ε l) {Λ : (S →ᵇ ℝ) → EReal}
    (hΛ : ∀ f : S →ᵇ ℝ, Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l (𝓝 (Λ f))) :
    (∀ x, 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x) ∧
      HasLargeDeviationPrinciple μ ε l (fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal) ∧
      IsGoodRateFunction fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal := by
  have hI_nonneg : ∀ x, 0 ≤ legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x :=
    nonneg_legendreFenchel hΛ
  have hI_lsc : LowerSemicontinuous fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal :=
    lowerSemicontinuous_toENNReal_legendreFenchel hε hΛ
  have hweak : HasWeakLargeDeviationPrinciple μ ε l
      (fun x ↦ (legendreFenchel (fun (f : S →ᵇ ℝ) x ↦ f x) Λ x).toENNReal) :=
    ⟨hε,
      fun G hG => le_liminf_of_isOpen_legendreFenchel hε hΛ hI_nonneg hG,
      fun K hK => limsup_mul_log_measure_le_of_isCompact_legendreFenchel hε hΛ hI_nonneg hK⟩
  have hgood := isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak hμ hweak hI_lsc
  exact ⟨hI_nonneg, hgood.2, hgood.1⟩

end Bryc

end Kallenberg.Internal.LargeDeviations
