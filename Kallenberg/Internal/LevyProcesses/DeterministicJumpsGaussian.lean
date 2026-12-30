/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.BrownianCalculus.Completion

/-! # Processes with independent increments and non-random jumps are Gaussian

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-! ### Path facts for jumps and continuity -/

/-- A continuous real process with independent increments whose time sections are only almost
everywhere measurable still has Gaussian increments. -/
private theorem hasGaussianLaw_sub_of_hasIndepIncrements_ae [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, AEMeasurable (Y t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hY : HasIndepIncrements Y P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasGaussianLaw (fun ω ↦ Y t ω - Y s ω) P := by
  have hP : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  have h := Kallenberg.Internal.Brownian.hasGaussianLaw_sub_of_hasIndepIncrements (Ω := NullMeasurableSpace Ω P)
    (P := P.completion) (Y := Y) (fun t ↦ (hYm t).nullMeasurable.measurable') hcont
    (fun n t ht ↦ Kallenberg.Internal.BrownianCalculus.iIndepFun_completion_iff.2 (hY n t ht)) hst
  have hD : AEMeasurable (fun ω ↦ Y t ω - Y s ω) P := (hYm t).sub (hYm s)
  refine ⟨hD, ?_⟩
  rw [← Kallenberg.Internal.BrownianCalculus.map_completion_eq P hD]
  exact h.isGaussian_map

/-- A continuous process in `ℝᵈ` with independent increments and starting at `0` is Gaussian,
assuming only almost everywhere measurable time sections. -/
private theorem isGaussianProcess_of_hasIndepIncrements_ae [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (hX : HasIndepIncrements X P) :
    IsGaussianProcess X P := by
  refine hX.isGaussianProcess (fun t ↦ ⟨hXm t, isGaussian_of_isGaussian_map fun L ↦ ?_⟩) h0
  rw [AEMeasurable.map_map_of_aemeasurable (g := L) (f := X t) L.measurable.aemeasurable (hXm t)]
  have hLm : ∀ r, AEMeasurable (fun ω ↦ L (X r ω)) P := fun r =>
    L.measurable.comp_aemeasurable (hXm r)
  have hLcont : ∀ᵐ ω ∂P, Continuous fun r ↦ L (X r ω) := by
    filter_upwards [hcont] with ω hω using L.continuous.comp hω
  have hLind : HasIndepIncrements (fun r ω ↦ L (X r ω)) P := hX.map L
  have h := hasGaussianLaw_sub_of_hasIndepIncrements_ae hLm hLcont hLind (zero_le (a := t))
  have hGauss : IsGaussian (P.map fun ω ↦ L (X t ω) - L (X 0 ω)) := h.isGaussian_map
  have hEq : (fun ω ↦ L (X t ω) - L (X 0 ω)) =ᵐ[P] (L ∘ X t) := by
    filter_upwards [h0] with ω hω
    simp [hω]
  rw [Measure.map_congr hEq] at hGauss
  exact hGauss

/-- If a process with independent increments has a.s. deterministic jumps, the paths of its
symmetrization by two independent copies are continuous. -/
private lemma symmetrization_continuous [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {j : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t) :
    ∀ᵐ p ∂P.prod P, Continuous fun t => X t p.1 - X t p.2 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hcadlag,
    measurePreserving_snd.quasiMeasurePreserving.ae hcadlag,
    measurePreserving_fst.quasiMeasurePreserving.ae hj,
    measurePreserving_snd.quasiMeasurePreserving.ae hj] with p hp1cad hp2cad hp1j hp2j
  have hsub : IsCadlag fun t => X t p.1 - X t p.2 := hp1cad.sub hp2cad
  have hjump : ∀ t, pathJump (fun s => X s p.1 - X s p.2) t = 0 := fun t => by
    rw [pathJump_sub_of_isCadlag hp1cad hp2cad, hp1j t, hp2j t, sub_self]
  exact continuous_of_isCadlag_of_pathJump_eq_zero hsub hjump

/-- If a process with independent increments has a.s. deterministic jumps, its symmetrization by two
independent copies is a continuous process with independent increments, hence Gaussian. -/
private theorem symmetrization_isGaussianProcess [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) {j : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t) :
    IsGaussianProcess (fun t (p : Ω × Ω) => X t p.1 - X t p.2) (P.prod P) := by
  let Y : ℝ≥0 → Ω × Ω → EuclideanSpace ℝ (Fin d) := fun t p => X t p.1 - X t p.2
  have hYm : ∀ t, AEMeasurable (Y t) (P.prod P) := fun t =>
    ((hXm t).comp_fst).sub ((hXm t).comp_snd)
  have hY0 : ∀ᵐ p ∂P.prod P, Y 0 p = 0 := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hzero,
      measurePreserving_snd.quasiMeasurePreserving.ae hzero] with p hp1 hp2
    simp [Y, hp1, hp2]
  have hYcont : ∀ᵐ p ∂P.prod P, Continuous fun t => Y t p :=
    symmetrization_continuous hcadlag hj
  have hYindep : HasIndepIncrements Y (P.prod P) := hasIndepIncrements_sub_prod hXm hindep
  exact isGaussianProcess_of_hasIndepIncrements_ae hYm hY0 hYcont hYindep

/-- The variance of the symmetrization of a real random variable is twice its variance. -/
private lemma variance_symmetrization_eq [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : MemLp f 2 P) :
    Var[fun p : Ω × Ω => f p.1 - f p.2; P.prod P] = 2 * Var[f; P] := by
  have hfun : (fun p : Ω × Ω => f p.1 - f p.2) =
      fun p : Ω × Ω => f p.1 + (fun y => -f y) p.2 := by
    ext p
    simp only [sub_eq_add_neg]
  have hnegf : MemLp (fun y => -f y) 2 P := hf.neg
  rw [hfun, variance_add_prod hf hnegf, variance_fun_neg]
  ring

/-- If the difference of two independent copies of a real variable is square integrable, then the
variable itself is square integrable. -/
private lemma memLp_two_of_memLp_sub_prod [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : AEMeasurable f P) (hsub : MemLp (fun p : Ω × Ω => f p.1 - f p.2) 2 (P.prod P)) :
    MemLp f 2 P := by
  have hsq : Integrable (fun p : Ω × Ω => (f p.1 - f p.2) ^ 2) (P.prod P) :=
    (memLp_two_iff_integrable_sq hsub.aestronglyMeasurable).1 hsub
  have hae : ∀ᵐ y ∂P, Integrable (fun x => (f x - f y) ^ 2) P := hsq.prod_left_ae
  obtain ⟨y, hy⟩ := hae.exists
  have hmem_sub : MemLp (fun x => f x - f y) 2 P :=
    (memLp_two_iff_integrable_sq ((hf.sub_const (f y)).aestronglyMeasurable)).2 hy
  have hmem_const : MemLp (fun _ : Ω => f y) 2 P := memLp_const (f y)
  have hsum := hmem_sub.add hmem_const
  have hfun : ((fun x => f x - f y) + fun x => f y) = f := by
    ext x
    simp
  rwa [hfun] at hsum

/-- If the symmetrization of a process is Gaussian, every time section of the process is square
integrable. -/
private lemma memLp_of_symmetrization_isGaussianProcess [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hY : IsGaussianProcess (fun t (p : Ω × Ω) => X t p.1 - X t p.2) (P.prod P))
    (t : ℝ≥0) : MemLp (X t) 2 P := by
  have hcoord : ∀ i : Fin d, MemLp (fun ω => (X t ω) i) 2 P := by
    intro i
    have hYc := Kallenberg.Internal.Brownian.memLp_coord_of_isGaussianProcess hY t i
    have hYc' : MemLp (fun p : Ω × Ω => (X t p.1) i - (X t p.2) i) 2 (P.prod P) := by
      convert hYc using 2 with p
      simp
    exact memLp_two_of_memLp_sub_prod
      ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp_aemeasurable (hXm t)) hYc'
  exact (memLp_piLp_iff (f := X t)).2 hcoord

/-- The variances of the coordinates of a process with Gaussian symmetrization are continuous in
time. -/
private lemma continuous_variance_coord_of_symmetrization [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hY : IsGaussianProcess (fun t (p : Ω × Ω) => X t p.1 - X t p.2) (P.prod P))
    (hYcont : ∀ᵐ p ∂P.prod P, Continuous fun t => X t p.1 - X t p.2)
    (i : Fin d) : Continuous fun t => Var[fun ω => X t ω i; P] := by
  have hYcoordG : IsGaussianProcess (fun t p => (X t p.1 - X t p.2) i) (P.prod P) :=
    hY.comp_left fun _ => EuclideanSpace.proj i
  have hYcoordCont : ∀ᵐ p ∂P.prod P, Continuous fun t => (X t p.1 - X t p.2) i := by
    filter_upwards [hYcont] with p hp
    exact (EuclideanSpace.proj i).continuous.comp hp
  have hYvar : Continuous fun t => Var[fun p : Ω × Ω => (X t p.1 - X t p.2) i; P.prod P] :=
    Kallenberg.Internal.Brownian.continuous_variance_of_isGaussianProcess hYcoordG hYcoordCont
  have hvarfun : (fun t => Var[fun p : Ω × Ω => (X t p.1 - X t p.2) i; P.prod P]) =
      fun t => 2 * Var[fun ω => X t ω i; P] := by
    funext t
    have hmem : MemLp (fun ω => X t ω i) 2 P :=
      (memLp_piLp_iff (f := X t)).1 (memLp_of_symmetrization_isGaussianProcess hXm hY t) i
    have hfun : (fun p : Ω × Ω => (X t p.1 - X t p.2) i) =
        fun p : Ω × Ω => (fun ω => X t ω i) p.1 - (fun ω => X t ω i) p.2 := by
      ext p
      simp
    rw [hfun]
    exact variance_symmetrization_eq (P := P) (f := fun ω => X t ω i) hmem
  have h2 : Continuous fun t => 2 * Var[fun ω => X t ω i; P] := by
    rwa [hvarfun] at hYvar
  have hhalf : Continuous fun t => (2 : ℝ)⁻¹ * (2 * Var[fun ω => X t ω i; P]) :=
    continuous_const.mul h2
  have hfun : (fun t => (2 : ℝ)⁻¹ * (2 * Var[fun ω => X t ω i; P])) =
      fun t => Var[fun ω => X t ω i; P] := by
    funext t
    rw [← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  rwa [hfun] at hhalf

/-- Tail `L¹` bound from a bound on the second moment. -/
private lemma eLpNorm_indicator_tail_le_of_sq_bound {f : Ω → ℝ}
    (hf : MemLp f 2 P) {r C : ℝ} (hr : 0 < r) (hC : ∫ ω, (f ω) ^ 2 ∂P ≤ C) :
    eLpNorm ({x | r ≤ |f x|}.indicator f) 1 P ≤ ENNReal.ofReal (C / r) := by
  let A : Set Ω := {x | r ≤ |f x|}
  have hA : NullMeasurableSet A P :=
    nullMeasurableSet_le aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable hf.aemeasurable)
  have hind_meas : AEStronglyMeasurable (A.indicator f) P := hf.aestronglyMeasurable.indicator₀ hA
  let g : Ω → ℝ := fun x => (1 / r) * (f x) ^ 2
  have hg_mem : MemLp g 1 P := by
    have hsq : MemLp (fun x => (f x) ^ 2) 1 P := by
      rw [memLp_one_iff_integrable]
      exact hf.integrable_sq
    have := hsq.const_mul (1 / r)
    simpa [g, mul_comm, mul_left_comm, mul_assoc] using this
  have hmono : eLpNorm (A.indicator f) 1 P ≤ eLpNorm g 1 P := by
    refine eLpNorm_mono_real hind_meas fun x => ?_
    by_cases hx : x ∈ A
    · have hx' : r ≤ |f x| := hx
      rw [Set.indicator_of_mem hx, Real.norm_eq_abs]
      have hnonneg : 0 ≤ (f x) ^ 2 := sq_nonneg _
      calc |f x| ≤ (f x) ^ 2 / r := by
            rw [le_div_iff₀ hr]
            have : r * |f x| ≤ |f x| * |f x| :=
              mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
            simpa [sq, mul_comm] using this
        _ = g x := by
          simp only [g, div_eq_mul_inv]
          ring
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  have hg_eLp : eLpNorm g 1 P = ENNReal.ofReal ((1 / r) * ∫ ω, (f ω) ^ 2 ∂P) := by
    rw [hg_mem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, inv_one, Real.rpow_one]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [g]
    rw [Real.norm_of_nonneg (by positivity)]
  calc eLpNorm (A.indicator f) 1 P
      ≤ eLpNorm g 1 P := hmono
    _ = ENNReal.ofReal ((1 / r) * ∫ ω, (f ω) ^ 2 ∂P) := hg_eLp
    _ ≤ ENNReal.ofReal (C / r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hCmul : (1 / r) * (∫ ω, (f ω) ^ 2 ∂P) ≤ (1 / r) * C :=
          mul_le_mul_of_nonneg_left hC (by positivity)
        simpa [div_eq_mul_inv, mul_comm] using hCmul

/-- A sequence of functions with uniformly bounded second moments is uniformly integrable in
`L¹`. -/
private lemma uniformIntegrable_one_of_sq_bound [IsProbabilityMeasure P] {f : ℕ → Ω → ℝ}
    (hf : ∀ n, MemLp (f n) 2 P) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ n, ∫ ω, (f n ω) ^ 2 ∂P ≤ C) :
    UniformIntegrable f 1 P := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hf n).aestronglyMeasurable) ?_
  intro ε hε
  by_cases htop : ε = ∞
  · refine ⟨0, fun n => ?_⟩
    simp [htop]
  have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let C0 : ℝ≥0 := ⟨max 1 (C / ε.toReal + 1), by
    have : 0 ≤ C / ε.toReal := div_nonneg hC0 hεpos.le
    positivity⟩
  have hC0_pos : 0 < (C0 : ℝ) := lt_of_lt_of_le zero_lt_one
    (le_max_left 1 (C / ε.toReal + 1))
  have hC0_ge : C / ε.toReal ≤ (C0 : ℝ) := by
    have : C / ε.toReal + 1 ≤ (C0 : ℝ) := le_max_right 1 (C / ε.toReal + 1)
    linarith
  refine ⟨C0, fun n => ?_⟩
  have htail := eLpNorm_indicator_tail_le_of_sq_bound (P := P) (hf n) hC0_pos (hC n)
  refine htail.trans ?_
  have hdiv : C / (C0 : ℝ) ≤ ε.toReal := by
    rw [div_le_iff₀ hC0_pos]
    exact (div_le_iff₀ hεpos).1 hC0_ge |>.trans (by nlinarith [hεpos])
  calc ENNReal.ofReal (C / (C0 : ℝ)) ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hdiv
    _ = ε := ENNReal.ofReal_toReal htop

/-- If a sequence of real random variables converges in probability and its centered second moments
are uniformly bounded, then its expectations are uniformly bounded. -/
private lemma mean_bounded_of_tendstoInMeasure [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {b : ℕ → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P) (hconv : TendstoInMeasure P X atTop Z)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ n, ∫ ω, (X n ω - b n) ^ 2 ∂P ≤ C) :
    ∃ M : ℝ, ∀ n, |b n| ≤ M := by
  let W : ℕ → Ω → ℝ := fun n ω => X n ω - b n
  have hWmem : ∀ n, MemLp (W n) 2 P := fun n => (hX n).sub (memLp_const (b n))
  have hW_sq (n) : eLpNorm (W n) 2 P ^ (ENNReal.toReal (2 : ℝ≥0∞)) ≤ ENNReal.ofReal C := by
    rw [show ENNReal.toReal (2 : ℝ≥0∞) = (2 : ℝ) by norm_num]
    have hnorm2 : ∫ ω, ‖W n ω‖ ^ (2 : ℝ) ∂P = ∫ ω, (W n ω) ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hEq : eLpNorm (W n) 2 P ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ω, ‖W n ω‖ ^ (2 : ℝ) ∂P) := by
      rw [(hWmem n).eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
      congr 1
      rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
      exact integral_nonneg fun ω => by positivity
    rw [hEq, hnorm2]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hmarkov (n : ℕ) (hn : b n ≠ 0) :
      P {ω | |b n| / 2 ≤ |W n ω|} ≤ ENNReal.ofReal (C / (|b n| / 2) ^ 2) := by
    have hr : 0 < |b n| / 2 := by
      have : 0 < |b n| := abs_pos.2 hn
      positivity
    have hm := mul_meas_ge_le_pow_eLpNorm' (μ := P) (p := 2)
      (by norm_num) ENNReal.ofNat_ne_top (f := W n) (ε := ENNReal.ofReal (|b n| / 2))
    have hset : {x : Ω | ENNReal.ofReal (|b n| / 2) ≤ ‖W n x‖ₑ} =
        {ω | |b n| / 2 ≤ |W n ω|} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    rw [hset] at hm
    have hle := hm.trans (hW_sq n)
    have hrpow : (ENNReal.ofReal (|b n| / 2)) ^ (ENNReal.toReal (2 : ℝ≥0∞)) =
        ENNReal.ofReal ((|b n| / 2) ^ 2) := by
      rw [show ENNReal.toReal (2 : ℝ≥0∞) = (2 : ℝ) by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
    rw [hrpow] at hle
    have hpos : ENNReal.ofReal ((|b n| / 2) ^ 2) ≠ 0 := by
      rw [ENNReal.ofReal_ne_zero_iff]
      exact pow_pos hr 2
    have htop : ENNReal.ofReal ((|b n| / 2) ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have hle_comm : P {ω | |b n| / 2 ≤ |W n ω|} *
        ENNReal.ofReal ((|b n| / 2) ^ 2) ≤ ENNReal.ofReal C := by
      rw [mul_comm]
      exact hle
    have hle' : P {ω | |b n| / 2 ≤ |W n ω|} ≤
        ENNReal.ofReal C / ENNReal.ofReal ((|b n| / 2) ^ 2) :=
      (ENNReal.le_div_iff_mul_le (a := P {ω | |b n| / 2 ≤ |W n ω|})
        (b := ENNReal.ofReal ((|b n| / 2) ^ 2)) (c := ENNReal.ofReal C)
        (Or.inl hpos) (Or.inl htop)).2 hle_comm
    rw [← ENNReal.ofReal_div_of_pos (show 0 < (|b n| / 2) ^ 2 by positivity)] at hle'
    exact hle'
  have hZ : AEMeasurable Z P := hconv.aemeasurable fun n => (hX n).aemeasurable
  have hZtail : Tendsto (fun k : ℕ => P {ω | (k : ℝ) < |Z ω|}) atTop (𝓝 0) := by
    let s : ℕ → Set Ω := fun k => {ω | (k : ℝ) < |Z ω|}
    have hs : ∀ k, NullMeasurableSet (s k) P := fun k =>
      nullMeasurableSet_lt aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable hZ)
    have hanti : Antitone s := by
      intro i j hij ω hω
      dsimp [s] at hω ⊢
      exact lt_of_le_of_lt (Nat.cast_le.2 hij) hω
    have hinter : (⋂ k, s k) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      have hle : |Z ω| < ((Nat.ceil |Z ω| + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil |Z ω|
        push_cast
        linarith
      exact not_lt_of_ge hle.le (hall (Nat.ceil |Z ω| + 1))
    have h := tendsto_measure_iInter_atTop (μ := P) (s := s) hs hanti ⟨0, measure_ne_top P _⟩
    rw [hinter, measure_empty] at h
    exact h
  have hZsmall : ∃ K : ℕ, P {ω | (K : ℝ) < |Z ω|} < ENNReal.ofReal (1 / 4) := by
    have hev := hZtail.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) by norm_num))
    obtain ⟨K, hK⟩ := eventually_atTop.1 hev
    exact ⟨K, hK K le_rfl⟩
  obtain ⟨K, hK⟩ := hZsmall
  let KC : ℕ := Nat.ceil (2 * Real.sqrt C)
  have hKC : C / ((KC : ℝ) + 1) ^ 2 < (1 / 4 : ℝ) := by
    have hle : 2 * Real.sqrt C ≤ (KC : ℝ) := Nat.le_ceil _
    have hnonneg : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    have hsq : 4 * C < ((KC : ℝ) + 1) ^ 2 := by
      have h2 : 2 * Real.sqrt C < (KC : ℝ) + 1 := by linarith
      have hpos : 0 ≤ 2 * Real.sqrt C := by positivity
      have := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)
      have hsqrt_sq : (2 * Real.sqrt C) ^ 2 = 4 * C := by
        rw [mul_pow, Real.sq_sqrt hC0]
        norm_num
      nlinarith
    have hden : 0 < ((KC : ℝ) + 1) ^ 2 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith
  let K0 : ℕ := max K KC
  have hK0small : P {ω | (K0 : ℝ) < |Z ω|} < ENNReal.ofReal (1 / 4) := by
    have hsub : {ω | (K0 : ℝ) < |Z ω|} ⊆ {ω | (K : ℝ) < |Z ω|} := by
      intro ω hω
      dsimp at hω ⊢
      exact lt_of_le_of_lt (Nat.cast_le.2 (le_max_left K KC)) hω
    exact lt_of_le_of_lt (measure_mono hsub) hK
  have hconv1 : Tendsto (fun n => P {ω | (1 : ℝ≥0∞) ≤ ‖X n ω - Z ω‖ₑ}) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_enorm.mp hconv) 1 one_pos ENNReal.one_ne_top
  have hconv1_small : ∃ N : ℕ, ∀ n ≥ N, P {ω | (1 : ℝ) ≤ |X n ω - Z ω|} < ENNReal.ofReal (1 / 4) := by
    have hev := hconv1.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) by norm_num))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    have hsub : {ω | (1 : ℝ) ≤ |X n ω - Z ω|} ⊆ {ω | (1 : ℝ≥0∞) ≤ ‖X n ω - Z ω‖ₑ} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [Real.enorm_eq_ofReal_abs]
      have h1e : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
      rw [h1e]
      exact ENNReal.ofReal_le_ofReal hω
    exact lt_of_le_of_lt (measure_mono hsub) (hN n hn)
  obtain ⟨N, hN⟩ := hconv1_small
  have hfin : ∃ M0 : ℝ, ∀ k < N, |b k| ≤ M0 := by
    classical
    refine ⟨(Finset.range (N + 1)).sup' (by simp) (fun k => |b k|), fun k hk => ?_⟩
    exact Finset.le_sup' (fun k => |b k|) (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))
  obtain ⟨M0, hM0⟩ := hfin
  by_contra hnot
  have hinv : ∀ M : ℝ, ∃ n, M < |b n| := by
    intro M
    by_contra h
    exact hnot ⟨M, fun n => le_of_not_gt (not_exists.mp h n)⟩
  obtain ⟨n, hnbig⟩ := hinv (max M0 (2 * ((K0 : ℝ) + 1)))
  have hnN : N ≤ n := by
    by_contra hlt
    have hlt' : n < N := Nat.lt_of_not_le hlt
    have hle := hM0 n hlt'
    exact not_lt_of_ge (hle.trans (le_max_left M0 _)) hnbig
  have hbn_pos : 0 < |b n| := by
    have hmaxpos : 0 < max M0 (2 * ((K0 : ℝ) + 1)) :=
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * ((K0 : ℝ) + 1)) (le_max_right _ _)
    exact lt_of_le_of_lt hmaxpos.le hnbig
  have hbn_ne : b n ≠ 0 := abs_ne_zero.mp hbn_pos.ne'
  let r : ℝ := |b n| / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hbig_r : (K0 : ℝ) ≤ r - 1 := by
    have h2 : 2 * ((K0 : ℝ) + 1) ≤ |b n| := (le_max_right M0 _).trans hnbig.le
    dsimp [r]
    linarith
  have hbig_C : C / r ^ 2 < (1 / 4 : ℝ) := by
    have hr_ge : (KC : ℝ) + 1 ≤ r := by
      have h2 : 2 * ((K0 : ℝ) + 1) ≤ |b n| := (le_max_right M0 _).trans hnbig.le
      have hKC0 : (KC : ℝ) ≤ (K0 : ℝ) := Nat.cast_le.2 (le_max_right K KC)
      dsimp [r]
      linarith
    have hr_sq : ((KC : ℝ) + 1) ^ 2 ≤ r ^ 2 := by
      have h0 : (0 : ℝ) ≤ (KC : ℝ) + 1 := by positivity
      exact pow_le_pow_left₀ h0 hr_ge 2
    have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
    have hKCden : 0 < ((KC : ℝ) + 1) ^ 2 := by positivity
    calc C / r ^ 2 ≤ C / ((KC : ℝ) + 1) ^ 2 := by
          gcongr
      _ < 1 / 4 := hKC
  let A : Set Ω := {ω | r ≤ |W n ω|}
  let B : Set Ω := {ω | r < |X n ω|}
  have hPA : P A < ENNReal.ofReal (1 / 4) := by
    have hle := hmarkov n hbn_ne
    have hle' : P A ≤ ENNReal.ofReal (C / r ^ 2) := by
      simpa [A, r] using hle
    refine lt_of_le_of_lt hle' ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 4)).2 hbig_C
  have hPB : P B < ENNReal.ofReal (1 / 2) := by
    have hsub : B ⊆ {ω | (1 : ℝ) ≤ |X n ω - Z ω|} ∪ {ω | (K0 : ℝ) < |Z ω|} := by
      intro ω hω
      dsimp [B] at hω
      by_cases h1 : (1 : ℝ) ≤ |X n ω - Z ω|
      · exact Or.inl h1
      · right
        have hlt : |X n ω - Z ω| < 1 := lt_of_not_ge h1
        have htri : |X n ω| - |Z ω| ≤ |X n ω - Z ω| := by
          have := abs_sub_abs_le_abs_sub (X n ω) (Z ω)
          linarith
        change (K0 : ℝ) < |Z ω|
        linarith
    have hle : P B ≤ P ({ω | (1 : ℝ) ≤ |X n ω - Z ω|} ∪ {ω | (K0 : ℝ) < |Z ω|}) :=
      measure_mono hsub
    have hle' : P ({ω | (1 : ℝ) ≤ |X n ω - Z ω|} ∪ {ω | (K0 : ℝ) < |Z ω|}) ≤
        P {ω | (1 : ℝ) ≤ |X n ω - Z ω|} + P {ω | (K0 : ℝ) < |Z ω|} :=
      measure_union_le _ _
    have hsum : P {ω | (1 : ℝ) ≤ |X n ω - Z ω|} + P {ω | (K0 : ℝ) < |Z ω|} <
        ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) :=
      ENNReal.add_lt_add (hN n hnN) hK0small
    refine lt_of_le_of_lt (hle.trans hle') ?_
    refine hsum.trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hcover : (Set.univ : Set Ω) ⊆ A ∪ B := by
    intro ω _
    by_cases hA : ω ∈ A
    · exact Or.inl hA
    · right
      dsimp [A] at hA
      have hltW : |W n ω| < r := lt_of_not_ge hA
      have hWval : W n ω = X n ω - b n := rfl
      have htri : |b n| - |W n ω| ≤ |X n ω| := by
        have hb : b n = X n ω - W n ω := by rw [hWval]; abel
        have h1 : |b n| ≤ |X n ω| + |W n ω| := by
          rw [hb]
          exact abs_sub _ _
        linarith
      change r < |X n ω|
      have : 2 * r = |b n| := by dsimp [r]; ring
      linarith
  have h1 : (1 : ℝ≥0∞) ≤ P A + P B := by
    have hle := (measure_mono (μ := P) hcover).trans (measure_union_le (μ := P) A B)
    simpa using hle
  have hupper : P A + P B < ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) :=
    ENNReal.add_lt_add hPA hPB
  have hupper' : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by
    have hsum : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 2) = ENNReal.ofReal (3 / 4) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [hsum]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact (not_lt_of_ge h1) (hupper.trans hupper')

/-- If a sequence of real random variables converges almost surely and its variances are uniformly
bounded, then its expectations converge to the expectation of the limit. -/
private lemma tendsto_integral_of_centered_bound [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hX : ∀ n, MemLp (X n) 2 P)
    (hconv_ae : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hcentered : ∀ n, ∫ ω, (X n ω - ∫ ω, X n ω ∂P) ^ 2 ∂P ≤ C) :
    MemLp Z 1 P ∧ Tendsto (fun n => ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
  let b : ℕ → ℝ := fun n => ∫ ω, X n ω ∂P
  have hbound_b : ∃ M : ℝ, ∀ n, |b n| ≤ M :=
    mean_bounded_of_tendstoInMeasure hX
      (tendstoInMeasure_of_tendsto_ae (fun n => (hX n).aestronglyMeasurable) hconv_ae)
      hC0 (by simpa [b] using hcentered)
  obtain ⟨M, hM⟩ := hbound_b
  have hM_nonneg : 0 ≤ M := by
    have h := hM 0
    exact (abs_nonneg (b 0)).trans h
  have hsq_bound : ∀ n, ∫ ω, (X n ω) ^ 2 ∂P ≤ 2 * C + 2 * M ^ 2 := by
    intro n
    have hvar : Var[X n; P] = ∫ ω, (X n ω - b n) ^ 2 ∂P := by
      rw [variance_eq_integral (hX n).aemeasurable]
    have hsub : Var[X n; P] = ∫ ω, (X n ω) ^ 2 ∂P - (b n) ^ 2 := by
      simpa [b, Pi.pow_apply] using variance_eq_sub (hX n)
    have hXsq : ∫ ω, (X n ω) ^ 2 ∂P = Var[X n; P] + (b n) ^ 2 := by
      rw [hsub]
      ring
    have hb2 : (b n) ^ 2 ≤ M ^ 2 := by
      have h := hM n
      have hnorm : |b n| ^ 2 ≤ M ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs] using hnorm
    have hvar_le : Var[X n; P] ≤ C := by
      rw [hvar]
      exact hcentered n
    rw [hXsq]
    nlinarith [hvar_le, hb2, hC0, hM_nonneg]
  let C2 : ℝ := 2 * C + 2 * M ^ 2
  have hC2_nonneg : 0 ≤ C2 := by
    dsimp [C2]
    nlinarith [hC0, hM_nonneg]
  have hUI : UniformIntegrable X 1 P :=
    uniformIntegrable_one_of_sq_bound hX hC2_nonneg hsq_bound
  have hZmem : MemLp Z 1 P := hUI.memLp_of_ae_tendsto hconv_ae
  have hLp := tendsto_Lp_finite_of_tendsto_ae (μ := P) (p := 1) le_rfl ENNReal.one_ne_top
    (fun n => (hX n).aestronglyMeasurable) hZmem hUI.unifIntegrable hconv_ae
  refine ⟨hZmem, ?_⟩
  exact tendsto_integral_of_L1' Z (Eventually.of_forall fun n => (hX n).integrable one_le_two) hLp

/-- A convergent real sequence is bounded above. -/
private lemma exists_bound_of_tendsto_real {u : ℕ → ℝ} {l : ℝ}
    (hu : Tendsto u atTop (𝓝 l)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, u n ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
    (Metric.isBounded_range_of_tendsto u hu)
  refine ⟨max R 0, le_max_right _ _, fun n => ?_⟩
  have hmem := hR (Set.mem_range_self n)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  exact (le_abs_self _).trans (hmem.trans (le_max_left _ _))

/-- The expectation of a real càdlàg process with continuous variance is càdlàg, and its left limit
is the expectation of the pathwise left limit. -/
private lemma mean_cadlag_and_leftLim [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, AEMeasurable (Y t) P) (hYmem : ∀ t, MemLp (Y t) 2 P)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t => Y t ω)
    (hYvar_cont : Continuous fun t => Var[Y t; P]) :
    IsCadlag (fun t => ∫ ω, Y t ω ∂P) ∧
      (∀ t, MemLp (fun ω => Function.leftLim (fun s => Y s ω) t) 1 P) ∧
      (∀ t, Function.leftLim (fun s => ∫ ω, Y s ω ∂P) t =
        ∫ ω, Function.leftLim (fun s => Y s ω) t ∂P) := by
  let bY : ℝ≥0 → ℝ := fun t => ∫ ω, Y t ω ∂P
  have hconv_of_tendsto : ∀ {s : ℕ → ℝ≥0} {t : ℝ≥0} {Z : Ω → ℝ},
      Tendsto s atTop (𝓝 t) →
      (∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Z ω))) →
      MemLp Z 1 P ∧ Tendsto (fun n => bY (s n)) atTop (𝓝 (∫ ω, Z ω ∂P)) := by
    intro s t Z hst hconv
    have hvar_tend : Tendsto (fun n => Var[Y (s n); P]) atTop (𝓝 (Var[Y t; P])) :=
      (hYvar_cont.tendsto t).comp hst
    obtain ⟨C, hC0, hC⟩ := exists_bound_of_tendsto_real hvar_tend
    have hcentered : ∀ n, ∫ ω, (Y (s n) ω - ∫ ω, Y (s n) ω ∂P) ^ 2 ∂P ≤ C := by
      intro n
      rw [← variance_eq_integral (hYm (s n))]
      exact hC n
    have hres := tendsto_integral_of_centered_bound (X := fun n => Y (s n)) (Z := Z)
      (fun n => hYmem (s n)) hconv hC0 hcentered
    refine ⟨hres.1, ?_⟩
    simpa [bY] using hres.2
  have hrc : IsRightContinuous bY := by
    intro t
    change Tendsto bY (𝓝[>] t) (𝓝 (bY t))
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    have hst : Tendsto s atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs).1
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop (𝓝 (Y t ω)) := by
      filter_upwards [hYcad] with ω hω
      have hr : Tendsto (fun r => Y r ω) (𝓝[>] t) (𝓝 (Y t ω)) := hω.isRightContinuous t
      exact hr.comp hs
    exact (hconv_of_tendsto hst hconv).2
  have hleft : ∀ t, Tendsto bY (𝓝[<] t)
      (𝓝 (∫ ω, Function.leftLim (fun s => Y s ω) t ∂P)) := by
    intro t
    rw [tendsto_iff_seq_tendsto]
    intro s hs
    have hst : Tendsto s atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs).1
    have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop
        (𝓝 (Function.leftLim (fun r => Y r ω) t)) := by
      filter_upwards [hYcad] with ω hω
      exact (hω.tendsto_nhdsLT_leftLim t).comp hs
    exact (hconv_of_tendsto hst hconv).2
  have hleft_mem : ∀ t, MemLp (fun ω => Function.leftLim (fun s => Y s ω) t) 1 P := by
    intro t
    rcases eq_or_neBot (𝓝[<] t) with hbot | hne
    · have hfun : (fun ω => Function.leftLim (fun s => Y s ω) t) = fun ω => Y t ω := by
        funext ω
        exact leftLim_eq_of_eq_bot (fun s => Y s ω) hbot
      rw [hfun]
      exact (hYmem t).mono_exponent one_le_two
    · obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto (𝓝[<] t)
      have hst : Tendsto s atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs).1
      have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => Y (s n) ω) atTop
          (𝓝 (Function.leftLim (fun r => Y r ω) t)) := by
        filter_upwards [hYcad] with ω hω
        exact (hω.tendsto_nhdsLT_leftLim t).comp hs
      exact (hconv_of_tendsto hst hconv).1
  have hleft_lim : ∀ t, Function.leftLim bY t =
      ∫ ω, Function.leftLim (fun s => Y s ω) t ∂P := by
    intro t
    rcases eq_or_neBot (𝓝[<] t) with hbot | hne
    · rw [leftLim_eq_of_eq_bot bY hbot]
      have hfun : (fun ω => Function.leftLim (fun s => Y s ω) t) = fun ω => Y t ω := by
        funext ω
        exact leftLim_eq_of_eq_bot (fun s => Y s ω) hbot
      rw [hfun]
    · exact leftLim_eq_of_tendsto (h := hne) (hleft t)
  refine ⟨⟨hrc, fun t => ⟨_, hleft t⟩⟩, hleft_mem, hleft_lim⟩

/-- A path in `ℝᵈ` whose coordinates are càdlàg is càdlàg. -/
private lemma isCadlag_euclidean_of_coordinates {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i : Fin d, IsCadlag fun t => f t i) : IsCadlag f := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hrc : IsRightContinuous f := by
    intro t
    change Tendsto f (𝓝[>] t) (𝓝 (f t))
    have hcoord : Tendsto (fun s => (fun i => f s i)) (𝓝[>] t) (𝓝 (fun i => f t i)) :=
      tendsto_pi_nhds.2 fun i => (hf i).isRightContinuous t
    have heq : (fun s => e (f s)) = (fun s i => f s i) := by
      funext s i
      rfl
    have hnode : e (f t) = (fun i => f t i) := by
      funext i
      rfl
    have h1 : Tendsto (fun s => e (f s)) (𝓝[>] t) (𝓝 (e (f t))) := by
      rw [heq, hnode]
      exact hcoord
    have h2 := e.symm.continuous.tendsto (e (f t)) |>.comp h1
    simpa [Function.comp_def] using h2
  have hleft : ∀ t, ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
    intro t
    choose l hl using fun i => (hf i).tendsto_nhdsLT t
    have hcoord : Tendsto (fun s => (fun i => f s i)) (𝓝[<] t) (𝓝 (fun i => l i)) :=
      tendsto_pi_nhds.2 fun i => hl i
    refine ⟨e.symm (fun i => l i), ?_⟩
    have heq : (fun s => e (f s)) = (fun s i => f s i) := by
      funext s i
      rfl
    have hnode : e (e.symm (fun i => l i)) = (fun i => l i) := by
      funext i
      rfl
    have h1 : Tendsto (fun s => e (f s)) (𝓝[<] t) (𝓝 (e (e.symm (fun i => l i)))) := by
      rw [heq, hnode]
      exact hcoord
    have h2 := e.symm.continuous.tendsto (e (e.symm (fun i => l i))) |>.comp h1
    simpa [Function.comp_def] using h2
  exact ⟨hrc, hleft⟩

/-- The expectation of a `ℝᵈ`-valued càdlàg process with continuous coordinate variances is càdlàg,
and its left limit is the expectation of the pathwise left limit. -/
private lemma mean_cadlag_and_leftLim_euclidean [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, AEMeasurable (X t) P) (hXmem : ∀ t, MemLp (X t) 2 P)
    (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω)
    (hVarCont : ∀ i : Fin d, Continuous fun t => Var[fun ω => X t ω i; P]) :
    IsCadlag (fun t => ∫ ω, X t ω ∂P) ∧
      (∀ t, Integrable (fun ω => Function.leftLim (fun s => X s ω) t) P) ∧
      ∀ t, Function.leftLim (fun s => ∫ ω, X s ω ∂P) t =
        ∫ ω, Function.leftLim (fun s => X s ω) t ∂P := by
  let b : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun t => ∫ ω, X t ω ∂P
  have hb_coord (i : Fin d) (t : ℝ≥0) : (b t) i = ∫ ω, X t ω i ∂P := by
    have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
      ((hXmem t).integrable one_le_two)
    simpa [b, EuclideanSpace.proj] using h.symm
  have hXm_i : ∀ (i : Fin d) (t : ℝ≥0), AEMeasurable (fun ω => X t ω i) P := fun i t =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp_aemeasurable (hXm t)
  have hXmem_i : ∀ (i : Fin d) (t : ℝ≥0), MemLp (fun ω => X t ω i) 2 P := fun i t =>
    (memLp_piLp_iff (f := X t)).1 (hXmem t) i
  have hXcad_i : ∀ i : Fin d, ∀ᵐ ω ∂P, IsCadlag fun t => X t ω i := fun i => by
    filter_upwards [hXcad] with ω hω
    exact hω.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hscalar (i : Fin d) := mean_cadlag_and_leftLim (hXm_i i) (hXmem_i i) (hXcad_i i) (hVarCont i)
  have hb_cadlag : IsCadlag b := by
    apply isCadlag_euclidean_of_coordinates
    intro i
    convert (hscalar i).1 using 1
    funext t
    exact hb_coord i t
  have hleft_coord (t : ℝ≥0) (i : Fin d) : (Function.leftLim b t) i =
      Function.leftLim (fun s => b s i) t :=
    leftLim_apply_coord hb_cadlag t i
  have hb_eq (i : Fin d) : (fun s => b s i) = fun s => ∫ ω, X s ω i ∂P :=
    funext fun s => hb_coord i s
  have hleft_b_coord (t : ℝ≥0) (i : Fin d) :
      Function.leftLim (fun s => b s i) t =
        ∫ ω, Function.leftLim (fun s => X s ω i) t ∂P := by
    rw [hb_eq i]
    exact (hscalar i).2.2 t
  have hvec_left_mem (t : ℝ≥0) :
      MemLp (fun ω => Function.leftLim (fun s => X s ω) t) 1 P := by
    apply MemLp.of_eval_piLp
    intro i
    have hae : (fun ω => (Function.leftLim (fun s => X s ω) t) i) =ᵐ[P]
        fun ω => Function.leftLim (fun s => X s ω i) t := by
      filter_upwards [hXcad] with ω hω
      exact leftLim_apply_coord hω t i
    exact (memLp_congr_ae hae).2 ((hscalar i).2.1 t)
  have hL_coord (t : ℝ≥0) (i : Fin d) :
      (∫ ω, Function.leftLim (fun s => X s ω) t ∂P) i =
        ∫ ω, Function.leftLim (fun s => X s ω i) t ∂P := by
    have hint : Integrable (fun ω => Function.leftLim (fun s => X s ω) t) P :=
      memLp_one_iff_integrable.1 (hvec_left_mem t)
    have hcomp := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint
    have hcomp' : (∫ ω, (Function.leftLim (fun s => X s ω) t) i ∂P) =
        (∫ ω, Function.leftLim (fun s => X s ω) t ∂P) i := by
      simpa [EuclideanSpace.proj] using hcomp
    have hae : (fun ω => (Function.leftLim (fun s => X s ω) t) i) =ᵐ[P]
        fun ω => Function.leftLim (fun s => X s ω i) t := by
      filter_upwards [hXcad] with ω hω
      exact leftLim_apply_coord hω t i
    rw [← hcomp']
    exact integral_congr_ae hae
  refine ⟨hb_cadlag, (fun t => memLp_one_iff_integrable.1 (hvec_left_mem t)), fun t => ?_⟩
  ext i
  rw [hleft_coord t i, hleft_b_coord t i, hL_coord t i]

/-- Subtracting a deterministic function preserves independent increments. -/
private lemma hasIndepIncrements_sub_deterministic
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} (hX : HasIndepIncrements X P) (c : ℝ≥0 → E) :
    HasIndepIncrements (fun t ω => X t ω - c t) P := by
  intro n t ht
  let g : Fin n → E → E := fun i x => x - (c (t i.succ) - c (t i.castSucc))
  have hg : ∀ i, Measurable (g i) := fun i => measurable_id.sub_const _
  have hcomp := (hX n t ht).comp g hg
  refine hcomp.congr fun i => ?_
  filter_upwards with ω
  change (X (t i.succ) ω - X (t i.castSucc) ω) -
      (c (t i.succ) - c (t i.castSucc)) =
    (X (t i.succ) ω - c (t i.succ)) - (X (t i.castSucc) ω - c (t i.castSucc))
  abel

/-- The jumps of the expectation of a càdlàg process with deterministic jumps are the expectations
of those jumps. -/
private lemma pathJump_mean_eq_of_ae_pathJump [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hXmem : ∀ t, MemLp (X t) 2 P)
    (hXcad : ∀ᵐ ω ∂P, IsCadlag fun t => X t ω)
    {j : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t)
    (hLint : ∀ t, Integrable (fun ω => Function.leftLim (fun s => X s ω) t) P)
    (hb_left : ∀ t, Function.leftLim (fun s => ∫ ω, X s ω ∂P) t =
      ∫ ω, Function.leftLim (fun s => X s ω) t ∂P)
    (t : ℝ≥0) :
    pathJump (fun s => ∫ ω, X s ω ∂P) t = j t := by
  let b : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun s => ∫ ω, X s ω ∂P
  have hae : (fun ω => X t ω - Function.leftLim (fun s => X s ω) t) =ᵐ[P]
      fun _ => j t := by
    filter_upwards [hXcad, hj] with ω hcad hω
    have h := hω t
    simpa [pathJump] using h
  have hint := integral_congr_ae hae
  have hXint : Integrable (X t) P := (hXmem t).integrable one_le_two
  rw [integral_sub hXint (hLint t)] at hint
  have hconst : ∫ ω, j t ∂P = j t := by simp
  rw [hconst] at hint
  change b t - Function.leftLim b t = j t
  rw [hb_left t]
  exact hint

/-- If a process with independent increments and cadlag paths has deterministic jumps, it is
Gaussian and splits into a deterministic cadlag drift plus a continuous centered Gaussian process.
-/
private theorem gaussian_decomposition_of_pathJump [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) {j : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t) :
    IsGaussianProcess X P ∧ ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsCadlag b ∧ b 0 = 0 ∧ IsContinuousGaussianAdditive G P ∧
        ∀ᵐ ω ∂P, ∀ t, X t ω = b t + G t ω := by
  have hY : IsGaussianProcess (fun t (p : Ω × Ω) => X t p.1 - X t p.2) (P.prod P) :=
    symmetrization_isGaussianProcess hXm hindep hcadlag hzero hj
  have hYcont : ∀ᵐ p ∂P.prod P, Continuous fun t => X t p.1 - X t p.2 :=
    symmetrization_continuous hcadlag hj
  have hXmem : ∀ t, MemLp (X t) 2 P := fun t =>
    memLp_of_symmetrization_isGaussianProcess hXm hY t
  have hVarCont : ∀ i : Fin d, Continuous fun t => Var[fun ω => X t ω i; P] := fun i =>
    continuous_variance_coord_of_symmetrization hXm hY hYcont i
  have hmean := mean_cadlag_and_leftLim_euclidean hXm hXmem hcadlag hVarCont
  let b : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun t => ∫ ω, X t ω ∂P
  let G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω => X t ω - b t
  have hb0 : b 0 = 0 := by
    change ∫ ω, X 0 ω ∂P = 0
    simpa using integral_eq_zero_of_ae hzero
  have hGcont : ∀ᵐ ω ∂P, Continuous fun t => G t ω := by
    filter_upwards [hcadlag, hj] with ω hcad hωj
    have hbjump : ∀ t, pathJump b t = j t := fun t =>
      pathJump_mean_eq_of_ae_pathJump hXmem hcadlag hj hmean.2.1 hmean.2.2 t
    have hGcad : IsCadlag fun t => G t ω := by
      change IsCadlag (fun t => X t ω - b t)
      exact hcad.sub hmean.1
    have hGjump : ∀ t, pathJump (fun s => G s ω) t = 0 := fun t => by
      have h := pathJump_sub_of_isCadlag hcad hmean.1 t
      change pathJump (fun s => X s ω - b s) t = 0
      rw [h, hωj t, hbjump t, sub_self]
    exact continuous_of_isCadlag_of_pathJump_eq_zero hGcad hGjump
  have hGm : ∀ t, AEMeasurable (G t) P := fun t => (hXm t).sub aemeasurable_const
  have hG0 : ∀ᵐ ω ∂P, G 0 ω = 0 := by
    filter_upwards [hzero] with ω hω
    simp [G, hb0, hω]
  have hGindep : HasIndepIncrements G P := hasIndepIncrements_sub_deterministic hindep b
  have hGgauss : IsGaussianProcess G P :=
    isGaussianProcess_of_hasIndepIncrements_ae hGm hG0 hGcont hGindep
  have hGint : ∀ t, ∫ ω, G t ω ∂P = 0 := by
    intro t
    have hint : Integrable (X t) P := (hXmem t).integrable one_le_two
    have hGfun : (fun ω => G t ω) = fun ω => X t ω - b t := rfl
    rw [hGfun, integral_sub hint (integrable_const (b t))]
    have hconst : ∫ ω, b t ∂P = b t := by simp
    rw [hconst]
    exact sub_self _
  have hCG : IsContinuousGaussianAdditive G P :=
    { isGaussianProcess := hGgauss
      integral_eq_zero := hGint
      continuous := hGcont
      hasIndepIncrements := hGindep
      zero := hG0 }
  have hXlaw : ∀ t, HasGaussianLaw (X t) P := by
    intro t
    have hmap : (P.map fun ω => b t + G t ω) =
        (P.map (G t)).map (fun x => b t + x) := by
      rw [AEMeasurable.map_map_of_aemeasurable (g := fun x : EuclideanSpace ℝ (Fin d) => b t + x)
        (f := G t) (by fun_prop) (hGm t)]
      rfl
    have hGaussShift : IsGaussian (P.map fun ω => b t + G t ω) := by
      have : IsGaussian (P.map (G t)) := (hGgauss.hasGaussianLaw_eval t).isGaussian_map
      rw [hmap]
      infer_instance
    have hXeq : X t = fun ω => b t + G t ω := by
      funext ω
      simp [G]
    rw [hXeq]
    refine ⟨?_, hGaussShift⟩
    exact (continuous_const_add (b t)).measurable.comp_aemeasurable (hGm t)
  have hXgauss : IsGaussianProcess X P := hindep.isGaussianProcess hXlaw hzero
  refine ⟨hXgauss, b, G, hmean.1, hb0, hCG, ?_⟩
  filter_upwards with ω t
  simp [G]

/-- [kallenberg2021], Proposition 16.9: let `X` be a process in `ℝᵈ` with independent increments,
almost surely right-continuous with left limits, with `X_0 = 0`. The jumps of `X` are non-random,
that is, almost surely `ΔX_t = j_t` for all `t`, for some function `j`, iff `X` is Gaussian and
almost surely `X_t = b_t + G_t` for all `t`, where `G` is a continuous, centered Gaussian process
with independent increments, `G_0 = 0`, and `b` is a function that is right-continuous with left
limits, `b_0 = 0`. -/
theorem exists_pathJump_ae_eq_iff_isGaussianProcess [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (∃ j : ℝ≥0 → EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t) ↔
      IsGaussianProcess X P ∧ ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d))
        (G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsCadlag b ∧ b 0 = 0 ∧ IsContinuousGaussianAdditive G P ∧
          ∀ᵐ ω ∂P, ∀ t, X t ω = b t + G t ω := by
  constructor
  · rintro ⟨j, hj⟩
    exact gaussian_decomposition_of_pathJump hXm hindep hcadlag hzero hj
  · rintro ⟨_, b, G, hb, _hb0, hCG, hXeq⟩
    refine ⟨pathJump b, ?_⟩
    filter_upwards [hXeq, hCG.continuous] with ω hω hGcont
    intro t
    rw [show (fun s ↦ X s ω) = fun s ↦ b s + G s ω from funext hω]
    exact pathJump_add_continuous hb hGcont t

end Kallenberg.Internal.LevyProcesses
