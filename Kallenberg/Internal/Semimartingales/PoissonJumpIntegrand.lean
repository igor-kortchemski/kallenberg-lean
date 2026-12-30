/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Kallenberg.Internal.Semimartingales.PredictableBracketCauchySchwarz
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # The integrand must be predictable: the Poisson example

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- The nonzero jumps of a path whose jumps are summable on every initial interval form a countable
set. -/
private lemma countable_jump_support {x : ℝ≥0 → ℝ}
    (hsum : ∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ pathJump x (s : ℝ≥0)) :
    {s : ℝ≥0 | pathJump x s ≠ 0}.Countable := by
  have hcount (t : ℝ≥0) : {s : ℝ≥0 | s ≤ t ∧ pathJump x s ≠ 0}.Countable := by
    let f : Set.Iic t → ℝ := fun s ↦ pathJump x (s : ℝ≥0)
    have hf : (Function.support f).Countable := (hsum t).countable_support
    have himg : (Subtype.val '' Function.support f).Countable := hf.image Subtype.val
    apply himg.mono
    intro s hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    exact hs.2
  have hunion : {s : ℝ≥0 | pathJump x s ≠ 0} =
      ⋃ n : ℕ, {s : ℝ≥0 | s ≤ (n : ℝ≥0) ∧ pathJump x s ≠ 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := exists_nat_ge s
      exact ⟨n, hn, hs⟩
    · rintro ⟨n, -, hs⟩
      exact hs
  rw [hunion]
  exact Set.countable_iUnion fun n ↦ hcount (n : ℝ≥0)

/-- The measure of a continuous nondecreasing path vanishes on every countable set. -/
private lemma pathMeasure_eq_zero_of_countable {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) (hcont : Continuous a) {S : Set ℝ≥0} (hS : S.Countable) :
    pathMeasure a S = 0 :=
  (measure_null_iff_singleton hS).2 fun s _ ↦ (continuous_iff_pathMeasure_singleton ha hrc).1 hcont s

/-- A function is almost everywhere zero if all its nonzero values lie in a null set. -/
private lemma ae_eq_zero_of_support_subset_null {F : Type*} [Zero F] {μ : Measure ℝ≥0}
    {f : ℝ≥0 → F} {S : Set ℝ≥0} (hS : μ S = 0) (hsupp : ∀ s, f s ≠ 0 → s ∈ S) : f =ᵐ[μ] 0 := by
  change ∀ᵐ s ∂μ, f s = 0
  rw [ae_iff]
  exact measure_mono_null (fun s hs ↦ hsupp s hs) hS

/-- The jump indicator of a path is measurable when its jump support is countable. -/
private lemma measurable_jumpIndicator {x : ℝ≥0 → ℝ}
    (hJ : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable) :
    Measurable (fun s ↦ if pathJump x s = 0 then (0 : ℝ) else 1) := by
  let J := {s : ℝ≥0 | pathJump x s ≠ 0}
  have hfun : (fun s ↦ if pathJump x s = 0 then (0 : ℝ) else 1) =
      J.indicator (fun _ ↦ 1) := by
    funext s
    by_cases hs : pathJump x s = 0 <;> simp [J, hs]
  rw [hfun]
  exact measurable_const.indicator hJ.measurableSet

/-- The jump indicator is bounded by one in norm. -/
private lemma norm_jumpIndicator_le_one {x : ℝ≥0 → ℝ} (s : ℝ≥0) :
    ‖if pathJump x s = 0 then (0 : ℝ) else 1‖ ≤ 1 := by
  by_cases hs : pathJump x s = 0 <;> simp [hs]

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- The indicator of the jump times of a Poisson counting process is adapted. -/
private lemma adapted_jumpIndicator_of_isPoissonCounting (h𝓕 : 𝓕.IsCompleteFor P)
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P)
    {V : ℝ≥0 → Ω → ℝ}
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) :
    Adapted 𝓕 V := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ (N t ω : ℝ)
  have hX : StronglyAdapted 𝓕 X := hind.adapted.stronglyAdapted
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω :=
    hN.pureJump_ae.mono fun _ ↦ isCadlag_natCast_of_isPureJumpPath
  obtain ⟨W, hW, hleftW⟩ :=
    (isLocallyBoundedPredictable_leftLimProcess h𝓕 hX.adapted hcad).isPredictableProcess
  have hleft : StronglyAdapted 𝓕 (leftLimProcess X) :=
    stronglyAdapted_of_indistinguishable h𝓕 hW.stronglyAdapted hleftW.symm
  have hjump : StronglyAdapted 𝓕 (fun t ω ↦ pathJump (fun s ↦ X s ω) t) := by
    intro t
    change StronglyMeasurable[𝓕 t] (X t - leftLimProcess X t)
    exact (hX t).sub (hleft t)
  intro t
  have hmeas : Measurable[𝓕 t] (fun ω ↦ pathJump (fun s ↦ X s ω) t) := (hjump t).measurable
  rw [show V t = (fun ω ↦ if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) from
    funext (hV t)]
  exact Measurable.ite (measurableSet_eq_fun hmeas measurable_const) measurable_const measurable_const

/-- The jump-indicator integral against a continuous nondecreasing path vanishes. -/
private lemma pathIntegral_jumpIndicator_eq_zero_of_continuous {x a : ℝ≥0 → ℝ}
    (hJ : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable) (ha : Monotone a)
    (hrc : IsRightContinuous a) (hcont : Continuous a) (t : ℝ≥0) :
    pathIntegral (fun s ↦ if pathJump x s = 0 then (0 : ℝ) else 1) a t = 0 := by
  let v : ℝ≥0 → ℝ := fun s ↦ if pathJump x s = 0 then 0 else 1
  have hvar : LocallyBoundedVariationOn a Set.univ := locallyBoundedVariationOn_of_monotone ha
  have hμJ : pathMeasure a {s : ℝ≥0 | pathJump x s ≠ 0} = 0 :=
    pathMeasure_eq_zero_of_countable ha hrc hcont hJ
  have hvae : v =ᵐ[pathMeasure a] 0 := by
    apply ae_eq_zero_of_support_subset_null hμJ
    intro s hs
    by_contra hj
    exact hs (by simp [v, not_not.mp hj])
  have hzero : pathIntegral v a t = pathIntegral (fun _ ↦ (0 : ℝ)) a t := by
    apply pathIntegral_congr_ae hvar hrc
    rw [((pathIntegral_spec hvar hrc).2.2.2 ha).1]
    exact ae_restrict_of_ae hvae
  rw [hzero]
  simp [pathIntegral]

/-- For a compensated Poisson process, integration of its jump indicator against any predictable
covariation with a local square-integrable martingale vanishes almost surely at all times. -/
private lemma ae_pathIntegral_covariation_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    {M V L C : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hQ : IsPredictableCovariation 𝓕 P M M (fun t _ ↦ (c : ℝ) * (t : ℝ)))
    (hL : IsLocalL2Martingale 𝓕 P L) (hC : IsPredictableCovariation 𝓕 P M L C)
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathIntegral (fun s ↦ V s ω) (fun s ↦ C s ω) t = 0 := by
  obtain ⟨R, hR⟩ := (exists_isPredictableCovariation_and_unique h𝓕 hL hL).1
  filter_upwards [ae_forall_lintegral_enorm_mul_predictableCovariation_le h𝓕 hM hL hC hQ hR,
    ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN,
    hC.isCadlag_compensator,
    hC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation]
    with ω hcauchy hjumps hCcad hCvar
  have hJ : {s : ℝ≥0 | pathJump (fun r ↦ (N r ω : ℝ)) s ≠ 0}.Countable :=
    countable_jump_support fun t ↦ (hjumps.2.2 t).1
  have hVmeas : Measurable (fun s ↦ V s ω) := by
    simp_rw [hV]
    exact measurable_jumpIndicator hJ
  have hμJ : pathMeasure (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ))
      {s : ℝ≥0 | pathJump (fun r ↦ (N r ω : ℝ)) s ≠ 0} = 0 := by
    have hmono : Monotone (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ)) := fun s t hst ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (NNReal.coe_nonneg c)
    exact pathMeasure_eq_zero_of_countable hmono
      (continuous_const.mul NNReal.continuous_coe).isRightContinuous
      (continuous_const.mul NNReal.continuous_coe) hJ
  have hVzero : (fun s ↦ ‖V s ω‖ₑ ^ 2) =ᵐ[pathMeasure (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ))] 0 := by
    apply ae_eq_zero_of_support_subset_null hμJ
    intro s hs
    by_contra hj
    apply hs
    have hzero : V s ω = 0 := by simp [hV, not_not.mp hj]
    simp [hzero]
  intro t
  have hIntZero : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2
      ∂pathMeasure (fun t : ℝ≥0 ↦ (c : ℝ) * (t : ℝ)) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_ae hVzero)
  have hbound := hcauchy (fun s ↦ V s ω) (fun _ ↦ (1 : ℝ)) hVmeas measurable_const t
  have hleft : ∫⁻ s in Set.Ioc 0 t, ‖V s ω * (1 : ℝ)‖ₑ
      ∂pathVariationMeasure (fun s ↦ C s ω) = 0 := by
    apply bot_unique
    simpa [hIntZero] using hbound
  have hVae : (fun s ↦ V s ω) =ᵐ[(pathVariationMeasure (fun s ↦ C s ω)).restrict (Set.Ioc 0 t)] 0 := by
    have hmeas : AEMeasurable (fun s ↦ ‖V s ω * (1 : ℝ)‖ₑ)
        ((pathVariationMeasure (fun s ↦ C s ω)).restrict (Set.Ioc 0 t)) := by fun_prop
    have hzero := (lintegral_eq_zero_iff' hmeas).1 hleft
    filter_upwards [hzero] with s hs
    simpa using hs
  have heq := pathIntegral_congr_ae hCvar hCcad.isRightContinuous hVae
  rw [heq]
  simp [pathIntegral]

omit [𝓕.IsRightContinuous] in
/-- On a nondecreasing path with jumps of size zero or one whose values are the sums of their jumps,
the integral of the jump indicator up to `t` is the value at `t`. -/
private lemma pathIntegral_jumpIndicator_eq_self {x : ℝ≥0 → ℝ} (hx : Monotone x)
    (hrc : IsRightContinuous x) (hx0 : x 0 = 0)
    (h01 : ∀ s, pathJump x s = 0 ∨ pathJump x s = 1)
    (hsum : ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ pathJump x (s : ℝ≥0)) ∧
      x t = ∑' s : Set.Iic t, pathJump x (s : ℝ≥0)) (t : ℝ≥0) :
    pathIntegral (fun s ↦ if pathJump x s = 0 then (0 : ℝ) else 1) x t = x t := by
  let v : ℝ≥0 → ℝ := fun s ↦ if pathJump x s = 0 then 0 else 1
  let Jt : Set ℝ≥0 := {s | s ∈ Set.Ioc 0 t ∧ pathJump x s ≠ 0}
  have hJt : Jt.Countable := by
    apply (countable_jump_support fun u ↦ (hsum u).1).mono
    intro s hs
    exact hs.2
  have hvar : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hx
  have hμfin : pathMeasure x (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hx hrc).1 0 t, hx0]
    simp
  have hvmeas : Measurable v := measurable_jumpIndicator
    (countable_jump_support fun u ↦ (hsum u).1)
  have hvint : IntegrableOn v (Set.Ioc 0 t) (pathMeasure x) :=
    IntegrableOn.of_bound hμfin hvmeas.aestronglyMeasurable 1 (ae_of_all _ norm_jumpIndicator_le_one)
  have hvintJ : IntegrableOn v Jt (pathMeasure x) :=
    hvint.mono_set fun s hs ↦ hs.1
  have hinter : Set.Ioc 0 t ∩ Jt = Jt := by
    apply Set.inter_eq_right.mpr
    intro s hs
    exact hs.1
  have hInt : ∫ s in Set.Ioc 0 t, v s ∂pathMeasure x = ∫ s in Jt, v s ∂pathMeasure x := by
    calc
      ∫ s in Set.Ioc 0 t, v s ∂pathMeasure x =
          ∫ s in Set.Ioc 0 t, Jt.indicator v s ∂pathMeasure x := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        by_cases hj : pathJump x s = 0
        · rw [Set.indicator_of_notMem (by simp [Jt, hj])]
          simp [v, hj]
        · rw [Set.indicator_of_mem (show s ∈ Jt from ⟨hs, hj⟩)]
      _ = ∫ s in Set.Ioc 0 t ∩ Jt, v s ∂pathMeasure x :=
        setIntegral_indicator hJt.measurableSet
      _ = ∫ s in Jt, v s ∂pathMeasure x := by rw [hinter]
  have hterm (s : Jt) : (pathMeasure x).real {(s : ℝ≥0)} • v (s : ℝ≥0) =
      pathJump x (s : ℝ≥0) := by
    have hj1 : pathJump x (s : ℝ≥0) = 1 := (h01 (s : ℝ≥0)).resolve_left s.2.2
    rw [measureReal_def, (Kallenberg.Internal.Compensator.pathMeasure_spec hx hrc).2.1 (s : ℝ≥0), hj1]
    simp [v, hj1]
  have hIntCount : ∫ s in Jt, v s ∂pathMeasure x =
      ∑' s : Jt, pathJump x (s : ℝ≥0) := by
    rw [setIntegral_countable v hJt hvintJ]
    exact tsum_congr hterm
  let g : Set.Iic t → ℝ := fun s ↦ pathJump x (s : ℝ≥0)
  let f : Jt → ℝ := fun s ↦ pathJump x (s : ℝ≥0)
  let i : Function.support g → Jt := fun s ↦
    ⟨s.1.1, ⟨⟨pos_iff_ne_zero.mpr fun hs ↦ s.2 (by
      change pathJump x (s.1 : ℝ≥0) = 0
      rw [show (s.1 : ℝ≥0) = 0 from hs]
      exact Kallenberg.Internal.Compensator.pathJump_zero x), s.1.2⟩, s.2⟩⟩
  have hi : Function.Injective i := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Jt ↦ (z : ℝ≥0)) hab
  have hfi : Function.support f ⊆ Set.range i := by
    intro a ha
    have ha0 : pathJump x (a : ℝ≥0) ≠ 0 := ha
    let b : Function.support g := ⟨⟨a.1, a.2.1.2⟩, ha0⟩
    refine ⟨b, ?_⟩
    apply Subtype.ext
    rfl
  have hreindex : (∑' s : Jt, pathJump x (s : ℝ≥0)) =
      ∑' s : Set.Iic t, pathJump x (s : ℝ≥0) := by
    exact tsum_eq_tsum_of_ne_zero_bij i hi hfi (fun _ ↦ rfl)
  rw [((pathIntegral_spec hvar hrc).2.2.2 hx).2 v t, hInt, hIntCount, hreindex]
  exact (hsum t).2.symm

/-- The terminal value of a process stopped at a deterministic time is its value at that time. -/
private lemma terminalValue_stopped_const {A : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (hmono : Monotone fun u ↦ ENNReal.ofReal (A u ω)) :
    terminalValue (stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0))) ω = ENNReal.ofReal (A t ω) := by
  unfold terminalValue
  refine le_antisymm (iSup_le fun u ↦ ?_) ?_
  · rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply]
    exact hmono (min_le_right u t)
  · have ht : stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0)) t ω = A t ω := by
      rw [Kallenberg.Internal.BrownianCalculus.stoppedProcess_const_apply, min_self]
    rw [← ht]
    exact le_iSup (fun u : ℝ≥0 ↦ ENNReal.ofReal
      (stoppedProcess A (fun _ ↦ (t : WithTop ℝ≥0)) u ω)) t

omit [IsProbabilityMeasure P] in
/-- The value at time `u` of a Poisson counting process has the corresponding Poisson law. -/
private lemma hasLaw_natCast_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (u : ℝ≥0) :
    HasLaw (N u) (poissonMeasure (c * u)) P := by
  have h0 := hN.hasLaw_increment 0 u
  simp only [zero_add] at h0
  have hN0 : (fun ω ↦ N u ω - N 0 ω) =ᵐ[P] N u := by
    filter_upwards [hN.zero_ae] with ω hω
    simp [hω]
  exact h0.congr hN0.symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An everywhere-increasing version of a Poisson counting process has a locally integrable limit.
-/
private lemma hasLocallyIntegrableLimit_of_indistinguishable_poisson
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    {N' : ℝ≥0 → Ω → ℝ} (hN' : IsIncreasingProcess 𝓕 N')
    (hNN' : Indistinguishable P (fun t ω ↦ (N t ω : ℝ)) N') :
    HasLocallyIntegrableLimit 𝓕 P N' := by
  refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0),
    Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P, fun n ↦ ?_⟩
  have hmono (ω : Ω) : Monotone fun u ↦ ENNReal.ofReal (N' u ω) := fun _ _ hst ↦
    ENNReal.ofReal_le_ofReal (hN'.mono ω hst)
  have hterm : (fun ω ↦ terminalValue (stoppedProcess N'
      (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) ω) = fun ω ↦ ENNReal.ofReal (N' (n : ℝ≥0) ω) :=
    funext fun ω ↦ terminalValue_stopped_const (hmono ω)
  change ∫⁻ ω, terminalValue (stoppedProcess N'
    (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) ω ∂P < ∞
  rw [hterm]
  calc
    ∫⁻ ω, ENNReal.ofReal (N' (n : ℝ≥0) ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (N (n : ℝ≥0) ω : ℝ) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hNN'.ae_eq_eval (n : ℝ≥0)] with ω hω
      rw [hω]
    _ = ∫⁻ ω, (N (n : ℝ≥0) ω : ℝ≥0∞) ∂P := by simp only [ENNReal.ofReal_natCast]
    _ = (c * (n : ℝ≥0) : ℝ≥0∞) := by
      have h := (hasLaw_natCast_of_isPoissonCounting hN (n : ℝ≥0)).lintegral_comp
        (f := fun k : ℕ ↦ (k : ℝ≥0∞)) (by fun_prop)
      rw [Kallenberg.Internal.PointProcesses.lintegral_natCast_poissonMeasure] at h
      exact h
    _ < ∞ := ENNReal.coe_lt_top

/-- The linear deterministic process is the compensator of an everywhere-increasing version of a
Poisson counting process with independent future increments. -/
private lemma isCompensator_of_indistinguishable_poisson (h𝓕 : 𝓕.IsCompleteFor P)
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P)
    {N' : ℝ≥0 → Ω → ℝ} (hN' : IsIncreasingProcess 𝓕 N')
    (hNN' : Indistinguishable P (fun t ω ↦ (N t ω : ℝ)) N') :
    IsCompensator 𝓕 P N' (fun t _ ↦ (c : ℝ) * (t : ℝ)) := by
  have hM := (isPredictableCovariation_sub_of_isPoissonCounting hN hind).1
  have hLM := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1.1
  have hLM' : IsLocalMartingale 𝓕 P fun t ω ↦ N' t ω - (c : ℝ) * (t : ℝ) := by
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hLM ?_
    filter_upwards [hNN'] with ω hω t
    rw [hω t]
  exact {
    isIncreasingProcess := Kallenberg.Internal.PointProcesses.isIncreasingProcess_const_mul_time 𝓕 c
    hasLocallyIntegrableLimit := Kallenberg.Internal.PointProcesses.hasLocallyIntegrableLimit_const_mul_time 𝓕 P c
    isPredictable := Kallenberg.Internal.PointProcesses.isStronglyPredictable_const_mul_time 𝓕 c
    isLocalMartingale := hLM'
    isRightContinuous := .of_forall hN'.isRightContinuous }

/-- At positive rate, the jump indicator of a Poisson counting process is not predictable. -/
private lemma not_isPredictableProcess_jumpIndicator (h𝓕 : 𝓕.IsCompleteFor P)
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P)
    {V : ℝ≥0 → Ω → ℝ}
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1)
    (hc : 0 < c) (hpred : IsPredictableProcess 𝓕 P V) : False := by
  obtain ⟨V', hV'pred, hVV'⟩ := hpred
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (N t ω : ℝ) :=
    hN.pureJump_ae.mono fun _ hp ↦ (isCadlag_natCast_of_isPureJumpPath hp).isRightContinuous
  have hgood : ∀ᵐ ω ∂P, (N 0 ω : ℝ) = 0 ∧ Monotone fun t ↦ (N t ω : ℝ) := by
    filter_upwards [hN.zero_ae, hN.monotone_ae] with ω h0 hmono
    refine ⟨by exact_mod_cast h0, ?_⟩
    intro s t hst
    change (N s ω : ℝ) ≤ (N t ω : ℝ)
    exact_mod_cast hmono hst
  obtain ⟨N', hN'inc, hNN'⟩ :=
    (Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable h𝓕 hind.adapted hrc).2 hgood
  have hcomp := isCompensator_of_indistinguishable_poisson h𝓕 hN hind hN'inc hNN'
  have hN'int := hasLocallyIntegrableLimit_of_indistinguishable_poisson hN hN'inc hNN'
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0
  have hWpred : Measurable[𝓕.predictable] (Function.uncurry W) := by
    let U : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ENNReal.ofReal (V' t ω)
    have hU : Measurable[𝓕.predictable] (Function.uncurry U) :=
      ENNReal.measurable_ofReal.comp hV'pred.measurable
    have hWeq : Function.uncurry W = (Set.Ioc 0 1 ×ˢ (Set.univ : Set Ω)).indicator
        (Function.uncurry U) := by
      funext p
      rcases p with ⟨t, ω⟩
      by_cases ht : t ∈ Set.Ioc 0 1
      · change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = _
        rw [ite_eq_left ht, Set.indicator_of_mem (Set.mem_prod.mpr ⟨ht, Set.mem_univ _⟩)]
        rfl
      · change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = _
        rw [ite_eq_right ht, Set.indicator_of_notMem (by simp [ht])]
    rw [hWeq]
    exact hU.indicator (measurableSet_predictable_Ioc_prod 0 1 MeasurableSet.univ)
  have hdual := (Kallenberg.Internal.Compensator.isCompensator_iff_lintegral_eq h𝓕 hN'inc hN'int
    (Kallenberg.Internal.PointProcesses.isIncreasingProcess_const_mul_time 𝓕 c)
    (Kallenberg.Internal.PointProcesses.hasLocallyIntegrableLimit_const_mul_time 𝓕 P c)
    (Kallenberg.Internal.PointProcesses.isStronglyPredictable_const_mul_time 𝓕 c)).1 hcomp W hWpred
  have hleft : (fun ω ↦ stieltjesLIntegral W N' ω) =ᵐ[P]
      (fun ω ↦ (N 1 ω : ℝ≥0∞)) := by
    filter_upwards [hN.zero_ae, hN.monotone_ae, hN.pureJump_ae,
      ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN, hNN', hVV']
      with ω hzero hmono hpure hjumps hNeq hVeq
    let x : ℝ≥0 → ℝ := fun s ↦ (N s ω : ℝ)
    let v : ℝ≥0 → ℝ := fun s ↦ if pathJump x s = 0 then 0 else 1
    have hx : Monotone x := by
      intro s t hst
      change (N s ω : ℝ) ≤ (N t ω : ℝ)
      exact_mod_cast hmono hst
    have hxc : IsCadlag x := isCadlag_natCast_of_isPureJumpPath hpure
    have hvarx : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hx
    have hJ : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable :=
      countable_jump_support fun t ↦ (hjumps.2.2 t).1
    have hvmeas : Measurable v := measurable_jumpIndicator hJ
    have hμx : pathMeasure x (Set.Ioc 0 1) < ∞ := by
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hx hxc.isRightContinuous).1 0 1]
      simp [x, hzero]
    have hvint : IntegrableOn v (Set.Ioc 0 1) (pathMeasure x) :=
      IntegrableOn.of_bound hμx hvmeas.aestronglyMeasurable 1 (ae_of_all _ norm_jumpIndicator_le_one)
    have hpath : pathIntegral v x 1 = x 1 := by
      apply pathIntegral_jumpIndicator_eq_self hx hxc.isRightContinuous
      · simpa [x] using congrArg (fun n : ℕ ↦ (n : ℝ)) hzero
      · exact hjumps.2.1
      · exact hjumps.2.2
    have hreal : ∫ s in Set.Ioc 0 1, v s ∂pathMeasure x = x 1 := by
      rw [← ((pathIntegral_spec hvarx hxc.isRightContinuous).2.2.2 hx).2 v 1]
      exact hpath
    have hpathN : (fun t ↦ N' t ω) = x := funext fun t ↦ (hNeq t).symm
    have hWfun : (fun t ↦ W t ω) = (Set.Ioc 0 1).indicator
        (fun t ↦ ENNReal.ofReal (v t)) := by
      funext t
      by_cases ht : t ∈ Set.Ioc 0 1
      · rw [Set.indicator_of_mem ht]
        change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = _
        rw [ite_eq_left ht]
        congr 1
        rw [← hVeq t, hV]
      · rw [Set.indicator_of_notMem ht]
        change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = 0
        rw [ite_eq_right ht]
    unfold stieltjesLIntegral
    rw [hpathN, hWfun, lintegral_indicator measurableSet_Ioc]
    calc
      ∫⁻ s in Set.Ioc 0 1, ENNReal.ofReal (v s) ∂pathMeasure x =
          ENNReal.ofReal (∫ s in Set.Ioc 0 1, v s ∂pathMeasure x) := by
        symm
        apply ofReal_integral_eq_lintegral_ofReal hvint
        exact ae_of_all _ fun s ↦ by by_cases hj : pathJump x s = 0 <;> simp [v, hj]
      _ = ENNReal.ofReal (x 1) := by rw [hreal]
      _ = (N 1 ω : ℝ≥0∞) := by simp [x]
  have hright : (fun ω ↦ stieltjesLIntegral W (fun t _ ↦ (c : ℝ) * (t : ℝ)) ω) =ᵐ[P] 0 := by
    filter_upwards [hN.zero_ae, hN.monotone_ae, hN.pureJump_ae,
      ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN, hVV']
      with ω hzero hmono hpure hjumps hVeq
    let x : ℝ≥0 → ℝ := fun s ↦ (N s ω : ℝ)
    let a : ℝ≥0 → ℝ := fun s ↦ (c : ℝ) * (s : ℝ)
    let v : ℝ≥0 → ℝ := fun s ↦ if pathJump x s = 0 then 0 else 1
    have ha : Monotone a := fun s t hst ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (NNReal.coe_nonneg c)
    have hac : Continuous a := continuous_const.mul NNReal.continuous_coe
    have hJ : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable :=
      countable_jump_support fun t ↦ (hjumps.2.2 t).1
    have hμJ : pathMeasure a {s : ℝ≥0 | pathJump x s ≠ 0} = 0 :=
      pathMeasure_eq_zero_of_countable ha hac.isRightContinuous hac hJ
    have hWfun : (fun t ↦ W t ω) = (Set.Ioc 0 1).indicator
        (fun t ↦ ENNReal.ofReal (v t)) := by
      funext t
      by_cases ht : t ∈ Set.Ioc 0 1
      · rw [Set.indicator_of_mem ht]
        change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = _
        rw [ite_eq_left ht]
        congr 1
        rw [← hVeq t, hV]
      · rw [Set.indicator_of_notMem ht]
        change (if t ∈ Set.Ioc 0 1 then ENNReal.ofReal (V' t ω) else 0) = 0
        rw [ite_eq_right ht]
    unfold stieltjesLIntegral
    rw [hWfun, lintegral_indicator measurableSet_Ioc]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_restrict_of_ae
    apply ae_eq_zero_of_support_subset_null hμJ
    intro s hs
    by_contra hj
    apply hs
    have hv0 : v s = 0 := by simp [v, not_not.mp hj]
    simp [hv0]
  have hzero : ∫⁻ ω, (N 1 ω : ℝ≥0∞) ∂P = 0 := by
    calc
      ∫⁻ ω, (N 1 ω : ℝ≥0∞) ∂P = ∫⁻ ω, stieltjesLIntegral W N' ω ∂P :=
        (lintegral_congr_ae hleft).symm
      _ = ∫⁻ ω, stieltjesLIntegral W (fun t _ ↦ (c : ℝ) * (t : ℝ)) ω ∂P := hdual
      _ = ∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hright
      _ = 0 := by simp
  have hmean := (hasLaw_natCast_of_isPoissonCounting hN 1).lintegral_comp
    (f := fun k : ℕ ↦ (k : ℝ≥0∞)) (by fun_prop)
  rw [Kallenberg.Internal.PointProcesses.lintegral_natCast_poissonMeasure] at hmean
  rw [hmean] at hzero
  exact (ENNReal.coe_pos.mpr hc).ne' (by simpa using hzero)

/-- The Stieltjes integral of the jump indicator against the compensated Poisson process is
indistinguishable from the original counting process. -/
private lemma indistinguishable_finiteVariationIntegral_compensated
    {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : ∀ t ω, M t ω = (N t ω : ℝ) - c * t)
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) :
    Indistinguishable P (finiteVariationIntegral V M) (fun t ω ↦ (N t ω : ℝ)) := by
  filter_upwards [hN.zero_ae, hN.monotone_ae, hN.pureJump_ae,
    ae_pathJump_eq_zero_or_one_of_isPoissonCounting hN]
    with ω hzero hmono hpure hjumps
  let x : ℝ≥0 → ℝ := fun s ↦ (N s ω : ℝ)
  let a : ℝ≥0 → ℝ := fun s ↦ (c : ℝ) * (s : ℝ)
  let v : ℝ≥0 → ℝ := fun s ↦ if pathJump x s = 0 then 0 else 1
  have hx : Monotone x := by
    intro s t hst
    change (N s ω : ℝ) ≤ (N t ω : ℝ)
    exact_mod_cast hmono hst
  have hxc : IsCadlag x := isCadlag_natCast_of_isPureJumpPath hpure
  have ha : Monotone a := fun s t hst ↦
    mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (NNReal.coe_nonneg c)
  have hac : Continuous a := continuous_const.mul NNReal.continuous_coe
  have hvarx : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hx
  have hvara : LocallyBoundedVariationOn a Set.univ := locallyBoundedVariationOn_of_monotone ha
  have hJ : {s : ℝ≥0 | pathJump x s ≠ 0}.Countable :=
    countable_jump_support fun t ↦ (hjumps.2.2 t).1
  have hvmeas : Measurable v := measurable_jumpIndicator hJ
  intro t
  have hμx : pathMeasure x (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hx hxc.isRightContinuous).1 0 t]
    simp [x, hzero]
  have hμa : pathMeasure a (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 0 t]
    exact ENNReal.ofReal_lt_top
  have hvx : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) := by
    rw [((pathIntegral_spec hvarx hxc.isRightContinuous).2.2.2 hx).1]
    exact IntegrableOn.of_bound hμx hvmeas.aestronglyMeasurable 1 (ae_of_all _ norm_jumpIndicator_le_one)
  have hva : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure a) := by
    rw [((pathIntegral_spec hvara hac.isRightContinuous).2.2.2 ha).1]
    exact IntegrableOn.of_bound hμa hvmeas.aestronglyMeasurable 1 (ae_of_all _ norm_jumpIndicator_le_one)
  have hsub := pathIntegral_sub_integrator hvarx hxc.isRightContinuous hvara hac.isRightContinuous hvx hva
  have hNx : pathIntegral v x t = x t := by
    apply pathIntegral_jumpIndicator_eq_self hx hxc.isRightContinuous
    · simpa [x] using congrArg (fun n : ℕ ↦ (n : ℝ)) hzero
    · exact hjumps.2.1
    · exact hjumps.2.2
  have hAz : pathIntegral v a t = 0 :=
    pathIntegral_jumpIndicator_eq_zero_of_continuous hJ ha hac.isRightContinuous hac t
  change pathIntegral (fun s ↦ V s ω) (fun s ↦ M s ω) t = (N t ω : ℝ)
  have hfunM : (fun s ↦ M s ω) = fun s ↦ x s - a s := by
    funext s
    simp [x, a, hM]
  have hfunV : (fun s ↦ V s ω) = v := by
    funext s
    exact hV s ω
  rw [hfunM, hfunV, hsub, hNx, hAz, sub_zero]

omit [𝓕.IsRightContinuous] in
/-- The zero process is a signed compensator of itself. -/
private lemma isSignedCompensator_zero :
    IsSignedCompensator 𝓕 P (0 : ℝ≥0 → Ω → ℝ) 0 := by
  have hzeroPred : IsPredictableProcess 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
    refine ⟨0, ?_, .of_forall fun _ _ ↦ rfl⟩
    exact (measurable_const : Measurable[𝓕.predictable]
      (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))).stronglyMeasurable
  have hzeroVar : HasLocallyIntegrableVariation 𝓕 P (0 : ℝ≥0 → Ω → ℝ) := by
    refine ⟨hasLocallyFiniteVariation_zero (P := P), ?_⟩
    refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    simp only [stoppedProcess_const_top]
    have hconst : eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ = 0 :=
      eVariationOn.constant_on (by simp)
    simp [hconst]
  have hzeroLM : IsLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) := {
    stronglyAdapted := stronglyAdapted_zero ℝ 𝓕
    exists_localizing := by
      refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
      have h : (fun t ω ↦ stoppedProcess (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ))
          (fun _ ↦ ⊤) t ω - (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) 0 ω) = 0 := by
        funext t ω
        simp
      rw [h]
      exact mod_cast martingale_zero ℝ 𝓕 P }
  exact {
    isCadlag := .of_forall fun _ ↦ (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ)).isCadlag
    isPredictableProcess := hzeroPred
    isCadlag_compensator := .of_forall fun _ ↦
      (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ)).isCadlag
    zero := .of_forall fun _ ↦ rfl
    hasLocallyIntegrableVariation := hzeroVar
    isLocalMartingale := by
      convert hzeroLM using 1; simp }

omit [𝓕.IsRightContinuous] in
/-- If the jump-indicator integral of a covariation vanishes, it is the predictable covariation
between the zero process and the same local martingale. -/
private lemma isPredictableCovariation_zero_of_pathIntegral_eq_zero (h𝓕 : 𝓕.IsCompleteFor P)
    {V L C : ℝ≥0 → Ω → ℝ}
    (hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathIntegral (fun s ↦ V s ω) (fun s ↦ C s ω) t = 0) :
    Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ 0) ∧
      IsPredictableCovariation 𝓕 P (fun _ _ ↦ 0) L (finiteVariationIntegral V C) := by
  have hind : Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ 0) := by
    filter_upwards [hzero] with ω hω t
    exact hω t
  have hbase : IsPredictableCovariation 𝓕 P (fun _ _ ↦ 0) L (fun _ _ ↦ 0) := by
    unfold IsPredictableCovariation
    exact IsSignedCompensator.congr h𝓕 isSignedCompensator_zero
      (.of_forall fun _ _ ↦ by simp) (.of_forall fun _ _ ↦ rfl)
  exact ⟨hind, IsPredictableCovariation.congr h𝓕 hbase (.of_forall fun _ _ ↦ rfl)
    (.of_forall fun _ _ ↦ rfl) hind.symm⟩

open Classical in
/-- Check of `IsL2MartingaleIntegral`: identity (ii) of Theorem 20.2 alone can give a wrong value if
the integrand is not predictable. For the compensated Poisson process `M_t = N_t - c t`, let `V_t`
be `1` at the jump times of `N`, and `0` elsewhere. This bounded process is adapted, and
`V · ⟨M, L⟩ = 0` for every local `L²`-martingale `L`, so that the process `0` satisfies (ii). But
the Stieltjes integral `V · M` is `N`. For `c > 0`, `V` is not predictable. -/
theorem isPredictableCovariation_zero_and_not_isPredictableProcess_of_isPoissonCounting
    (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P)
    {M V : ℝ≥0 → Ω → ℝ} (hM : ∀ t ω, M t ω = (N t ω : ℝ) - c * t)
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) :
    Adapted 𝓕 V ∧
      (∀ L C : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P L → IsPredictableCovariation 𝓕 P M L C →
        Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ 0) ∧
          IsPredictableCovariation 𝓕 P (fun _ _ ↦ 0) L (finiteVariationIntegral V C)) ∧
      Indistinguishable P (finiteVariationIntegral V M) (fun t ω ↦ (N t ω : ℝ)) ∧
      (0 < c → ¬ IsPredictableProcess 𝓕 P V) := by
  have hfun : M = fun t ω ↦ (N t ω : ℝ) - c * t := funext fun t ↦ funext fun ω ↦ hM t ω
  have hbase := isPredictableCovariation_sub_of_isPoissonCounting hN hind
  have hMloc : IsLocalL2Martingale 𝓕 P M := by rw [hfun]; exact hbase.1
  have hQ : IsPredictableCovariation 𝓕 P M M (fun t _ ↦ (c : ℝ) * (t : ℝ)) := by
    rw [hfun]
    exact hbase.2
  refine ⟨adapted_jumpIndicator_of_isPoissonCounting h𝓕 hN hind hV, ?_,
    indistinguishable_finiteVariationIntegral_compensated hN hM hV, ?_⟩
  · intro L C hL hC
    exact isPredictableCovariation_zero_of_pathIntegral_eq_zero h𝓕
      (ae_pathIntegral_covariation_eq_zero h𝓕 hN hMloc hQ hL hC hV)
  · intro hc hpred
    exact not_isPredictableProcess_jumpIndicator h𝓕 hN hind hV hc hpred

end Kallenberg.Internal.Semimartingales
