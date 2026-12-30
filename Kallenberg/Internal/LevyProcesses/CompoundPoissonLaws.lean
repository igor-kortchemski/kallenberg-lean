/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.JumpProcess.CompoundPoisson
public import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.CadlagPaths

/-! # Compound Poisson processes in the sense of Chapter 13

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.CouplingAndTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The powers of a translation kernel are translates of convolution powers. -/
private theorem kernelPow_apply_of_map_translate {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [MeasurableAdd₂ S] {q : Measure S} [IsProbabilityMeasure q]
    {κ : Kernel S S} [IsMarkovKernel κ] (hκ : ∀ x, κ x = q.map fun y ↦ y + x) (n : ℕ) (x : S) :
    (κ ^ n) x = (q.convPower n).map (fun y ↦ y + x) := by
  have htrans (a : S) : Measurable (fun y : S ↦ y + a) := measurable_id.add measurable_const
  induction n generalizing x with
  | zero =>
      change Measure.dirac x = _
      rw [Measure.convPower.eq_1, Measure.map_dirac' (htrans x)]
      simp
  | succ n ih =>
      let _ : IsMarkovKernel (κ ^ n) := Kallenberg.Internal.JumpProcess.isMarkovKernel_pow κ n
      let _ : IsFiniteMeasure (q.convPower n) := Kallenberg.Internal.InfinitelyDivisible.isFiniteMeasure_convPower q n
      rw [pow_succ]
      change ((κ ^ n) ∘ₖ κ) x = _
      rw [Measure.convPower.eq_2]
      ext B hB
      rw [Kernel.comp_apply' _ _ _ hB, hκ x,
        lintegral_map ((κ ^ n).measurable_coe hB) (htrans x)]
      simp_rw [ih, Measure.map_apply (htrans _) hB]
      rw [Measure.conv,
        Measure.map_apply measurable_add ((htrans x) hB),
        Measure.prod_apply_symm (measurable_add ((htrans x) hB))]
      apply lintegral_congr
      intro y
      congr 1
      ext z
      simp only [Set.mem_preimage]
      constructor <;> intro h
      · simpa [add_assoc] using h
      · simpa [add_assoc] using h

/-- Convolution powers commute with nonnegative scalar multiplication. -/
private theorem convPower_smul {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S]
    [MeasurableAdd₂ S] {q : Measure S} [IsProbabilityMeasure q] (a : ℝ≥0) (n : ℕ) :
    ((a : ℝ≥0∞) • q).convPower n = (a : ℝ≥0∞) ^ n • q.convPower n := by
  induction n with
  | zero => simp [Measure.convPower]
  | succ n ih =>
      rw [Measure.convPower.eq_2, Measure.convPower.eq_2, ih,
        Measure.conv_smul_left, Measure.conv_smul_right, smul_smul, pow_succ]

/-- At zero, a Poisson mixture of a translation kernel is a compound-Poisson law. -/
private theorem poissonMixture_zero_apply_eq_compoundPoisson {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [MeasurableAdd₂ S]
    {q : Measure S} [IsProbabilityMeasure q] {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = q.map fun y ↦ y + x) (a : ℝ≥0) :
    Kallenberg.Internal.JumpProcess.poissonMixture κ a 1 0 = ((a : ℝ≥0∞) • q).compoundPoisson := by
  have hpow (n : ℕ) : (κ ^ n) 0 = q.convPower n := by
    simpa using kernelPow_apply_of_map_translate hκ n 0
  have hmass : ((a : ℝ≥0∞) • q).real Set.univ = (a : ℝ) := by
    rw [measureReal_def, Measure.smul_apply]
    simp
  change (Measure.sum fun n : ℕ ↦ (poissonMeasure (a * 1) {n}) • ((κ ^ n) 0)) = _
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.compoundPoisson, Measure.smul_apply,
    Measure.sum_apply _ hB]
  simp only [Measure.smul_apply, smul_eq_mul]
  simp_rw [hpow, convPower_smul, mul_one, hmass]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  simp only [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- A Poisson mixture of a translation kernel is translation invariant. -/
private theorem poissonMixture_apply_eq_map {S : Type*} [NormedAddCommGroup S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [MeasurableAdd₂ S]
    {q : Measure S} [IsProbabilityMeasure q] {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : ∀ x, κ x = q.map fun y ↦ y + x) (a t : ℝ≥0) (x : S) :
    Kallenberg.Internal.JumpProcess.poissonMixture κ a t x =
      (Kallenberg.Internal.JumpProcess.poissonMixture κ a t 0).map (fun y ↦ y + x) := by
  have htrans : Measurable (fun y : S ↦ y + x) := measurable_id.add measurable_const
  change (Measure.sum fun n : ℕ ↦ (poissonMeasure (a * t) {n}) • ((κ ^ n) x)) =
    (Measure.sum fun n : ℕ ↦ (poissonMeasure (a * t) {n}) • ((κ ^ n) 0)).map _
  rw [Measure.map_sum htrans.aemeasurable]
  simp_rw [Measure.map_smul _ htrans.aemeasurable, kernelPow_apply_of_map_translate hκ]
  simp

/-- Increment probabilities for a process with translation-invariant transition kernels. -/
private theorem measure_sub_inter_of_hasTransitionKernels {Ω S ι : Type*} [LinearOrder ι] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup S] [MeasurableSpace S]
    [MeasurableAdd₂ S] [MeasurableNeg S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    {μ : ι → ι → Kernel S S} (hX : HasTransitionKernels X 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → ∀ x, μ s t x = (μ s t 0).map (fun y ↦ y + x))
    {s t : ι} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A)
    {B : Set S} (hB : MeasurableSet B) :
    P ((fun ω ↦ X t ω - X s ω) ⁻¹' B ∩ A) = μ s t 0 B * P A := by
  have hm (r : ι) : Measurable (X r) := (hX.adapted r).mono (𝓕.le r) le_rfl
  have hD : Measurable fun ω ↦ X t ω - X s ω := (hm t).sub (hm s)
  have hMarkov := hX.isMarkovKernel hst
  have hjoint : (P.restrict A).map (fun ω ↦ (X s ω, X t ω)) =
      (P.restrict A).map (X s) ⊗ₘ μ s t := by
    refine Measure.ext_prod fun {C E} hC hE ↦ ?_
    have h := congrArg (fun ν : Measure S ↦ ν E)
      ((Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓕.le s) (hX.adapted s)
        (hm t) (μ s t)).1 (hX.condProb hst) (X s ⁻¹' C ∩ A) ((hX.adapted s hC).inter hA))
    rw [Measure.compProd_apply_prod hC hE, Measure.restrict_map (hm s) hC,
      Measure.restrict_restrict (hm s hC), Measure.map_apply ((hm s).prodMk (hm t)) (hC.prod hE)]
    simp only [Measure.bind_apply hE (μ s t).aemeasurable, Measure.map_apply (hm t) hE] at h
    rw [← h, Measure.restrict_apply (((hm s).prodMk (hm t)) (hC.prod hE)),
      Measure.restrict_apply (hm t hE)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  let Sset : Set (S × S) := {p : S × S | p.2 - p.1 ∈ B}
  have hS : MeasurableSet Sset := (measurable_snd.sub measurable_fst) hB
  have h := congrArg (fun ν : Measure (S × S) ↦ ν Sset) hjoint
  simp only [Measure.map_apply ((hm s).prodMk (hm t)) hS, Measure.compProd_apply hS] at h
  rw [Measure.restrict_apply (((hm s).prodMk (hm t)) hS)] at h
  refine h.trans ?_
  have hconst (x : S) : μ s t x (Prod.mk x ⁻¹' Sset) = μ s t 0 B := by
    change μ s t x {y : S | y - x ∈ B} = μ s t 0 B
    have htrans : Measurable (fun y : S ↦ y + x) := measurable_id.add measurable_const
    have hsub : MeasurableSet {y : S | y - x ∈ B} := (measurable_id.sub measurable_const) hB
    rw [hμ s t hst x, Measure.map_apply htrans hsub]
    congr 1
    ext y
    simp
  simp only [hconst]
  rw [lintegral_const, Measure.map_apply (hm s) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

/-- The increment law of a process with translation-invariant transition kernels. -/
private theorem map_sub_eq_of_hasTransitionKernels {Ω S ι : Type*} [LinearOrder ι] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup S] [MeasurableSpace S]
    [MeasurableAdd₂ S] [MeasurableNeg S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    {μ : ι → ι → Kernel S S} (hX : HasTransitionKernels X 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → ∀ x, μ s t x = (μ s t 0).map (fun y ↦ y + x))
    {s t : ι} (hst : s ≤ t) : P.map (fun ω ↦ X t ω - X s ω) = μ s t 0 := by
  have hm (r : ι) : Measurable (X r) := (hX.adapted r).mono (𝓕.le r) le_rfl
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (f := fun ω : Ω ↦ X t ω - X s ω) ((hm t).sub (hm s)) hB]
  have h := measure_sub_inter_of_hasTransitionKernels hX hμ hst MeasurableSet.univ hB
  simpa using h

/-- A centered random-walk composition with Poisson counting paths is continuous in probability. -/
private theorem tendstoInMeasure_comp_sub {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup S]
    {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0} (hN : IsPoissonCounting N c P) (t : ℝ≥0) :
    TendstoInMeasure P (fun s ω ↦ Y (N s ω) ω - Y (N 0 ω) ω) (𝓝 t)
      (fun ω ↦ Y (N t ω) ω - Y (N 0 ω) ω) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hPoisson (a b : ℝ≥0) :
      P.real {ω | N (a + b) ω - N a ω ≠ 0} = 1 - Real.exp (-((c * b : ℝ≥0) : ℝ)) := by
    have h := (hN.hasLaw_increment a b).measureReal_eq (p := fun n : ℕ ↦ n ≠ 0)
      (measurableSet_singleton 0).compl
    rw [show {n : ℕ | n ≠ 0} = {0}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_real_singleton] at h
    simpa using h
  have hbound (s : ℝ≥0) :
      P.real {ω | ε ≤ dist (Y (N s ω) ω - Y (N 0 ω) ω)
        (Y (N t ω) ω - Y (N 0 ω) ω)} ≤ 1 - Real.exp (-(c : ℝ) * dist s t) := by
    have hsub : {ω | ε ≤ dist (Y (N s ω) ω - Y (N 0 ω) ω)
        (Y (N t ω) ω - Y (N 0 ω) ω)} ⊆ {ω | N s ω ≠ N t ω} := by
      intro ω hω hNeq
      change ε ≤ dist (Y (N s ω) ω - Y (N 0 ω) ω) (Y (N t ω) ω - Y (N 0 ω) ω) at hω
      rw [hNeq, dist_self] at hω
      exact (not_le_of_gt hε) hω
    calc
      P.real {ω | ε ≤ dist (Y (N s ω) ω - Y (N 0 ω) ω)
          (Y (N t ω) ω - Y (N 0 ω) ω)} ≤ P.real {ω | N s ω ≠ N t ω} :=
        measureReal_mono hsub
      _ = 1 - Real.exp (-(c : ℝ) * dist s t) := by
        rcases le_total t s with hts | hst
        · have hset : {ω | N s ω ≠ N t ω} =ᵐ[P]
              {ω | N (t + (s - t)) ω - N t ω ≠ 0} := by
            filter_upwards [hN.monotone_ae] with ω hmono
            have hle : N t ω ≤ N s ω := hmono hts
            apply propext
            rw [add_tsub_cancel_of_le hts, Nat.sub_ne_zero_iff_lt]
            omega
          rw [measureReal_congr hset, hPoisson t (s - t)]
          have hdist : dist s t = ((s - t : ℝ≥0) : ℝ) := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hts)),
              NNReal.coe_sub hts]
          rw [hdist]
          simp
        · have hset : {ω | N s ω ≠ N t ω} =ᵐ[P]
              {ω | N (s + (t - s)) ω - N s ω ≠ 0} := by
            filter_upwards [hN.monotone_ae] with ω hmono
            have hle : N s ω ≤ N t ω := hmono hst
            apply propext
            rw [add_tsub_cancel_of_le hst, Nat.sub_ne_zero_iff_lt]
            omega
          rw [measureReal_congr hset, hPoisson s (t - s)]
          have hdist : dist s t = ((t - s : ℝ≥0) : ℝ) := by
            rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hst)),
              NNReal.coe_sub hst]
          rw [hdist]
          simp
  have hcont : Continuous (fun s : ℝ≥0 ↦ 1 - Real.exp (-(c : ℝ) * dist s t)) := by
    fun_prop
  have hlim : Tendsto (fun s : ℝ≥0 ↦ 1 - Real.exp (-(c : ℝ) * dist s t)) (𝓝 t) (𝓝 0) := by
    simpa using hcont.tendsto t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall hbound)

/-- Subtracting a constant preserves pure-jump paths. -/
private theorem isPureJumpPath_sub_const {S : Type*} [AddGroup S] {x : ℝ≥0 → S}
    (hx : IsPureJumpPath x) (a : S) : IsPureJumpPath fun t ↦ x t - a where
  eventually_right t := (hx.eventually_right t).mono fun s hs ↦ by rw [hs]
  eventually_left t := by
    obtain ⟨b, hb⟩ := hx.eventually_left t
    exact ⟨b - a, hb.mono fun s hs ↦ by rw [hs]⟩

/-- Check of `IsCompoundPoissonProcess`: if `X = Y ∘ N` is a compound Poisson process with jump law
`q` and rate `c`, in the sense of Chapter 13 of [kallenberg2021], then `X - X_0` is a compound
Poisson process with characteristic measure `c q`. -/
theorem isCompoundPoissonProcess_of_isCompoundPoisson {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {N : ℝ≥0 → Ω → ℕ}
    {q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) :
    IsCompoundPoissonProcess (fun t ω ↦ X t ω - X 0 ω) (c • q) P := by
  obtain ⟨κ, hκ, hpp⟩ := h
  let _ : IsMarkovKernel κ := hpp.isMarkovKernel
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Y (N t ω) ω
  let V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ Z t ω - Z 0 ω
  let W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X t ω - X 0 ω
  change IsCompoundPoissonProcess W (c • q) P
  have hEval : Measurable fun p : (ℕ → EuclideanSpace ℝ (Fin d)) × ℕ ↦ p.1 p.2 :=
    measurable_from_prod_countable_left fun n ↦ measurable_pi_apply n
  have hZm : ∀ t, Measurable (Z t) := by
    intro t
    exact hEval.comp ((measurable_pi_iff.2 hpp.measurable_chain).prodMk
      (hpp.isPoissonCounting.measurable t))
  have hZpp : IsPseudoPoisson Z Y N κ c P :=
    { hpp with ae_eq := Eventually.of_forall fun ω t ↦ rfl }
  have hZcp : IsCompoundPoisson Z Y N q c P := ⟨κ, hκ, hZpp⟩
  have hpath : (fun ω t ↦ W t ω) =ᵐ[P] (fun ω t ↦ V t ω) := by
    filter_upwards [hpp.ae_eq, hpp.isPoissonCounting.zero_ae] with ω hX hN0
    funext t
    change X t ω - X 0 ω = Y (N t ω) ω - Y (N 0 ω) ω
    rw [hX t, hX 0, hN0]
  have hZpj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Z t ω := by
    filter_upwards [hpp.isPoissonCounting.pureJump_ae] with ω hp
    exact Kallenberg.Internal.JumpProcess.isPureJumpPath_comp_of_isPureJumpPath
      (Y := fun n ↦ Y n ω) hp
  have hVpj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ V t ω := by
    filter_upwards [hZpj] with ω hp
    exact isPureJumpPath_sub_const hp (Z 0 ω)
  have hp2 : HasStationaryIncrements Z P ∧ ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ Z t ω - Z s ω) inferInstance)
        (Filtration.induced Z hZm s) P := by
    apply ((Kallenberg.Internal.JumpProcess.compoundPoisson_tfae hZm hZpj).out 3 2).mp
    refine ⟨Ω, m, P, id, Y, N, q, c, inferInstance, MeasurePreserving.id P,
      Function.surjective_id, inferInstance, ?_⟩
    simpa [Function.comp_def] using hZcp
  have hZindep : HasIndepIncrements Z P :=
    hasIndepIncrements_of_indep_past hZm hp2.2
  have hWzero : ∀ᵐ ω ∂P, W 0 ω = 0 := by
    exact Eventually.of_forall fun ω ↦ sub_self (X 0 ω)
  have hWstat : HasStationaryIncrements W P := by
    intro s t h
    have hz : IdentDistrib (fun ω ↦ V (s + h) ω - V s ω)
        (fun ω ↦ V (t + h) ω - V t ω) P P := by
      simpa only [V, sub_sub_sub_cancel_right] using hp2.1 s t h
    have hs : (fun ω ↦ W (s + h) ω - W s ω) =ᵐ[P] (fun ω ↦ V (s + h) ω - V s ω) := by
      filter_upwards [hpath] with ω hω
      rw [congrFun hω (s + h), congrFun hω s]
    have ht : (fun ω ↦ W (t + h) ω - W t ω) =ᵐ[P] (fun ω ↦ V (t + h) ω - V t ω) := by
      filter_upwards [hpath] with ω hω
      rw [congrFun hω (t + h), congrFun hω t]
    have hleft : IdentDistrib (fun ω ↦ W (s + h) ω - W s ω)
        (fun ω ↦ V (s + h) ω - V s ω) P P :=
      (IdentDistrib.of_ae_eq hz.aemeasurable_fst hs.symm).symm
    have hright : IdentDistrib (fun ω ↦ V (t + h) ω - V t ω)
        (fun ω ↦ W (t + h) ω - W t ω) P P :=
      IdentDistrib.of_ae_eq hz.aemeasurable_snd ht.symm
    exact (hleft.trans hz).trans hright
  have hVindep : HasIndepIncrements V P := by
    intro n t ht
    simpa only [V, sub_sub_sub_cancel_right] using hZindep n t ht
  have hWindep : HasIndepIncrements W P := by
    intro n t ht
    refine iIndepFun.congr (fun i ↦ ?_) (hVindep n t ht)
    filter_upwards [hpath.symm] with ω hω
    rw [congrFun hω (t i.succ), congrFun hω (t i.castSucc)]
  have hWcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ W t ω := by
    filter_upwards [hpath, hVpj] with ω hω hp
    rw [hω]
    exact isCadlag_of_isPureJumpPath hp
  have hVcont : ∀ t, TendstoInMeasure P (fun s ω ↦ V s ω) (𝓝 t) (V t) := by
    intro t
    simpa [V, Z] using tendstoInMeasure_comp_sub (Y := Y) hpp.isPoissonCounting t
  have hWcont : ∀ t, TendstoInMeasure P (fun s ω ↦ W s ω) (𝓝 t) (W t) := by
    intro t
    refine TendstoInMeasure.congr (fun s ↦ ?_) ?_ (hVcont t)
    · filter_upwards [hpath.symm] with ω hω
      exact congrFun hω s
    · filter_upwards [hpath.symm] with ω hω
      exact congrFun hω t
  have hT := Kallenberg.Internal.JumpProcess.poissonMixture_hasTransitionKernels hZm hZpp
  have hμ : ∀ s t : ℝ≥0, s ≤ t → ∀ x,
      Kallenberg.Internal.JumpProcess.poissonMixture κ c (t - s) x =
        (Kallenberg.Internal.JumpProcess.poissonMixture κ c (t - s) 0).map (fun y ↦ y + x) := by
    intro s t _ x
    exact poissonMixture_apply_eq_map hκ c (t - s) x
  have hmap : P.map (V 1) = Kallenberg.Internal.JumpProcess.poissonMixture κ c 1 0 := by
    have hm := map_sub_eq_of_hasTransitionKernels hT hμ (show (0 : ℝ≥0) ≤ 1 by simp)
    simpa [V] using hm
  have hmap' : P.map (V 1) = (c • q).compoundPoisson := by
    rw [hmap]
    simpa using poissonMixture_zero_apply_eq_compoundPoisson hκ c
  have hVlaw : HasLaw (V 1) (c • q).compoundPoisson P :=
    ⟨((hZm 1).sub (hZm 0)).aemeasurable, hmap'⟩
  have hWlaw : HasLaw (W 1) (c • q).compoundPoisson P := by
    apply hVlaw.congr
    filter_upwards [hpath] with ω hω
    exact congrFun hω 1
  exact
    { zero := hWzero
      hasStationaryIncrements := hWstat
      hasIndepIncrements := hWindep
      tendstoInMeasure := hWcont
      isCadlag := hWcad
      hasLaw_one := hWlaw }

end Kallenberg.Internal.LevyProcesses
