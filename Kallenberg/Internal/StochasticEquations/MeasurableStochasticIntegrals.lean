/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SamplingTruncation
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability
public import Kallenberg.LimitTheorems.StrongLaws
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess

/-! # Stochastic integrals as measurable functionals of the law and the path

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v

open ContinuousMap
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.BrownianCalculus
attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.StochasticEquations

/-- The compact-open topology on `C(ℝ≥0, ℝ)` is Polish, hence completely metrizable; this local
instance provides the complete metric used by the convergence-in-measure statements below. -/
private noncomputable local instance upgradedIsCompletelyMetrizableSpace_continuousMap :
    TopologicalSpace.UpgradedIsCompletelyMetrizableSpace C(ℝ≥0, ℝ) :=
  letI : PolishSpace C(ℝ≥0, ℝ) :=
    Kallenberg.Internal.FunctionalConvergence.polishSpace_continuousMap
  TopologicalSpace.upgradeIsCompletelyMetrizable C(ℝ≥0, ℝ)

/-! ### The limit lemma -/

/-- If the running suprema of the differences of continuous paths converge to `0` in measure at
every time, then the paths converge in measure for the complete metric of `C(ℝ≥0, ℝ)`. -/
private lemma tendstoInMeasure_continuousMap_of_runningSup {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → Ω → C(ℝ≥0, ℝ)} (hF : ∀ n, Measurable (F n))
    {Y : Ω → C(ℝ≥0, ℝ)}
    (h : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ω ↦ runningSup (fun s (_ : Ω) ↦ F n ω s - Y ω s) t ω)
      atTop (fun _ : Ω ↦ (0 : ℝ≥0∞))) :
    TendstoInMeasure P F atTop Y := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hF n).aestronglyMeasurable)]
  intro ns hns
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ F (ns n) ω s - Y ω s
  have hZ : ∀ t : ℝ≥0, TendstoInMeasure P (fun n ω ↦ runningSup (Z n) t ω) atTop
      (fun _ : Ω ↦ (0 : ℝ≥0∞)) := by
    intro t
    exact (h t).comp hns.tendsto_atTop
  obtain ⟨φ, hφ_mono, hφ⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_subseq_ae_tendsto_runningSup hZ
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [hφ] with ω hω
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨T, hKT⟩ : ∃ T : ℝ≥0, ∀ s ∈ K, s ≤ T := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hxK, hxmax⟩ :=
        hK.exists_isMaxOn hne (continuousOn_id : ContinuousOn (fun s : ℝ≥0 ↦ s) K)
      exact ⟨x, fun s hs => hxmax hs⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, by simp [hne]⟩
  have hev : ∀ᶠ i in atTop, runningSup (Z (φ i)) T ω < ENNReal.ofReal ε :=
    (hω T).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  refine hev.mono fun i hi s hs => ?_
  have hsT : s ≤ T := hKT s hs
  have hle : edist (Y ω s) (F (ns (φ i)) ω s) ≤ runningSup (Z (φ i)) T ω := by
    rw [edist_eq_enorm_sub]
    have hsub : Y ω s - F (ns (φ i)) ω s = -(F (ns (φ i)) ω s - Y ω s) := by ring
    rw [hsub, enorm_neg]
    exact le_iSup₂ (f := fun u (_ : u ≤ T) ↦ ‖Z (φ i) u ω‖ₑ) s hsT
  have hlt : edist (Y ω s) (F (ns (φ i)) ω s) < ENNReal.ofReal ε := hle.trans_lt hi
  rw [edist_dist] at hlt
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt

/-- Used for [kallenberg2021], Proposition 18.26; a variant of [kallenberg2021], Proposition 5.32,
in the form needed for measurable functionals: a sequence of measurable maps
`F n : ProbabilityMeasure U × U → C(ℝ≥0, ℝ)` whose running suprema against a continuous process
converge to `0` in probability has a measurable limit functional `G`, independent of the probability
space and the filtration. -/
theorem exists_measurable_limit_functional {U : Type v} [MeasurableSpace U]
    (F : ℕ → ProbabilityMeasure U × U → C(ℝ≥0, ℝ)) (hF : ∀ n, Measurable (F n)) :
    ∃ G : ProbabilityMeasure U × U → C(ℝ≥0, ℝ), Measurable G ∧
      ∀ (Ω : Type u) (_m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → U) (μ : ProbabilityMeasure U) (Y : Ω → C(ℝ≥0, ℝ)),
        Measurable X → P.map X = (μ : Measure U) → Measurable Y →
        (∀ t : ℝ≥0, TendstoInMeasure P
          (fun n ω ↦ runningSup (fun s (_ : Ω) ↦ F n (μ, X ω) s - Y ω s) t ω) atTop
          (fun _ : Ω ↦ (0 : ℝ≥0∞))) →
        ∀ᵐ ω ∂P, G (μ, X ω) = Y ω := by
  classical
  let f : ℕ → U × ProbabilityMeasure U → C(ℝ≥0, ℝ) := fun n p ↦ F n (p.2, p.1)
  have hf : ∀ n, Measurable (f n) := fun n ↦
    (hF n).comp (measurable_snd.prodMk measurable_fst)
  obtain ⟨A, hA, g, hg, hprop⟩ :=
    Kallenberg.representationOfLimits (S := C(ℝ≥0, ℝ)) (U := U) f hf
  let G : ProbabilityMeasure U × U → C(ℝ≥0, ℝ) := fun p =>
    if h : p.1 ∈ A then g (p.2, ⟨p.1, h⟩) else 0
  have hG : Measurable G := by
    let s : Set (ProbabilityMeasure U × U) := {p | p.1 ∈ A}
    have hs : MeasurableSet s := hA.preimage measurable_fst
    refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
    · have hfun : Set.domRestrict s G = fun p : s =>
          g (p.1.2, ⟨p.1.1, p.2⟩) := by
        funext p
        have hp : p.1.1 ∈ A := p.2
        dsimp [Set.domRestrict, G]
        rw [dite_eq_left hp]
      rw [hfun]
      exact hg.comp ((measurable_snd.comp measurable_subtype_coe).prodMk
        ((measurable_fst.comp measurable_subtype_coe).subtype_mk (h := fun p => p.2)))
    · have hfun : Set.domRestrict (sᶜ : Set (ProbabilityMeasure U × U)) G =
          fun _ : ↥(sᶜ : Set (ProbabilityMeasure U × U)) => (0 : C(ℝ≥0, ℝ)) := by
        funext p
        have hp : ¬ p.1.1 ∈ A := fun h => p.2 (show p.1 ∈ s from h)
        dsimp [Set.domRestrict, G]
        rw [dite_eq_right hp]
      rw [hfun]
      exact measurable_const
  refine ⟨G, hG, ?_⟩
  intro Ω _ P _ X μ Y hX hlaw hY hrun
  have hlimY : TendstoInMeasure P (fun n ω ↦ F n (μ, X ω)) atTop Y :=
    tendstoInMeasure_continuousMap_of_runningSup
      (fun n ↦ (hF n).comp (measurable_const.prodMk hX)) hrun
  have hpropX := hprop Ω P X hX μ hlaw
  have hμ : μ ∈ A := hpropX.1.mp ⟨Y, hY, hlimY⟩
  have hlimG : TendstoInMeasure P (fun n ω ↦ F n (μ, X ω)) atTop
      (fun ω ↦ g (X ω, ⟨μ, hμ⟩)) := by
    simpa [f] using hpropX.2 hμ
  have heq := tendstoInMeasure_ae_unique hlimY hlimG
  filter_upwards [heq] with ω hω
  simpa [G, hμ] using hω.symm

/-! ### Lebesgue integrals and variation measures -/

/-- Weighted `L¹` convergence for bounded functions: if `∫ f n → 0` and `f n ≤ C` for a finite `C`,
then `∫ f n * ρ → 0` for every integrable `ρ`. -/
private lemma tendsto_lintegral_mul_of_tendsto_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ≥0∞} {ρ : α → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hρm : Measurable ρ)
    (hC : C ≠ ∞) (hbound : ∀ n a, f n a ≤ C)
    (hρ : ∫⁻ a, ρ a ∂μ < ∞)
    (hlim : Tendsto (fun n ↦ ∫⁻ a, f n a ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ a, f n a * ρ a ∂μ) atTop (𝓝 0) := by
  have htail : Tendsto (fun k : ℕ ↦ ∫⁻ a, (ρ a - ρ a ⊓ (k : ℝ≥0∞)) ∂μ) atTop (𝓝 0) := by
    have hF_meas : ∀ k : ℕ, Measurable fun a => ρ a - ρ a ⊓ (k : ℝ≥0∞) :=
      fun k ↦ hρm.sub (hρm.inf measurable_const)
    have h_bound : ∀ k : ℕ, (fun a => ρ a - ρ a ⊓ (k : ℝ≥0∞)) ≤ᵐ[μ] ρ :=
      fun _ ↦ Eventually.of_forall fun _ ↦ tsub_le_self
    have h_fin : ∫⁻ a, ρ a ∂μ ≠ ∞ := hρ.ne
    have h_lim : ∀ᵐ a ∂μ, Tendsto (fun k : ℕ => ρ a - ρ a ⊓ (k : ℝ≥0∞)) atTop (𝓝 0) := by
      filter_upwards [ae_lt_top hρm hρ.ne] with a ha
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ne_of_lt ha)
      have hev : ∀ᶠ k : ℕ in atTop, ρ a - ρ a ⊓ (k : ℝ≥0∞) = 0 := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hle : ρ a ≤ (k : ℝ≥0∞) := le_of_lt (hN.trans_le (by exact_mod_cast hk))
        rw [inf_eq_left.mpr hle, tsub_self]
      exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
    have := tendsto_lintegral_of_dominated_convergence' (μ := μ)
      (F := fun k a => ρ a - ρ a ⊓ (k : ℝ≥0∞)) (f := fun _ => 0) ρ
      (fun k ↦ (hF_meas k).aemeasurable) h_bound h_fin h_lim
    simpa using this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos (ne_of_gt hε)
  have hCtail : Tendsto (fun k : ℕ => C * ∫⁻ a, (ρ a - ρ a ⊓ (k : ℝ≥0∞)) ∂μ) atTop (𝓝 0) := by
    have := (ENNReal.continuous_const_mul hC).tendsto (0 : ℝ≥0∞)
    simpa [Function.comp_def] using this.comp htail
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.mp hCtail) (ε / 2) hε2)
  have hKfinite : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  have hKlim : Tendsto (fun n : ℕ => (K : ℝ≥0∞) * ∫⁻ a, f n a ∂μ) atTop (𝓝 0) := by
    have := (ENNReal.continuous_const_mul hKfinite).tendsto (0 : ℝ≥0∞)
    simpa [Function.comp_def] using this.comp hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.mp hKlim) (ε / 2) hε2)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hdecomp (a : α) : ρ a = ρ a ⊓ (K : ℝ≥0∞) + (ρ a - ρ a ⊓ (K : ℝ≥0∞)) := by
    rw [add_comm]
    exact (tsub_add_cancel_of_le (show ρ a ⊓ (K : ℝ≥0∞) ≤ ρ a from inf_le_left)).symm
  have hsplit : ∫⁻ a, f n a * ρ a ∂μ =
      ∫⁻ a, f n a * (ρ a ⊓ (K : ℝ≥0∞)) ∂μ + ∫⁻ a, f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ := by
    calc ∫⁻ a, f n a * ρ a ∂μ
        = ∫⁻ a, f n a * (ρ a ⊓ (K : ℝ≥0∞) + (ρ a - ρ a ⊓ (K : ℝ≥0∞))) ∂μ := by
          simp_rw [← hdecomp]
      _ = ∫⁻ a, (f n a * (ρ a ⊓ (K : ℝ≥0∞)) + f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞))) ∂μ := by
          simp_rw [mul_add]
      _ = _ := lintegral_add_left ((hf n).mul (hρm.inf measurable_const))
          (fun a => f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞)))
  have hterm1 : ∫⁻ a, f n a * (ρ a ⊓ (K : ℝ≥0∞)) ∂μ ≤ (K : ℝ≥0∞) * ∫⁻ a, f n a ∂μ := by
    calc ∫⁻ a, f n a * (ρ a ⊓ (K : ℝ≥0∞)) ∂μ
        ≤ ∫⁻ a, f n a * (K : ℝ≥0∞) ∂μ :=
          lintegral_mono fun a ↦ by gcongr; exact inf_le_right
      _ = (K : ℝ≥0∞) * ∫⁻ a, f n a ∂μ := by
          rw [lintegral_mul_const (K : ℝ≥0∞) (hf n)]
          ring
  have hterm2 : ∫⁻ a, f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ ≤
      C * ∫⁻ a, (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ := by
    calc ∫⁻ a, f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ
        ≤ ∫⁻ a, C * (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ :=
          lintegral_mono fun a ↦ by gcongr; exact hbound n a
      _ = C * ∫⁻ a, (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ :=
          lintegral_const_mul C (hρm.sub (hρm.inf measurable_const))
  calc ∫⁻ a, f n a * ρ a ∂μ
      = ∫⁻ a, f n a * (ρ a ⊓ (K : ℝ≥0∞)) ∂μ + ∫⁻ a, f n a * (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ := hsplit
    _ ≤ (K : ℝ≥0∞) * ∫⁻ a, f n a ∂μ + C * ∫⁻ a, (ρ a - ρ a ⊓ (K : ℝ≥0∞)) ∂μ :=
        add_le_add hterm1 hterm2
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN n hn) (hK K le_rfl)
    _ = ε := ENNReal.add_halves ε

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private noncomputable def sampledIndex (k : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈t * 2 ^ k⌉₊ - 1

private lemma sampledStep_toProcess_of_pos_of_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : 0 < t) (htk : t ≤ k) (ω : Ω) :
    (dyadicSampledStep W hW k).toProcess t ω = W (dyadicGridTime k (sampledIndex k t)) ω := by
  classical
  have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
  have hceil : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have hceil_le : ⌈t * 2 ^ k⌉₊ ≤ k * 2 ^ k := by
    apply Nat.ceil_le.2
    exact_mod_cast mul_le_mul_of_nonneg_right htk (by positivity : (0 : ℝ≥0) ≤ 2 ^ k)
  have hidx : sampledIndex k t < k * 2 ^ k := by
    dsimp [sampledIndex]
    omega
  let j : Fin (k * 2 ^ k) := ⟨sampledIndex k t, hidx⟩
  have hj : (j : ℕ) + 1 = ⌈t * 2 ^ k⌉₊ := by
    dsimp [j, sampledIndex]
    omega
  have hjcast : ((j : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
  have hleft : dyadicGridTime k j < t := by
    rw [dyadicGridTime, div_lt_iff₀ (by positivity)]
    have h := Nat.ceil_lt_add_one (a := t * 2 ^ k) (by positivity)
    rw [← hjcast] at h
    exact add_lt_add_iff_right 1 |>.mp h
  have hright : t ≤ dyadicGridTime k (j + 1) := by
    rw [dyadicGridTime, le_div_iff₀ (by positivity)]
    rw [Nat.cast_add, Nat.cast_one, hjcast]
    exact Nat.le_ceil _
  change (dyadicSampledStep W hW k).toProcess t ω = W (dyadicGridTime k j) ω
  rw [StepProcess.toProcess]
  simp only [dyadicSampledStep]
  rw [Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem]
    exact ⟨by exact_mod_cast hleft, by exact_mod_cast hright⟩
  · intro i _ hij
    apply Set.indicator_of_notMem
    rintro ⟨hli, hri⟩
    rcases lt_or_gt_of_ne hij with hji | hjj
    · have hle : dyadicGridTime k (i + 1) ≤ dyadicGridTime k j :=
        dyadicGridTime_mono k (by omega)
      have hleft' : (dyadicGridTime k j : WithTop ℝ≥0) < t := by exact_mod_cast hleft
      have hri' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (i + 1) := by exact_mod_cast hri
      have hle' : (dyadicGridTime k (i + 1) : WithTop ℝ≥0) ≤ dyadicGridTime k j := by exact_mod_cast hle
      exact (not_lt_of_ge (hri'.trans hle')) hleft'
    · have hle : dyadicGridTime k (j + 1) ≤ dyadicGridTime k i :=
        dyadicGridTime_mono k (by omega)
      have hli' : (dyadicGridTime k i : WithTop ℝ≥0) < t := by exact_mod_cast hli
      have hright' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (j + 1) := by exact_mod_cast hright
      have hle' : (dyadicGridTime k (j + 1) : WithTop ℝ≥0) ≤ dyadicGridTime k i := by exact_mod_cast hle
      exact (not_lt_of_ge (hright'.trans hle')) hli'
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim

private lemma gridTime_mul_pow (k : ℕ) : dyadicGridTime k (k * 2 ^ k) = k := by
  rw [dyadicGridTime, div_eq_iff (by positivity)]
  norm_cast

private lemma sampledStep_toProcess_eq_zero {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : t = 0 ∨ k < t) (ω : Ω) :
    (dyadicSampledStep W hW k).toProcess t ω = 0 := by
  classical
  rw [StepProcess.toProcess]
  apply Finset.sum_eq_zero
  intro j _
  apply Set.indicator_of_notMem
  rintro ⟨hl, hr⟩
  rcases ht with rfl | hkt
  · have hl' : (0 : WithTop ℝ≥0) < 0 := by
      calc
        (0 : WithTop ℝ≥0) = dyadicGridTime k (0 : ℕ) := by simp [dyadicGridTime]
        _ ≤ dyadicGridTime k j := by exact_mod_cast dyadicGridTime_mono k (Nat.zero_le _)
        _ < 0 := hl
    exact (lt_irrefl 0 hl')
  · have hjlt : (j : ℕ) < k * 2 ^ k := j.isLt
    have hle : dyadicGridTime k (j + 1) ≤ k := by
      calc
        dyadicGridTime k (j + 1) ≤ dyadicGridTime k (k * 2 ^ k) := dyadicGridTime_mono k (by omega)
        _ = k := gridTime_mul_pow k
    have hr' : (t : WithTop ℝ≥0) ≤ dyadicGridTime k (j + 1) := hr
    have hle' : (dyadicGridTime k (j + 1) : WithTop ℝ≥0) ≤ k := by exact_mod_cast hle
    exact (not_lt_of_ge (hr'.trans hle')) (by exact_mod_cast hkt)

private lemma abs_sampledStep_toProcess_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C) (k : ℕ) (t : ℝ≥0) (ω : Ω) :
    |(dyadicSampledStep W hW k).toProcess t ω| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg (W 0 ω)).trans (hbound _ _)
  by_cases ht0 : t = 0
  · rw [sampledStep_toProcess_eq_zero hW (Or.inl ht0), abs_zero]
    exact hC
  by_cases htk : t ≤ k
  · rw [sampledStep_toProcess_of_pos_of_le hW (bot_lt_iff_ne_bot.mpr ht0) htk]
    exact hbound _ _
  · rw [sampledStep_toProcess_eq_zero hW (Or.inr (lt_of_not_ge htk)), abs_zero]
    exact hC

private lemma tendsto_gridTime_sampledIndex {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun k ↦ dyadicGridTime k (sampledIndex k t)) atTop (𝓝 t) := by
  have hzero : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) := by
    apply NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    norm_num
  have hleftlim : Tendsto (fun k : ℕ ↦ t - (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hzero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleftlim tendsto_const_nhds
  · filter_upwards [] with k
    have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
    have hc : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
    have hj : sampledIndex k t + 1 = ⌈t * 2 ^ k⌉₊ := by
      dsimp [sampledIndex]
      omega
    have hjcast : ((sampledIndex k t : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
    change t - (2⁻¹ : ℝ≥0) ^ k ≤ dyadicGridTime k (sampledIndex k t)
    simp only [inv_pow]
    rw [← one_div]
    change t - 1 / 2 ^ k ≤ dyadicGridTime k (sampledIndex k t)
    rw [tsub_le_iff_right, dyadicGridTime, ← add_div, le_div_iff₀ (by positivity)]
    rw [hjcast]
    exact Nat.le_ceil _
  · filter_upwards [] with k
    have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
    have hc : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
    have hj : sampledIndex k t + 1 = ⌈t * 2 ^ k⌉₊ := by
      dsimp [sampledIndex]
      omega
    have hjcast : ((sampledIndex k t : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
    have hlt : dyadicGridTime k (sampledIndex k t) < t := by
      rw [dyadicGridTime, div_lt_iff₀ (by positivity)]
      have h := Nat.ceil_lt_add_one (a := t * 2 ^ k) (by positivity)
      rw [← hjcast] at h
      exact add_lt_add_iff_right 1 |>.mp h
    exact hlt.le

private lemma tendsto_sampledStep {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    (hcont : ∀ ω, Continuous fun t ↦ W t ω) {t : ℝ≥0} (ht : 0 < t) (ω : Ω) :
    Tendsto (fun k ↦ (dyadicSampledStep W hW k).toProcess t ω) atTop (𝓝 (W t ω)) := by
  have hgrid := (hcont ω).continuousAt.tendsto.comp (tendsto_gridTime_sampledIndex ht)
  apply hgrid.congr'
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
  have htk : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
  exact (sampledStep_toProcess_of_pos_of_le hW ht htk ω).symm

/-- A continuous semimartingale integrand `V` is still an integrand after taking absolute values. -/
private lemma isSemimartingaleIntegrand_abs {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X V : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegrand 𝓕 P X V) :
    IsSemimartingaleIntegrand 𝓕 P X (fun t ω => |V t ω|) := by
  obtain ⟨M, A, hXdec, hMV, hAV⟩ := h
  refine ⟨M, A, hXdec, ?_, ?_⟩
  · refine ⟨fun t => continuous_abs.comp_stronglyMeasurable (hMV.isStronglyProgressive t), ?_⟩
    filter_upwards [hMV.lt_top] with ω hω t
    have hcongr : (fun s => ‖|V s ω|‖ₑ ^ 2) = fun s => ‖V s ω‖ₑ ^ 2 := by
      funext s
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    simpa [hcongr] using hω t
  · refine ⟨fun t => continuous_abs.comp_stronglyMeasurable (hAV.isStronglyProgressive t), ?_⟩
    filter_upwards [hAV.lt_top] with ω hω t
    have hcongr : (fun s => ‖|V s ω|‖ₑ) = fun s => ‖V s ω‖ₑ := by
      funext s
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs, abs_abs]
    simpa [hcongr] using hω t

/-- A version of a semimartingale integral is strongly adapted in a complete filtration. -/
private lemma stronglyAdapted_of_isSemimartingaleIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) : StronglyAdapted 𝓕 Y := by
  obtain ⟨M, A, V', I, hXdec, hI, hAV, hVV, hYind⟩ := h
  have hIad : Adapted 𝓕 I := hI.isContinuousLocalMartingale.stronglyAdapted.adapted
  have hFad : Adapted 𝓕 (finiteVariationIntegral V' A) :=
    (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕
      hXdec.adapted_variation hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hAV).1
  have hsum : Adapted 𝓕 (fun t ω => I t ω + finiteVariationIntegral V' A t ω) := hIad.add hFad
  exact stronglyAdapted_of_indistinguishable h𝓕 hsum.stronglyAdapted hYind.symm

/-- For a solution of `(σ, b)`, each coordinate `X^i` has a continuous semimartingale decomposition,
with the explicit covariation and variation density. -/
private lemma exists_semimartingaleDecomposition_of_isSDESolution {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) (i : Fin d) :
    ∃ (M A : ℝ≥0 → Ω → ℝ),
      IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X ω t i) M A ∧
      (∀ᵐ ω ∂P, ∀ t, covariation 𝓕 P M M t ω =
        ∫ s in Set.Ioc 0 t, ∑ j, (σ s (X ω) i j) ^ 2 ∂lebesgueNNReal) ∧
      (∀ᵐ ω ∂P, pathVariationMeasure (fun s ↦ A s ω) =
        lebesgueNNReal.withDensity (fun s ↦ ‖b s (X ω) i‖ₑ)) := by
  have hiff := (Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX
  obtain ⟨hRC, hComp, hB, hAd, hInt, J, hJ, hEq⟩ := hiff
  have hBrc := Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec
    (B := fun t ω => B ω t) hComp hB
  have hξ : Measurable[𝓕 0] (fun ω => X ω 0 i) :=
    (continuous_apply i).measurable.comp (by simpa using hAd 0)
  let M : ℝ≥0 → Ω → ℝ := fun t ω => (∑ j, J i j t ω) + X ω 0 i
  let A : ℝ≥0 → Ω → ℝ := fun t ω => ∫ s in Set.Ioc 0 t, b s (X ω) i ∂lebesgueNNReal
  have hInt_i : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t,
      (∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞ := by
    filter_upwards [hInt] with ω hω
    intro t
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s _ => ?_) (hω t)
    have h1 : ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 ≤ ∑ i' : Fin d, ∑ j', ‖σ s (X ω) i' j'‖ₑ ^ 2 :=
      Finset.single_le_sum_of_canonicallyOrdered
        (f := fun i' : Fin d => ∑ j' : Fin r, ‖σ s (X ω) i' j'‖ₑ ^ 2) (Finset.mem_univ i)
    have h2 : ‖b s (X ω) i‖ₑ ≤ ∑ i' : Fin d, ‖b s (X ω) i'‖ₑ :=
      Finset.single_le_sum_of_canonicallyOrdered (f := fun i' : Fin d => ‖b s (X ω) i'‖ₑ)
        (Finset.mem_univ _)
    exact add_le_add h1 h2
  have hσmeas (j : Fin r) (ω : Ω) : Measurable fun s : ℝ≥0 => σ s (X ω) i j := by
    have hprog : IsStronglyProgressive 𝓕 fun s ω => σ s (X ω) :=
      isStronglyProgressive_comp_of_isProgressiveFunctional hσ hAd
    let e : Continuous fun M : Matrix (Fin d) (Fin r) ℝ => M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact measurable_section_of_isStronglyProgressive
      (V := fun s ω => σ s (X ω) i j)
      (fun t => e.comp_stronglyMeasurable (hprog t)) ω
  have hVb : IsStronglyProgressive 𝓕 fun s ω => b s (X ω) i := fun t =>
    (continuous_apply i).comp_stronglyMeasurable
      (isStronglyProgressive_comp_of_isProgressiveFunctional hb hAd t)
  have hMbracket := Kallenberg.Internal.BrownianCalculus.isCovariation_sum_isStochasticIntegral
    (d := r) hComp hBrc.2 (fun j => hJ i j)
  obtain ⟨hMsum, -, hCovSum⟩ := hMbracket
  have hξlc : IsContinuousLocalMartingale 𝓕 P (fun _ : ℝ≥0 => fun ω => X ω 0 i) :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) hξ).1
  have hM : IsContinuousLocalMartingale 𝓕 P M :=
    IsContinuousLocalMartingale.add hComp hMsum hξlc
  have hCovM := Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial hComp hMsum hMsum hCovSum hξ hξ
  have hCovM' : IsCovariation 𝓕 P M M
      (fun t ω => ∑ j, ∫ s in Set.Ioc 0 t, (σ s (X ω) i j) ^ 2 ∂lebesgueNNReal) := by
    simpa only [M] using hCovM
  have hCovEq : ∀ᵐ ω ∂P, ∀ t, covariation 𝓕 P M M t ω =
      ∫ s in Set.Ioc 0 t, ∑ j, (σ s (X ω) i j) ^ 2 ∂lebesgueNNReal := by
    have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
      (isCovariation_covariation hComp hM hM).1
    have hind := isCovariation_unique hComp hM hM hchosen hCovM'
    filter_upwards [hind, hInt_i] with ω hω hIntω t
    rw [hω t]
    have hint (j : Fin r) : IntegrableOn (fun s : ℝ≥0 => (σ s (X ω) i j) ^ 2)
        (Set.Ioc 0 t) lebesgueNNReal := by
      refine integrableOn_of_lintegral_lt_top ((hσmeas j ω).pow_const 2) ?_
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s _ => ?_) (hIntω t)
      have h1 : ‖σ s (X ω) i j‖ₑ ^ 2 ≤ ∑ j' : Fin r, ‖σ s (X ω) i j'‖ₑ ^ 2 :=
        Finset.single_le_sum_of_canonicallyOrdered
          (f := fun j' : Fin r => ‖σ s (X ω) i j'‖ₑ ^ 2) (Finset.mem_univ j)
      rw [enorm_pow]
      exact h1.trans (le_add_right le_rfl)
    have hsum : (∑ j, ∫ s in Set.Ioc 0 t, (σ s (X ω) i j) ^ 2 ∂lebesgueNNReal) =
        ∫ s in Set.Ioc 0 t, ∑ j, (σ s (X ω) i j) ^ 2 ∂lebesgueNNReal :=
      (integral_finsetSum Finset.univ (fun j _ => hint j)).symm
    exact hsum
  have hAd_entry : Adapted 𝓕 (fun t ω => X ω t i) := fun t =>
    (continuous_apply i).measurable.comp (hAd t)
  have hNA : Adapted 𝓕 A := fun t =>
    (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hVb t).measurable
  have hv_integrable (ω : Ω) (hIntω : ∀ t, ∫⁻ s in Set.Ioc 0 t,
      (∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞) :
      ∀ t, IntegrableOn (fun s => b s (X ω) i) (Set.Ioc 0 t)
        (pathVariationMeasure (fun s : ℝ≥0 => (s : ℝ))) := by
    intro t
    rw [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe]
    refine integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hVb ω) ?_
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s _ => ?_) (hIntω t)
    exact le_add_left le_rfl
  have hAc : ∀ᵐ ω ∂P, Continuous fun t => A t ω := by
    filter_upwards [hInt_i] with ω hIntω
    have h := Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral
      (x := fun s : ℝ≥0 => (s : ℝ)) (v := fun s => b s (X ω) i)
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe NNReal.continuous_coe
      (hv_integrable ω hIntω)
    convert h using 1
    funext t
    exact (Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq (fun s => b s (X ω) i) t).symm
  have hA0 : ∀ᵐ ω ∂P, A 0 ω = 0 := by
    filter_upwards with ω
    simp [A]
  have hAvar : HasLocallyFiniteVariation P A := by
    filter_upwards [hInt_i] with ω hIntω
    have h := Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral
      (x := fun s : ℝ≥0 => (s : ℝ)) (v := fun s => b s (X ω) i)
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe NNReal.continuous_coe.isRightContinuous
      (hv_integrable ω hIntω)
    convert h using 1
    funext t
    exact (Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq (fun s => b s (X ω) i) t).symm
  have hind : Indistinguishable P (fun t ω => X ω t i) (fun t ω => M t ω + A t ω) := by
    filter_upwards [hEq] with ω hω t
    have h := hω t i
    simp only [M, A] at h ⊢
    rw [h]
    ring
  have hvar : ∀ᵐ ω ∂P, pathVariationMeasure (fun s => A s ω) =
      lebesgueNNReal.withDensity (fun s => ‖b s (X ω) i‖ₑ) := by
    filter_upwards [hInt_i] with ω hIntω
    have h := Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_pathIntegral
      (x := fun s : ℝ≥0 => (s : ℝ)) (v := fun s => b s (X ω) i)
      Kallenberg.Internal.BrownianCalculus.locallyBoundedVariationOn_coe NNReal.continuous_coe.isRightContinuous
      (hv_integrable ω hIntω)
    rw [Kallenberg.Internal.BrownianCalculus.pathVariationMeasure_coe] at h
    have hfun : (fun t => A t ω) = pathIntegral (fun s => b s (X ω) i) (fun s : ℝ≥0 => (s : ℝ)) := by
      funext t
      exact (Kallenberg.Internal.BrownianCalculus.pathIntegral_coe_eq (fun s => b s (X ω) i) t).symm
    rwa [hfun]
  exact ⟨M, A, ⟨hAd_entry, hM, hNA, hAc, hA0, hAvar, hind⟩, hCovEq, hvar⟩

/-- Every version of a semimartingale integral has almost surely continuous paths. -/
private lemma ae_continuous_of_isSemimartingaleIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (hComp : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    ∀ᵐ ω ∂P, Continuous fun t => Y t ω := by
  obtain ⟨M, A, V', I, hXdec, hI, hAV, hVV, hYind⟩ := hY
  have hFcont := (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hComp
    hXdec.adapted_variation hXdec.continuous_variation hXdec.hasLocallyFiniteVariation hAV).2.1
  have hcont : ∀ᵐ ω ∂P, Continuous fun t => I t ω + finiteVariationIntegral V' A t ω := by
    filter_upwards [hI.isContinuousLocalMartingale.continuous, hFcont] with ω h1 h2 using h1.add h2
  filter_upwards [hYind, hcont] with ω hind hc
  exact hc.congr fun t => (hind t).symm

/-- A semimartingale integral has a measurable continuous-path version. -/
private lemma exists_continuousPath_of_isSemimartingaleIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (hComp : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    ∃ Yc : Ω → C(ℝ≥0, ℝ), Measurable Yc ∧ ∀ᵐ ω ∂P, ∀ t, Yc ω t = Y t ω := by
  have hYstrong := stronglyAdapted_of_isSemimartingaleIntegral hComp hY
  have hYcont := ae_continuous_of_isSemimartingaleIntegral hComp hY
  obtain ⟨Y', hY'strong, hY'cont, hY'ind⟩ :=
    exists_indistinguishable_of_ae hComp hYstrong
      (p := fun x : ℝ≥0 → ℝ => Continuous x) continuous_const hYcont
  refine ⟨fun ω => ⟨fun t => Y' t ω, hY'cont ω⟩, ?_, ?_⟩
  · refine Kallenberg.Internal.FunctionalConvergence.measurable_continuousMap_of_eval fun t => ?_
    exact (hY'strong.adapted t).mono (𝓕.le t) le_rfl
  · filter_upwards [hY'ind] with ω hω t
    exact (hω t).symm

/-- A solution `(X, B)` is a measurable path-valued random element. -/
private lemma measurable_of_isSDESolution {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) : Measurable X := by
  have hAd := ((Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX).2.2.2.1
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simpa using (hAd t).mono (𝓕.le t) le_rfl

/-- A progressive real functional `g` is good for the coordinate `i` if some measurable functional
`F` of `(μ, x)` represents every stochastic integral of `g(X)` against `X^i` on every filtered
probability space. -/
private def IsGood {d r : ℕ}
    (σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ)
    (b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ)
    (i : Fin d) (g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ) : Prop :=
  ∃ F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ), Measurable F ∧
    ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ))
      (μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (Y : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → P.map X = μ →
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ g t (X ω)) Y →
      ∀ᵐ ω ∂P, ∀ t, F (μ, X ω) t = Y t ω

/-- A good functional for each approximation `g_n` yields a good functional for `g`, provided the
integrals of `g_n` converge locally uniformly in probability to the integral of `g`. -/
private lemma isGood_of_approximation {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (i : Fin d)
    {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} {g_n : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ}
    (hGood_n : ∀ n, IsGood.{u} σ b i (g_n n))
    (hconv : ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ))
      (μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (Y : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → P.map X = μ →
      IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ g t (X ω)) Y →
      ∃ Y_n : ℕ → ℝ≥0 → Ω → ℝ,
        (∀ n, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ g_n n t (X ω)) (Y_n n)) ∧
        ∀ t : ℝ≥0, TendstoInMeasure P (fun n ω ↦ runningSup (fun s (_ : Ω) ↦ Y_n n s ω - Y s ω) t ω) atTop (fun _ ↦ 0)) :
    IsGood.{u} σ b i g := by
  choose F hFmeas hFgood using hGood_n
  obtain ⟨G, hGmeas, hGlim⟩ := exists_measurable_limit_functional F hFmeas
  refine ⟨G, hGmeas, ?_⟩
  intro Ω m P 𝓕 B X μ Y hP hX hlaw hYint
  have : IsProbabilityMeasure P := hP
  have hComp : 𝓕.IsCompleteFor P :=
    ((Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX).2.1
  have hXmeas : Measurable X := measurable_of_isSDESolution hσ hb hX
  obtain ⟨Yc, hYcmeas, hYceq⟩ := exists_continuousPath_of_isSemimartingaleIntegral hComp hYint
  obtain ⟨Y_n, hYn_int, hYn_conv⟩ := hconv Ω m P 𝓕 B X μ Y hP hX hlaw hYint
  have hrun : ∀ t : ℝ≥0, TendstoInMeasure P
      (fun n ω ↦ runningSup (fun s (_ : Ω) ↦ F n (μ, X ω) s - Yc ω s) t ω) atTop (fun _ ↦ 0) := by
    intro t
    have hae : ∀ n, (fun ω => runningSup (fun s (_ : Ω) ↦ Y_n n s ω - Y s ω) t ω) =ᵐ[P]
        (fun ω => runningSup (fun s (_ : Ω) ↦ F n (μ, X ω) s - Yc ω s) t ω) := by
      intro n
      filter_upwards [hFgood n Ω m P 𝓕 B X μ (Y_n n) hP hX hlaw (hYn_int n), hYceq] with ω hFn hYc
      refine runningSup_congr fun s => ?_
      rw [hFn s, hYc s]
    exact (hYn_conv t).congr_left hae
  filter_upwards [hGlim Ω m P X μ Yc hXmeas hlaw hYcmeas hrun, hYceq] with ω hG hYc
  intro t
  rw [hG, hYc t]

/-- The elementary integral of a step process with deterministic step times is continuous in time.
-/
private lemma continuous_stepProcess_integral {Ω : Type*} {_m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 _m} (V : StepProcess 𝓕)
    (hVtime : ∀ j, ∃ a : ℝ≥0, ∀ ω, V.time j ω = a) (X : ℝ≥0 → Ω → ℝ) (x : Ω)
    (hXcont : Continuous fun t => X t x) :
    Continuous fun t => V.integral X t x := by
  unfold StepProcess.integral
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  obtain ⟨a₁, ha₁⟩ := hVtime j.succ
  obtain ⟨a₀, ha₀⟩ := hVtime j.castSucc
  have h1 : (fun t : ℝ≥0 => stoppedProcess X (V.time j.succ) t x) = fun t => X (min t a₁) x := by
    funext t
    simp only [stoppedProcess, ha₁ x]
    rw [← WithTop.coe_min t a₁]
    rfl
  have h0 : (fun t : ℝ≥0 => stoppedProcess X (V.time j.castSucc) t x) = fun t => X (min t a₀) x := by
    funext t
    simp only [stoppedProcess, ha₀ x]
    rw [← WithTop.coe_min t a₀]
    rfl
  rw [show (fun t : ℝ≥0 => stoppedProcess X (V.time j.succ) t x -
      stoppedProcess X (V.time j.castSucc) t x) =
      fun t => X (min t a₁) x - X (min t a₀) x by
    funext t; rw [congrFun h1 t, congrFun h0 t]]
  exact (hXcont.comp (continuous_id.min continuous_const)).sub
    (hXcont.comp (continuous_id.min continuous_const))

/-- A bounded progressive functional continuous in time is good for every coordinate. -/
private lemma isGood_of_bounded_continuous {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (i : Fin d)
    {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} (hg : IsProgressiveFunctional g)
    (hgc : ∀ x, Continuous fun t : ℝ≥0 => g t x)
    (hgb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |g t x| ≤ C) :
    IsGood.{u} σ b i g := by
  obtain ⟨C, hC0, hC⟩ := hgb
  let Φ : ℕ → C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ) := fun k x =>
    ⟨fun t => (dyadicSampledStep g hg.stronglyAdapted.adapted k).integral
      (fun s x => x s i) t x, by
      refine continuous_stepProcess_integral _ ?_ _ x ?_
      · intro j
        exact ⟨dyadicGridTime k j, fun _ => rfl⟩
      · exact (continuous_apply i).comp x.continuous⟩
  have hΦmeas (k : ℕ) : Measurable (Φ k) := by
    refine Kallenberg.Internal.FunctionalConvergence.measurable_continuousMap_of_eval fun t => ?_
    have hgmeas (j : ℕ) : Measurable fun x : C(ℝ≥0, Fin d → ℝ) => g (dyadicGridTime k j) x :=
      ((hg.stronglyAdapted (dyadicGridTime k j)).mono
        ((evalFiltration (Fin d → ℝ)).le (dyadicGridTime k j))).measurable
    have heval (a : ℝ≥0) : Measurable fun x : C(ℝ≥0, Fin d → ℝ) => x a i :=
      (continuous_apply i).measurable.comp
        ((measurable_eval a) : Measurable fun x : C(ℝ≥0, Fin d → ℝ) => x a)
    have hfun : (fun x : C(ℝ≥0, Fin d → ℝ) => Φ k x t) =
        fun x => (dyadicSampledStep g hg.stronglyAdapted.adapted k).integral
          (fun s x => x s i) t x := rfl
    rw [hfun]
    unfold StepProcess.integral
    simp only [dyadicSampledStep, stoppedProcess_const_apply]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact (hgmeas j.castSucc).mul ((heval _).sub (heval _))
  let F : ℕ → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ) :=
    fun k p => Φ k p.2
  have hF : ∀ k, Measurable (F k) := fun k => (hΦmeas k).comp measurable_snd
  obtain ⟨G, hGmeas, hGlim⟩ := exists_measurable_limit_functional F hF
  refine ⟨G, hGmeas, ?_⟩
  intro Ω m P 𝓕 B X μ Y hP hX hlaw hYint
  have : IsProbabilityMeasure P := hP
  have hiff := (Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX
  obtain ⟨hRC, hComp, hB, hAd, hInt, J, hJ, hEq⟩ := hiff
  obtain ⟨M, A, hXdec, hCovEq, hVar⟩ :=
    exists_semimartingaleDecomposition_of_isSDESolution hσ hb hX i
  have hXmeas := measurable_of_isSDESolution hσ hb hX
  obtain ⟨Yc, hYcmeas, hYceq⟩ := exists_continuousPath_of_isSemimartingaleIntegral hComp hYint
  have hVprog : IsStronglyProgressive 𝓕 (fun s ω => g s (X ω)) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hg hAd
  have hW : Adapted 𝓕 (fun s ω => g s (X ω)) := hVprog.stronglyAdapted.adapted
  let VΩ : ℕ → StepProcess 𝓕 := fun k =>
    dyadicSampledStep (fun s ω => g s (X ω)) hW k
  let Z : ℕ → ℝ≥0 → Ω → ℝ := fun k => (VΩ k).integral (fun s ω => X ω s i)
  have hFZ (k : ℕ) (ω : Ω) : F k (μ, X ω) = fun t => Z k t ω := by
    funext t
    simp only [F, Φ, Z, VΩ, StepProcess.integral, dyadicSampledStep, stoppedProcess_const_apply]
    rfl
  have hXsm : IsContinuousSemimartingale 𝓕 P (fun t ω => X ω t i) := ⟨M, A, hXdec⟩
  have hU : IsSemimartingaleIntegrand 𝓕 P (fun t ω => X ω t i) (fun _ _ => C) :=
    isSemimartingaleIntegrand_of_bounded hComp hXsm (isStronglyProgressive_const 𝓕 C)
      (ae_of_all _ fun ω t => ⟨C, fun s _ => by rw [abs_of_nonneg hC0]⟩)
  have hWprog : ∀ k, IsStronglyProgressive 𝓕 (fun s ω => (VΩ k).toProcess s ω) := fun k =>
    (Kallenberg.Internal.StochasticCalculus.stepProcess_isStronglyPredictable_and_zero (VΩ k)).1.isStronglyProgressive
  have hCovC : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation hComp hXdec.isContinuousLocalMartingale hXdec.isContinuousLocalMartingale).1
  have hlim : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      Tendsto (fun k => (VΩ k).toProcess s ω) atTop (𝓝 (g s (X ω))) := by
    filter_upwards [hCovC.continuous, hCovC.zero,
      ae_monotone_covariation hComp hXdec.isContinuousLocalMartingale,
      hXdec.continuous_variation, hXdec.zero_variation, hXdec.hasLocallyFiniteVariation] with
      ω hc h0 hmono hAc hA0 hAv
    have hCovZero : pathMeasure (fun t => covariation 𝓕 P M M t ω) {0} = 0 := by
      have hs := Kallenberg.Internal.Compensator.pathMeasure_spec hmono hc.isRightContinuous
      rw [hs.2.1 0, Kallenberg.Internal.Compensator.pathJump_zero, ENNReal.ofReal_zero]
    have hAvZero : pathVariationMeasure (fun t => A t ω) {0} = 0 :=
      Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_singleton_zero hAv hAc.isRightContinuous
    have hMeasz : integratorMeasure 𝓕 P M A ω {0} = 0 := by
      simp only [integratorMeasure, Measure.add_apply, hCovZero, hAvZero, add_zero]
    rw [ae_iff]
    refine measure_mono_null (fun s hs => ?_) (by simpa using hMeasz)
    by_contra hne
    exact hs (tendsto_sampledStep hW (fun ω => hgc (X ω)) (pos_iff_ne_zero.mpr hne) ω)
  have hbound : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω,
      ∀ k, |(VΩ k).toProcess s ω| ≤ (fun _ _ => C) s ω :=
    ae_of_all _ fun ω => ae_of_all _ fun s k => abs_sampledStep_toProcess_le hW (fun t ω => hC t (X ω)) k s ω
  have hZint : ∀ k, IsSemimartingaleIntegral 𝓕 P (fun t ω => X ω t i)
      (fun s ω => (VΩ k).toProcess s ω) (Z k) := fun k =>
    (isSemimartingaleIntegral_stepProcess hComp hXsm (VΩ k)).2
  have hrunZ : ∀ t, TendstoInMeasure P
      (fun k ω => runningSup (fun s (_ : Ω) => Z k s ω - Y s ω) t ω) atTop (fun _ ↦ 0) := fun t =>
    (tendstoInMeasure_runningSup_integral_of_ae hComp hXdec hU hVprog hWprog hlim hbound).2.2
      Y Z hYint hZint t
  have hrun : ∀ t, TendstoInMeasure P
      (fun k ω => runningSup (fun s (_ : Ω) => F k (μ, X ω) s - Yc ω s) t ω) atTop (fun _ ↦ 0) := by
    intro t
    have hae : ∀ k, (fun ω => runningSup (fun s (_ : Ω) => Z k s ω - Y s ω) t ω) =ᵐ[P]
        (fun ω => runningSup (fun s (_ : Ω) => F k (μ, X ω) s - Yc ω s) t ω) := by
      intro k
      filter_upwards [hYceq] with ω hYc
      refine runningSup_congr fun s => ?_
      rw [congrFun (hFZ k ω) s, hYc s]
    exact (hrunZ t).congr_left hae
  filter_upwards [hGlim Ω m P X μ Yc hXmeas hlaw hYcmeas hrun, hYceq] with ω hG hYc
  intro t
  rw [hG, hYc t]

/-- An integrand of which some integral exists is a semimartingale integrand, provided it is
strongly progressive. -/
private lemma isSemimartingaleIntegrand_of_isSemimartingaleIntegral {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y) (hVprog : IsStronglyProgressive 𝓕 V) :
    IsSemimartingaleIntegrand 𝓕 P X V := by
  obtain ⟨M, A, V', I, hXdec, hI, hAV, hVV, hYind⟩ := hY
  have hVV_M : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathMeasure (fun r => covariation 𝓕 P M M r ω), V s ω = V' s ω := by
    filter_upwards [hVV] with ω hω
    exact (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hω)).1
  have hVV_A : ∀ᵐ ω ∂P, ∀ᵐ s ∂pathVariationMeasure (fun r => A r ω), V s ω = V' s ω := by
    filter_upwards [hVV] with ω hω
    exact (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hω)).2
  refine ⟨M, A, hXdec, ⟨hVprog, ?_⟩, ⟨hVprog, ?_⟩⟩
  · filter_upwards [hI.integrand.lt_top, hVV_M] with ω hfin h_eq
    intro t
    have heq : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2
          ∂pathMeasure (fun r => covariation 𝓕 P M M r ω) =
        ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2
          ∂pathMeasure (fun r => covariation 𝓕 P M M r ω) := by
      refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
      filter_upwards [h_eq] with s hs _
      rw [hs]
    have hfin' : ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2
          ∂pathMeasure (fun r => covariation 𝓕 P M M r ω) < ∞ := by
      simpa only [increasingIntegral] using hfin t
    exact lt_of_eq_of_lt heq hfin'
  · filter_upwards [hAV.lt_top, hVV_A] with ω hfin h_eq
    intro t
    have heq : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
          ∂pathVariationMeasure (fun r => A r ω) =
        ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ
          ∂pathVariationMeasure (fun r => A r ω) := by
      refine setLIntegral_congr_fun_ae measurableSet_Ioc ?_
      filter_upwards [h_eq] with s hs _
      rw [hs]
    have hfin' : ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ
          ∂pathVariationMeasure (fun r => A r ω) < ∞ := hfin t
    exact lt_of_eq_of_lt heq hfin'

/-! ### Bounded functionals -/

/-- The exponential smoothing in time of a bounded progressive functional is progressive for the raw
filtration of the evaluations, and continuous in time. -/
private lemma isProgressiveFunctional_expSmoothing {d : ℕ} {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ}
    (hg : IsProgressiveFunctional g) {C : ℝ} (hC : ∀ t x, |g t x| ≤ C) (n : ℝ) :
    IsProgressiveFunctional (fun t x => expSmoothing (fun s : ℝ≥0 => (s : ℝ)) n (fun s => g s x) t) ∧
      ∀ x, Continuous fun t => expSmoothing (fun s : ℝ≥0 => (s : ℝ)) n (fun s => g s x) t := by
  have hcont (x : C(ℝ≥0, Fin d → ℝ)) :
      Continuous fun t => expSmoothing (fun s : ℝ≥0 => (s : ℝ)) n (fun s => g s x) t := by
    refine continuous_expSmoothing NNReal.coe_mono NNReal.continuous_coe n fun t => ?_
    rw [pathMeasure_coe_eq_lebesgueNNReal]
    refine IntegrableOn.of_bound ?_
      (measurable_section_of_isStronglyProgressive hg x).aestronglyMeasurable C
      (Eventually.of_forall fun s => hC s x)
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.ofReal_lt_top
  refine ⟨StronglyAdapted.isStronglyProgressive_of_continuous (fun t => ?_) hcont, hcont⟩
  have hexp : IsStronglyProgressive (evalFiltration (Fin d → ℝ))
      (fun (s : ℝ≥0) (_ : C(ℝ≥0, Fin d → ℝ)) => Real.exp (n * (s : ℝ))) :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun _ => stronglyMeasurable_const)
      fun _ => by fun_prop
  have hprod : IsStronglyProgressive (evalFiltration (Fin d → ℝ))
      (fun (s : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)) => Real.exp (n * (s : ℝ)) * g s x) :=
    fun t => (hexp t).mul (hg t)
  have h := (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive hprod t).const_mul
    (n * Real.exp (-(n * (t : ℝ))))
  simpa only [expSmoothing, pathMeasure_coe_eq_lebesgueNNReal] using h

/-- Bounded progressive errors whose Lebesgue integrals on `(0, t]` tend to `0` have weighted
integrals that tend to `0` in probability, for every weight that is almost surely integrable on
`(0, t]`. -/
private lemma tendstoInMeasure_lintegral_mul {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {h : ℕ → ℝ≥0 → Ω → ℝ≥0∞} {ρ : ℝ≥0 → Ω → ℝ≥0∞} (hh : ∀ n, IsStronglyProgressive 𝓕 (h n))
    (hρ : IsStronglyProgressive 𝓕 ρ) (hhm : ∀ n ω, Measurable fun s => h n s ω)
    (hρm : ∀ ω, Measurable fun s => ρ s ω) {C : ℝ≥0∞} (hC : C ≠ ∞) (hb : ∀ n s ω, h n s ω ≤ C)
    (t : ℝ≥0) (hfin : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 t, ρ s ω ∂lebesgueNNReal < ∞)
    (hlim : ∀ ω, Tendsto (fun n => ∫⁻ s in Set.Ioc 0 t, h n s ω ∂lebesgueNNReal) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => ∫⁻ s in Set.Ioc 0 t, h n s ω * ρ s ω ∂lebesgueNNReal) atTop
      (fun _ => 0) := by
  refine tendstoInMeasure_zero_of_ae (fun n => ?_) ?_
  · have hprog : IsStronglyProgressive 𝓕 fun s ω => h n s ω * ρ s ω := fun i =>
      ((hh n i).measurable.mul (hρ i).measurable).stronglyMeasurable
    have had := (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕
      (A := fun (s : ℝ≥0) (_ : Ω) => (s : ℝ)) (fun _ => measurable_const)
      (Eventually.of_forall fun _ => NNReal.coe_mono)
      (Eventually.of_forall fun _ => NNReal.continuous_coe) hprog).1 t
    have had' : Measurable[𝓕 t]
        fun ω => ∫⁻ s in Set.Ioc 0 t, h n s ω * ρ s ω ∂lebesgueNNReal := by
      simpa only [increasingIntegral, pathMeasure_coe_eq_lebesgueNNReal] using had
    exact (had'.mono (𝓕.le t) le_rfl).aemeasurable
  · filter_upwards [hfin] with ω hω
    exact tendsto_lintegral_mul_of_tendsto_lintegral (fun n => hhm n ω) (hρm ω) hC
      (fun n s => hb n s ω) hω (hlim ω)

/-- The integrals of the smoothings of a bounded progressive functional converge to that of the
functional, for a solution of the equation. -/
private lemma tendstoInMeasure_integral_expSmoothing {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (i : Fin d)
    {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} (hg : IsProgressiveFunctional g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t x, |g t x| ≤ C)
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hX : IsSDESolution σ b 𝓕 P B X) {Y : ℝ≥0 → Ω → ℝ}
    (hY : IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ g t (X ω)) Y) :
    ∃ Y_n : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n : ℕ, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i)
        (fun t ω ↦ expSmoothing (fun s : ℝ≥0 => (s : ℝ)) (n + 1) (fun s => g s (X ω)) t) (Y_n n)) ∧
      ∀ t : ℝ≥0, TendstoInMeasure P
        (fun n ω ↦ runningSup (fun s (_ : Ω) ↦ Y_n n s ω - Y s ω) t ω) atTop (fun _ ↦ 0) := by
  obtain ⟨hRC, hComp, hB, hAd, hInt, -⟩ :=
    (Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX
  obtain ⟨M, A, hXdec, hCovEq, hVar⟩ :=
    exists_semimartingaleDecomposition_of_isSDESolution hσ hb hX i
  have hXsm : IsContinuousSemimartingale 𝓕 P (fun t ω => X ω t i) := ⟨M, A, hXdec⟩
  let V : ℝ≥0 → Ω → ℝ := fun s ω => g s (X ω)
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω =>
    expSmoothing (fun s : ℝ≥0 => (s : ℝ)) (n + 1) (fun s => g s (X ω)) t
  have hV : IsStronglyProgressive 𝓕 V := isStronglyProgressive_comp_of_isProgressiveFunctional hg hAd
  have hW (n : ℕ) : IsStronglyProgressive 𝓕 (W n) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional
      (isProgressiveFunctional_expSmoothing hg hC (n + 1)).1 hAd
  have hWb (n : ℕ) (s : ℝ≥0) (ω : Ω) : |W n s ω| ≤ C :=
    abs_expSmoothing_le NNReal.coe_mono NNReal.continuous_coe (by positivity) hC0
      fun s _ => hC s (X ω)
  have hVmem : IsSemimartingaleIntegrand 𝓕 P (fun t ω => X ω t i) V :=
    isSemimartingaleIntegrand_of_bounded hComp hXsm hV
      (ae_of_all _ fun ω _ => ⟨C, fun s _ => hC s (X ω)⟩)
  have hWmem (n : ℕ) : IsSemimartingaleIntegrand 𝓕 P (fun t ω => X ω t i) (W n) :=
    isSemimartingaleIntegrand_of_bounded hComp hXsm (hW n)
      (ae_of_all _ fun ω _ => ⟨C, fun s _ => hWb n s ω⟩)
  have hex (n : ℕ) : ∃ Z : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (fun t ω => X ω t i) (W n) Z :=
    (exists_isSemimartingaleIntegral hComp).2 ((exists_isSemimartingaleIntegral hComp).1 (hWmem n))
  choose Z hZ using hex
  refine ⟨Z, hZ, fun t => ?_⟩
  -- the two densities
  have hσp : IsStronglyProgressive 𝓕 fun s ω => σ s (X ω) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hσ hAd
  let a : ℝ≥0 → Ω → ℝ := fun s ω => ∑ j, (σ s (X ω) i j) ^ 2
  have ha : IsStronglyProgressive 𝓕 a := by
    have e : Continuous fun M : Matrix (Fin d) (Fin r) ℝ => ∑ j, (M i j) ^ 2 := by fun_prop
    exact fun t => e.comp_stronglyMeasurable (hσp t)
  have hbp : IsStronglyProgressive 𝓕 fun s ω => b s (X ω) i := fun t =>
    (continuous_apply i).comp_stronglyMeasurable
      (isStronglyProgressive_comp_of_isProgressiveFunctional hb hAd t)
  have ha0 (s : ℝ≥0) (ω : Ω) : 0 ≤ a s ω := Finset.sum_nonneg fun j _ => sq_nonneg _
  have haenorm (s : ℝ≥0) (ω : Ω) : ‖a s ω‖ₑ ≤ ∑ i', ∑ j, ‖σ s (X ω) i' j‖ₑ ^ 2 := by
    refine (enorm_sum_le _ _).trans ?_
    simp_rw [enorm_pow]
    exact Finset.single_le_sum_of_canonicallyOrdered
      (f := fun i' : Fin d => ∑ j : Fin r, ‖σ s (X ω) i' j‖ₑ ^ 2) (Finset.mem_univ i)
  have hafin : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖a s ω‖ₑ ∂lebesgueNNReal < ∞ := by
    filter_upwards [hInt] with ω hω t
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s _ =>
      (haenorm s ω).trans (le_add_right le_rfl)) (hω t)
  have hbfin : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖b s (X ω) i‖ₑ ∂lebesgueNNReal < ∞ := by
    filter_upwards [hInt] with ω hω t
    exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun s _ =>
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun i' : Fin d => ‖b s (X ω) i'‖ₑ)
        (Finset.mem_univ i)).trans (le_add_left le_rfl)) (hω t)
  -- the errors
  have hD (n : ℕ) : IsStronglyProgressive 𝓕 fun s ω => W n s ω - V s ω :=
    fun t => (hW n t).sub (hV t)
  have hDm (n : ℕ) (ω : Ω) : Measurable fun s => W n s ω - V s ω :=
    measurable_section_of_isStronglyProgressive (hD n) ω
  have hDb (n : ℕ) (s : ℝ≥0) (ω : Ω) : ‖W n s ω - V s ω‖ₑ ≤ ENNReal.ofReal (2 * C) := by
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    linarith [hWb n s ω, hC s (X ω)]
  have hDlim (ω : Ω) : Tendsto (fun n => ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ ∂lebesgueNNReal)
      atTop (𝓝 0) := by
    have hi : IntegrableOn (fun s => g s (X ω)) (Set.Ioc 0 t)
        (pathMeasure fun s : ℝ≥0 => (s : ℝ)) := by
      rw [pathMeasure_coe_eq_lebesgueNNReal]
      refine IntegrableOn.of_bound ?_
        (measurable_section_of_isStronglyProgressive hV ω).aestronglyMeasurable C
        (Eventually.of_forall fun s => hC s (X ω))
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.ofReal_lt_top
    have h := tendsto_lintegral_expSmoothing_sub (b := fun s : ℝ≥0 => (s : ℝ))
      (fun _ _ hst => NNReal.coe_lt_coe.2 hst) NNReal.continuous_coe hi
    rw [pathMeasure_coe_eq_lebesgueNNReal] at h
    exact h
  have hD2lim (ω : Ω) : Tendsto
      (fun n => ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ ^ 2 ∂lebesgueNNReal) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * C)) (hDlim ω)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun n => ?_
    change _ ≤ ENNReal.ofReal (2 * C) * ∫⁻ s in Set.Ioc 0 t, ‖W n s ω - V s ω‖ₑ ∂lebesgueNNReal
    rw [← lintegral_const_mul _ (hDm n ω).enorm]
    refine lintegral_mono fun s => ?_
    change ‖W n s ω - V s ω‖ₑ ^ 2 ≤ _
    rw [sq]
    exact mul_le_mul_left (hDb n s ω) _
  refine tendstoInMeasure_runningSup_integral_of_error hComp hXdec hVmem hWmem hY hZ t ?_ ?_
  · have h := tendstoInMeasure_lintegral_mul hComp
      (h := fun n s ω => ‖W n s ω - V s ω‖ₑ ^ 2) (ρ := fun s ω => ‖a s ω‖ₑ)
      (fun n t => ((ENNReal.continuous_pow 2).comp continuous_enorm).comp_stronglyMeasurable (hD n t))
      (fun t => continuous_enorm.comp_stronglyMeasurable (ha t))
      (fun n ω => (hDm n ω).enorm.pow_const 2)
      (fun ω => (measurable_section_of_isStronglyProgressive ha ω).enorm)
      (C := ENNReal.ofReal (2 * C) ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (fun n s ω => pow_le_pow_left' (hDb n s ω) 2) t (hafin.mono fun ω hω => hω t) hD2lim
    refine h.congr_left fun n => ?_
    filter_upwards [hCovEq, hafin] with ω hω hfω
    have ham := measurable_section_of_isStronglyProgressive ha ω
    have hmeas : pathMeasure (fun s => covariation 𝓕 P M M s ω) =
        lebesgueNNReal.withDensity fun s => ‖a s ω‖ₑ := by
      rw [show (fun s => covariation 𝓕 P M M s ω) =
        fun t => ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal from funext hω]
      rw [pathMeasure_integral_Ioc (fun s => ha0 s ω)
        (fun t => integrableOn_of_lintegral_lt_top ham (hfω t))]
      congr 1
      funext s
      exact (Real.enorm_of_nonneg (ha0 s ω)).symm
    simp only [increasingIntegral]
    rw [hmeas, setLIntegral_withDensity_eq_setLIntegral_mul _ ham.enorm
      ((hDm n ω).enorm.pow_const 2) measurableSet_Ioc]
    exact lintegral_congr fun s => mul_comm _ _
  · have h := tendstoInMeasure_lintegral_mul hComp
      (h := fun n s ω => ‖W n s ω - V s ω‖ₑ) (ρ := fun s ω => ‖b s (X ω) i‖ₑ)
      (fun n t => continuous_enorm.comp_stronglyMeasurable (hD n t))
      (fun t => continuous_enorm.comp_stronglyMeasurable (hbp t))
      (fun n ω => (hDm n ω).enorm)
      (fun ω => (measurable_section_of_isStronglyProgressive hbp ω).enorm)
      ENNReal.ofReal_ne_top hDb t (hbfin.mono fun ω hω => hω t) hDlim
    refine h.congr_left fun n => ?_
    filter_upwards [hVar] with ω hω
    rw [hω, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_section_of_isStronglyProgressive hbp ω).enorm (hDm n ω).enorm measurableSet_Ioc]
    exact lintegral_congr fun s => mul_comm _ _

/-- A bounded progressive functional is good for every coordinate. -/
private lemma isGood_of_bounded {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (i : Fin d)
    {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} (hg : IsProgressiveFunctional g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t x, |g t x| ≤ C) : IsGood.{u} σ b i g := by
  refine isGood_of_approximation hσ hb i
    (g_n := fun n t x => expSmoothing (fun s : ℝ≥0 => (s : ℝ)) (n + 1) (fun s => g s x) t)
    (fun n => ?_) ?_
  · have h := isProgressiveFunctional_expSmoothing hg hC (n + 1)
    exact isGood_of_bounded_continuous hσ hb i h.1 h.2 ⟨C, hC0, fun t x =>
      abs_expSmoothing_le NNReal.coe_mono NNReal.continuous_coe (by positivity) hC0
        fun s _ => hC s x⟩
  · intro Ω m P 𝓕 B X μ Y hP hX _ hY
    exact tendstoInMeasure_integral_expSmoothing hσ hb i hg hC0 hC hX hY

/-! ### General functionals -/

/-- The truncation `g 1_{|g| ≤ n}` of a real functional. -/
private noncomputable def truncated {U : Type*} (g : ℝ≥0 → U → ℝ) (n : ℕ) (t : ℝ≥0) (x : U) : ℝ :=
  (Set.Icc (-(n : ℝ)) n).indicator id (g t x)

private lemma abs_truncated_le {U : Type*} (g : ℝ≥0 → U → ℝ) (n : ℕ) (t : ℝ≥0) (x : U) :
    |truncated g n t x| ≤ n ∧ |truncated g n t x| ≤ |g t x| := by
  unfold truncated
  by_cases h : g t x ∈ Set.Icc (-(n : ℝ)) n
  · rw [Set.indicator_of_mem h]
    exact ⟨abs_le.2 h, le_rfl⟩
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact ⟨n.cast_nonneg, abs_nonneg _⟩

private lemma tendsto_truncated {U : Type*} (g : ℝ≥0 → U → ℝ) (t : ℝ≥0) (x : U) :
    Tendsto (fun n => truncated g n t x) atTop (𝓝 (g t x)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge |g t x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : g t x ∈ Set.Icc (-(n : ℝ)) n := abs_le.1 (hN.trans (by exact_mod_cast hn))
  rw [truncated, Set.indicator_of_mem h]
  rfl

/-- Every progressive real functional is good for every coordinate. -/
private lemma isGood_of_isProgressiveFunctional {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b) (i : Fin d)
    {g : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ} (hg : IsProgressiveFunctional g) : IsGood.{u} σ b i g := by
  have htr (n : ℕ) : IsProgressiveFunctional (truncated g n) := fun t =>
    ((measurable_id.indicator measurableSet_Icc).comp (hg t).measurable).stronglyMeasurable
  refine isGood_of_approximation hσ hb i (g_n := truncated g)
    (fun n => isGood_of_bounded hσ hb i (htr n) n.cast_nonneg
      fun t x => (abs_truncated_le g n t x).1) ?_
  intro Ω m P 𝓕 B X μ Y hP hX _ hY
  obtain ⟨hRC, hComp, -, hAd, -⟩ :=
    (Kallenberg.Internal.StochasticEquations.isSDESolution_iff hσ hb).mp hX
  have hV : IsStronglyProgressive 𝓕 fun t ω => g t (X ω) :=
    isStronglyProgressive_comp_of_isProgressiveFunctional hg hAd
  have hU := isSemimartingaleIntegrand_abs (isSemimartingaleIntegrand_of_isSemimartingaleIntegral hY hV)
  obtain ⟨-, hWmem, hconv⟩ := tendstoInMeasure_runningSup_integral hComp hU hV
    (W := fun n t ω => truncated g n t (X ω))
    (fun n => isStronglyProgressive_comp_of_isProgressiveFunctional (htr n) hAd)
    (ae_of_all _ fun ω s => tendsto_truncated g s (X ω))
    (ae_of_all _ fun ω n s => (abs_truncated_le g n s (X ω)).2)
  have hex (n : ℕ) : ∃ Z : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (fun t ω => X ω t i) (fun t ω => truncated g n t (X ω)) Z :=
    (exists_isSemimartingaleIntegral hComp).2 ((exists_isSemimartingaleIntegral hComp).1 (hWmem n))
  choose Z hZ using hex
  exact ⟨Z, hZ, fun t => hconv Y Z hY hZ t⟩

/-- [kallenberg2021], Proposition 18.26: for progressive `σ`, `b` and `f` there is a measurable map
`F`, from laws on the path space and paths to real continuous paths, such that
`∑_i f^i(X) · X^i = F(μ, X)` almost surely, at all times, whenever `X` has the law `μ` and solves
the equation `(σ, b)` on some filtered probability space, and the integrals `Y i` of `f^i(X)` for
`X^i` exist. The map `F` does not depend on the sample space, on the filtration or on the Brownian
motion. -/
theorem exists_measurable_functional_isSemimartingaleIntegral {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b f : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hf : IsProgressiveFunctional f) :
    ∃ F : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, Fin d → ℝ) → C(ℝ≥0, ℝ), Measurable F ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (X : Ω → C(ℝ≥0, Fin d → ℝ)) (μ : ProbabilityMeasure C(ℝ≥0, Fin d → ℝ)) (Y : Fin d → ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P →
          IsSDESolution σ b 𝓕 P B X → P.map X = μ →
            (∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X ω t i) (fun t ω ↦ f t (X ω) i) (Y i)) →
              ∀ᵐ ω ∂P, ∀ t, ∑ i, Y i t ω = F (μ, X ω) t := by
  have hgood (i : Fin d) : IsGood.{u} σ b i fun t x => f t x i :=
    isGood_of_isProgressiveFunctional hσ hb i fun t =>
      (continuous_apply i).comp_stronglyMeasurable (hf t)
  choose F hFm hF using hgood
  refine ⟨fun p => ∑ i, F i p, ?_, ?_⟩
  · refine Kallenberg.Internal.FunctionalConvergence.measurable_continuousMap_of_eval fun t => ?_
    simp only [ContinuousMap.sum_apply]
    exact Finset.measurable_sum _ fun i _ => (ContinuousMap.measurable_eval t).comp (hFm i)
  · intro Ω m P 𝓕 B X μ Y hP hX hlaw hY
    filter_upwards [ae_all_iff.2 fun i => hF i Ω m P 𝓕 B X μ (Y i) hP hX hlaw (hY i)] with ω hω t
    rw [ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (hω i t).symm

end Kallenberg.Internal.StochasticEquations
