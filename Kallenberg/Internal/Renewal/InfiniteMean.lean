/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.Internal.Renewal.UniformIntegrability
public import Kallenberg.Internal.Renewal.StationaryOccupation
public import Kallenberg.Internal.Renewal.RenewalLimit

/-! # Auxiliary results ([kallenberg2021], 12.21 for the other means, and (ii))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.RenewalTheorem`. -/

set_option linter.style.longFile 3000

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.Renewal

/-! ### Measurability of occupation measures and their views -/

/-- The occupation measure seen from `t`, viewed as a random point, is the binding of the pushed
measures. -/
private lemma node_occupationIntensity_futureFrom_eq_bind {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (t : ℝ) :
    (occupationIntensity X P).futureFrom t =
      P.bind (fun ω => (occupationMeasure X ω).futureFrom t) := by
  have hmeas : AEMeasurable (fun ω => (occupationMeasure X ω).futureFrom t) P :=
    aemeasurable_occupationMeasure_futureFrom hX t
  ext B hB
  have h1 : (occupationIntensity X P).futureFrom t B =
      ∫⁻ ω, (occupationMeasure X ω).futureFrom t B ∂P :=
    futureFrom_occupationIntensity_eq_lintegral hX t hB
  rw [h1]
  exact (Measure.bind_apply hB hmeas).symm

/-- Integrating against the intensity viewed from `t` is integrating the random measures viewed
from `t` and then over `P`. -/
private lemma node_lintegral_futureFrom_occupationIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    (t : ℝ) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂((occupationIntensity X P).futureFrom t) =
      ∫⁻ ω, ∫⁻ x, g x ∂((occupationMeasure X ω).futureFrom t) ∂P := by
  have hmeas : AEMeasurable (fun ω => (occupationMeasure X ω).futureFrom t) P :=
    aemeasurable_occupationMeasure_futureFrom hX t
  rw [node_occupationIntensity_futureFrom_eq_bind hX t]
  exact Measure.lintegral_bind hmeas hg.aemeasurable

/-- The integral of a nonnegative continuous function against the occupation measure seen from `t`
is an almost everywhere measurable function of the sample point. -/
private lemma node_aemeasurable_integral_futureFrom {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P)
    {f : ℝ≥0 → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x) (t : ℝ) :
    AEMeasurable (fun ω => ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)) P := by
  have hg_meas : Measurable (fun x : ℝ≥0 => ENNReal.ofReal (f x)) :=
    ENNReal.measurable_ofReal.comp hf_cont.measurable
  have hlin : AEMeasurable (fun ω => ∫⁻ x, ENNReal.ofReal (f x)
      ∂((occupationMeasure X ω).futureFrom t)) P :=
    (Measure.measurable_lintegral hg_meas).comp_aemeasurable
      (aemeasurable_occupationMeasure_futureFrom hX t)
  refine (ENNReal.measurable_toReal.comp_aemeasurable hlin).congr ?_
  filter_upwards with ω
  -- rewrite the Bochner integral as the toReal of the lower Lebesgue integral
  have hf_meas : AEStronglyMeasurable f ((occupationMeasure X ω).futureFrom t) :=
    hf_cont.aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_meas]
  rfl

/-! ### A bridge from distributional convergence to convergence of intensities -/

/-- Splitting a nonnegative real into its truncation at `M` and its upper tail, at the level of
lower Lebesgue integrals. -/
private lemma node_ofReal_eq_trunc_add_tail (y M : ℝ) (hM : 0 ≤ M) :
    ENNReal.ofReal y = ENNReal.ofReal (min (max y 0) M) + ENNReal.ofReal (max (y - M) 0) := by
  rcases le_total y 0 with hy | hy
  · rw [max_eq_right hy, min_eq_left (by linarith : (0 : ℝ) ≤ M), ENNReal.ofReal_zero,
      max_eq_right (by linarith : y - M ≤ 0), ENNReal.ofReal_zero, zero_add,
      ENNReal.ofReal_of_nonpos hy]
  · rcases le_total y M with hyM | hyM
    · have h1 : min (max y 0) M = y := by rw [max_eq_left hy]; exact min_eq_left hyM
      rw [h1, max_eq_right (by linarith : y - M ≤ 0), ENNReal.ofReal_zero, add_zero]
    · have h1 : min (max y 0) M = M := by rw [max_eq_left hy]; exact min_eq_right hyM
      rw [h1, max_eq_left (by linarith : 0 ≤ y - M)]
      rw [← ENNReal.ofReal_add (by linarith : 0 ≤ M) (by linarith : 0 ≤ y - M)]
      congr 1
      ring

/-- The upper tail of an integrable function has vanishing integral. -/
private lemma node_tendsto_tail_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℝ} (hGmeas : AEMeasurable G P) (hGnn : 0 ≤ᵐ[P] G)
    (hGint : Integrable G P) :
    Tendsto (fun M : ℕ => (∫⁻ ω, ENNReal.ofReal (max (G ω - (M : ℝ)) 0) ∂P).toReal) atTop
      (𝓝 0) := by
  let f : ℕ → Ω → ℝ := fun n ω => max (G ω - (n : ℝ)) 0
  have hf_meas : ∀ n, AEStronglyMeasurable (f n) P := by
    intro n
    have hcont : Continuous (fun y : ℝ => max (y - (n : ℝ)) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact hcont.comp_aestronglyMeasurable hGmeas.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂P, ‖f n ω‖ ≤ |G ω| := by
    intro n
    filter_upwards [hGnn] with ω hG
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    change ‖max (G ω - (n : ℝ)) 0‖ ≤ |G ω|
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    calc max (G ω - (n : ℝ)) 0 ≤ G ω := max_le (by linarith) hG
      _ = |G ω| := (abs_of_nonneg hG).symm
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => f n ω) atTop (𝓝 0) := by
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|G ω| * 2)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hGle : G ω ≤ (n : ℝ) := by
      have h1 : G ω ≤ |G ω| := le_abs_self _
      linarith
    have hsub : G ω - (n : ℝ) ≤ 0 := by linarith
    change max (G ω - (n : ℝ)) 0 = 0
    rw [max_eq_right hsub]
  have hconv := tendsto_integral_of_dominated_convergence (F := f) (f := fun _ : Ω => (0 : ℝ))
    (fun ω => |G ω|) hf_meas hGint.abs hbound hlim
  have hEq : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal (max (G ω - (n : ℝ)) 0) ∂P).toReal =
      ∫ ω, f n ω ∂P := by
    intro n
    have hnn : 0 ≤ᵐ[P] f n := Eventually.of_forall fun ω => le_max_right _ _
    rw [integral_eq_lintegral_of_nonneg_ae hnn (hf_meas n)]
  simp only [hEq]
  simpa using hconv

/-- If `F i` is dominated by a uniformly integrable family `g i`, then the truncated upper tails
of `F i` are uniformly small. -/
private lemma node_uniform_tail_of_uniformIntegrable
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F g : ι → Ω → ℝ}
    (_hFmeas : ∀ i, AEMeasurable (F i) P)
    (hFnn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ F i ω)
    (hg_ui : UniformIntegrable g 1 P)
    (hg_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ g i ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ i, ∀ᵐ ω ∂P, F i ω ≤ C * g i ω) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ i,
      ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P ≤ ENNReal.ofReal ε := by
  intro ε hε
  by_cases hC0 : C = 0
  · refine ⟨0, le_rfl, fun i => ?_⟩
    have hzero : (fun ω => ENNReal.ofReal (max (F i ω - 0) 0)) =ᵐ[P] 0 := by
      filter_upwards [hFnn i, hdom i] with ω hFnnω hdomω
      have : F i ω = 0 := by
        have hle : F i ω ≤ 0 := by simpa [hC0] using hdomω
        linarith
      simp [this]
    rw [lintegral_congr_ae hzero]
    simp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    let ε'' : ℝ≥0∞ := ENNReal.ofReal (ε / (C + 1))
    have hε''pos : 0 < ε'' := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨C0, hC0⟩ := hg_ui.spec (p := 1) (by norm_num) (by norm_num) hε''pos
    refine ⟨C * (C0 : ℝ), by positivity, fun i => ?_⟩
    let s : Set Ω := {ω | C0 ≤ ‖g i ω‖₊}
    have hs_meas : NullMeasurableSet s P :=
      nullMeasurableSet_le aemeasurable_const (hg_ui.aestronglyMeasurable i).nnnorm.aemeasurable
    have hind_meas : AEStronglyMeasurable (s.indicator (g i)) P :=
      (hg_ui.aestronglyMeasurable i).indicator₀ hs_meas
    have hspec := hC0 i
    rw [eLpNorm_one_eq_lintegral_enorm hind_meas] at hspec
    have hmono : ∫⁻ ω, ENNReal.ofReal (max (F i ω - C * (C0 : ℝ)) 0) ∂P ≤
        ∫⁻ ω, ENNReal.ofReal C * ENNReal.ofReal (s.indicator (g i) ω) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hFnn i, hdom i, hg_nn i] with ω hFnnω hdomω hgω
      have hg0 : 0 ≤ g i ω := hgω
      have hnn : ‖g i ω‖₊ = NNReal.mk (g i ω) hg0 := by
        apply NNReal.coe_injective
        simp [Real.norm_eq_abs, abs_of_nonneg hg0]
      have hmem : ω ∈ s ↔ (C0 : ℝ) ≤ g i ω := by
        simp only [s, Set.mem_ofPred_eq, hnn]
        exact NNReal.coe_le_coe
      by_cases hω : ω ∈ s
      · have hCs : (C0 : ℝ) ≤ g i ω := hmem.mp hω
        have hind : s.indicator (g i) ω = g i ω := Set.indicator_of_mem hω _
        rw [hind]
        have hle : max (F i ω - C * (C0 : ℝ)) 0 ≤ C * g i ω := by
          refine max_le ?_ (mul_nonneg hC hg0)
          have hCC0 : 0 ≤ C * (C0 : ℝ) := mul_nonneg hC C0.coe_nonneg
          calc F i ω - C * (C0 : ℝ) ≤ C * g i ω - C * (C0 : ℝ) := sub_le_sub_right hdomω _
            _ ≤ C * g i ω := sub_le_self _ hCC0
        calc ENNReal.ofReal (max (F i ω - C * (C0 : ℝ)) 0)
            ≤ ENNReal.ofReal (C * g i ω) := ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal C * ENNReal.ofReal (g i ω) := ENNReal.ofReal_mul hC
      · have hCs : g i ω < (C0 : ℝ) := lt_of_not_ge (fun h => hω (hmem.mpr h))
        have hind : s.indicator (g i) ω = 0 := Set.indicator_of_notMem hω _
        rw [hind, ENNReal.ofReal_zero, mul_zero]
        have hle : F i ω ≤ C * (C0 : ℝ) := by
          calc F i ω ≤ C * g i ω := hdomω
            _ ≤ C * (C0 : ℝ) := mul_le_mul_of_nonneg_left (le_of_lt hCs) hC
        rw [max_eq_right (by linarith : F i ω - C * (C0 : ℝ) ≤ 0), ENNReal.ofReal_zero]
    have hstep : ∫⁻ ω, ENNReal.ofReal C * ENNReal.ofReal (s.indicator (g i) ω) ∂P ≤
        ENNReal.ofReal ε := by
      rw [lintegral_const_mul'' _ (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hind_meas).aemeasurable]
      have hEq : ∫⁻ ω, ENNReal.ofReal (s.indicator (g i) ω) ∂P =
          ∫⁻ ω, ‖s.indicator (g i) ω‖ₑ ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg_nn i] with ω hgω
        by_cases hω : ω ∈ s
        · have hg0 : 0 ≤ g i ω := hgω
          simp [Set.indicator_of_mem hω, Real.enorm_of_nonneg hg0]
        · simp [Set.indicator_of_notMem hω]
      rw [hEq]
      calc ENNReal.ofReal C * (∫⁻ ω, ‖s.indicator (g i) ω‖ₑ ∂P)
          ≤ ENNReal.ofReal (C + 1) * (∫⁻ ω, ‖s.indicator (g i) ω‖ₑ ∂P) :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) bot_le
        _ ≤ ENNReal.ofReal (C + 1) * ε'' :=
            mul_le_mul_of_nonneg_left hspec bot_le
        _ = ENNReal.ofReal (C + 1) * ENNReal.ofReal (ε / (C + 1)) := rfl
        _ = ENNReal.ofReal ((C + 1) * (ε / (C + 1))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ε := by
              congr 1
              field_simp
    exact hmono.trans hstep

/-- If `F i` converges in distribution to `G`, the family `F i` has uniformly small upper tails,
and `G` is integrable, then the lower Lebesgue integrals converge. -/
private lemma node_tendsto_lintegral_of_tendstoInDistribution
    {ι Ω Ω' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → Ω → ℝ} {G : Ω' → ℝ}
    (hFmeas : ∀ i, AEMeasurable (F i) P) (hGmeas : AEMeasurable G P')
    (_hFnn : ∀ i, 0 ≤ᵐ[P] F i) (hGnn : 0 ≤ᵐ[P'] G)
    (hdist : TendstoInDistribution F l G (fun _ => P) P')
    (hFtail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ i,
      ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P ≤ ENNReal.ofReal ε)
    (hGint : Integrable G P') :
    Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P) l
      (𝓝 (∫⁻ ω, ENNReal.ofReal (G ω) ∂P')) := by
  classical
  -- the truncated integrals converge by weak convergence
  let ψ : ℝ → ℝ → ℝ≥0 := fun M y =>
    Real.toNNReal (min (max y 0) (max M 0))
  have hψ_cont : ∀ M : ℝ, Continuous (ψ M) := by
    intro M
    exact continuous_real_toNNReal.comp
      ((continuous_id.max continuous_const).min continuous_const)
  have htrunc : ∀ M : ℝ, 0 ≤ M →
      Tendsto (fun i => ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P) l
        (𝓝 (∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P')) := by
    intro M hM
    let φ : ℝ →ᵇ ℝ≥0 :=
      { toFun := ψ M
        continuous_toFun := hψ_cont M
        map_bounded' := ⟨max M 0, fun x y => by
          have hx : (ψ M x : ℝ) ≤ max M 0 := by
            change (Real.toNNReal (min (max x 0) (max M 0)) : ℝ) ≤ max M 0
            rw [Real.coe_toNNReal _ (le_min (le_max_right _ _) (le_max_right _ _))]
            exact min_le_right _ _
          have hy : (ψ M y : ℝ) ≤ max M 0 := by
            change (Real.toNNReal (min (max y 0) (max M 0)) : ℝ) ≤ max M 0
            rw [Real.coe_toNNReal _ (le_min (le_max_right _ _) (le_max_right _ _))]
            exact min_le_right _ _
          have hx0 : (0 : ℝ) ≤ ψ M x := (ψ M x).coe_nonneg
          have hy0 : (0 : ℝ) ≤ ψ M y := (ψ M y).coe_nonneg
          rw [NNReal.dist_eq, abs_le]
          constructor <;> linarith ⟩ }
    have hw := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hdist.tendsto) φ
    have hfun : (fun y : ℝ => ((φ y : ℝ≥0) : ℝ≥0∞)) =
        (fun y : ℝ => ENNReal.ofReal (min (max y 0) M)) := by
      funext y
      dsimp [φ, ψ]
      rw [show min (max y 0) (max M 0) = min (max y 0) M from by rw [max_eq_left hM]]
      rfl
    have hmapF : ∀ i, ∫⁻ y, ((φ y : ℝ≥0) : ℝ≥0∞) ∂(P.map (F i)) =
        ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P := by
      intro i
      rw [hfun]
      exact lintegral_map' (ENNReal.measurable_ofReal.comp
        ((measurable_id.max measurable_const).min measurable_const)).aemeasurable (hFmeas i)
    have hmapG : ∫⁻ y, ((φ y : ℝ≥0) : ℝ≥0∞) ∂(P'.map G) =
        ∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P' := by
      rw [hfun]
      exact lintegral_map' (ENNReal.measurable_ofReal.comp
        ((measurable_id.max measurable_const).min measurable_const)).aemeasurable hGmeas
    simp only [ProbabilityMeasure.coe_mk] at hw
    simp_rw [hmapF] at hw
    rwa [hmapG] at hw
  -- tail of `G` tends to zero
  have hTG : Tendsto (fun n : ℕ =>
      (∫⁻ ω, ENNReal.ofReal (max (G ω - (n : ℝ)) 0) ∂P').toReal) atTop (𝓝 0) :=
    node_tendsto_tail_integral hGmeas hGnn hGint
  -- prove convergence after applying `toReal`
  have hreal : Tendsto (fun i => (∫⁻ ω, ENNReal.ofReal (F i ω) ∂P).toReal) l
      (𝓝 ((∫⁻ ω, ENNReal.ofReal (G ω) ∂P').toReal)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε4 : 0 < ε / 4 := by positivity
    have hstartG0 := (Metric.tendsto_nhds.mp hTG) (ε / 4) hε4
    rw [eventually_atTop] at hstartG0
    obtain ⟨nG, hstartG⟩ := hstartG0
    obtain ⟨MF, hMF, hFtail'⟩ := hFtail (ε / 4) hε4
    let M : ℝ := max (nG : ℝ) MF
    have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg nG) (le_max_left _ _)
    have htailF : ∀ i, (∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P).toReal ≤ ε / 4 := by
      intro i
      have hle : ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P ≤ ENNReal.ofReal (ε / 4) := by
        refine le_trans ?_ (hFtail' i)
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact max_le_max_right _ (by linarith [le_max_right (nG : ℝ) MF])
      calc (∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P).toReal
          ≤ (ENNReal.ofReal (ε / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ε / 4 := ENNReal.toReal_ofReal (by positivity)
    have hGtailfin : ∀ n : ℕ,
        ∫⁻ ω, ENNReal.ofReal (max (G ω - (n : ℝ)) 0) ∂P' ≠ ∞ := by
      intro n
      refine ne_of_lt ?_
      have hle : ∫⁻ ω, ENNReal.ofReal (max (G ω - (n : ℝ)) 0) ∂P' ≤
          ∫⁻ ω, ENNReal.ofReal |G ω| ∂P' := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt 0 (G ω) with h0 | h0
        · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          calc max (G ω - (n : ℝ)) 0 ≤ G ω := max_le (by linarith) h0
            _ = |G ω| := (abs_of_nonneg h0).symm
        · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : G ω - (n : ℝ) ≤ 0 := by linarith
          rw [max_eq_right this]
          exact abs_nonneg _
      exact lt_of_le_of_lt hle (Integrable.lintegral_lt_top hGint.abs)
    have htailG : (∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P').toReal ≤ ε / 4 := by
      have hle : ∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P' ≤
          ∫⁻ ω, ENNReal.ofReal (max (G ω - (nG : ℝ)) 0) ∂P' := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact max_le_max_right _ (by linarith [le_max_left (nG : ℝ) MF])
      calc (∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P').toReal
          ≤ (∫⁻ ω, ENNReal.ofReal (max (G ω - (nG : ℝ)) 0) ∂P').toReal :=
            ENNReal.toReal_mono (hGtailfin nG) hle
        _ ≤ ε / 4 := by
            have h := hstartG nG le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
            exact le_of_lt h
    have htrunc_cont : Tendsto (fun i =>
        (∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P).toReal) l
        (𝓝 ((∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P').toReal)) := by
      have hT := htrunc M hM0
      have hTfin : (∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P') ≠ ∞ := by
        refine ne_of_lt ?_
        have hle : ∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P' ≤
            ∫⁻ _, ENNReal.ofReal M ∂P' := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
          exact min_le_right _ _
        have hconst : ∫⁻ _ : Ω', ENNReal.ofReal M ∂P' = ENNReal.ofReal M := by simp
        rw [hconst] at hle
        exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
      have := (ENNReal.continuousAt_toReal hTfin).tendsto.comp hT
      simpa [Function.comp_def] using this
    have hev := (Metric.tendsto_nhds.mp htrunc_cont) (ε / 2) (by positivity)
    filter_upwards [hev] with i hi
    -- decompositions
    have hEqF : ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P =
        ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P +
          ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P := by
      have hmeas : AEMeasurable (fun ω : Ω => ENNReal.ofReal (min (max (F i ω) 0) M)) P :=
        (ENNReal.measurable_ofReal.comp ((measurable_id.max measurable_const).min measurable_const)).comp_aemeasurable (hFmeas i)
      have hadd : ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P +
          ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P =
          ∫⁻ ω, (ENNReal.ofReal (min (max (F i ω) 0) M) +
            ENNReal.ofReal (max (F i ω - M) 0)) ∂P :=
        (lintegral_add_left' hmeas _).symm
      rw [hadd]
      exact lintegral_congr fun ω => node_ofReal_eq_trunc_add_tail _ _ hM0
    have hEqG : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P' =
        ∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P' +
          ∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P' := by
      have hmeas : AEMeasurable (fun ω : Ω' => ENNReal.ofReal (min (max (G ω) 0) M)) P' :=
        (ENNReal.measurable_ofReal.comp ((measurable_id.max measurable_const).min measurable_const)).comp_aemeasurable hGmeas
      have hadd : ∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P' +
          ∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P' =
          ∫⁻ ω, (ENNReal.ofReal (min (max (G ω) 0) M) +
            ENNReal.ofReal (max (G ω - M) 0)) ∂P' :=
        (lintegral_add_left' hmeas _).symm
      rw [hadd]
      exact lintegral_congr fun ω => node_ofReal_eq_trunc_add_tail _ _ hM0
    have hfinF : (∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P) ≠ ∞ := by
      refine ne_of_lt ?_
      have hle : ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P ≤
          ∫⁻ _, ENNReal.ofReal M ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact min_le_right _ _
      have hconst : ∫⁻ _ : Ω, ENNReal.ofReal M ∂P = ENNReal.ofReal M := by simp
      rw [hconst] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have hfinG : (∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P') ≠ ∞ := by
      refine ne_of_lt ?_
      have hle : ∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P' ≤
          ∫⁻ _, ENNReal.ofReal M ∂P' := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact min_le_right _ _
      have hconst : ∫⁻ _ : Ω', ENNReal.ofReal M ∂P' = ENNReal.ofReal M := by simp
      rw [hconst] at hle
      exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
    have htailFfin : (∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P) ≠ ∞ := by
      have hleMF : ∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P ≤
          ∫⁻ ω, ENNReal.ofReal (max (F i ω - MF) 0) ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact max_le_max_right _ (by linarith [le_max_right (nG : ℝ) MF])
      exact ne_of_lt (lt_of_le_of_lt (le_trans hleMF (hFtail' i)) ENNReal.ofReal_lt_top)
    have htailGfin : (∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P') ≠ ∞ := by
      have hle' : ∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P' ≤
          ∫⁻ ω, ENNReal.ofReal |G ω| ∂P' := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        rcases le_or_gt 0 (G ω) with h0 | h0
        · calc max (G ω - M) 0 ≤ G ω := max_le (by linarith) h0
            _ = |G ω| := (abs_of_nonneg h0).symm
        · have hsub : G ω - M ≤ 0 := by linarith
          rw [max_eq_right hsub]
          exact abs_nonneg _
      exact ne_of_lt (lt_of_le_of_lt hle' (Integrable.lintegral_lt_top hGint.abs))
    rw [hEqF, hEqG, ENNReal.toReal_add hfinF htailFfin, ENNReal.toReal_add hfinG htailGfin]
    have h1 : |(∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P).toReal -
        (∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P').toReal| < ε / 2 := by
      rw [Real.dist_eq] at hi
      exact hi
    have h2 : |(∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P).toReal| ≤ ε / 4 := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact htailF i
    have h3 : |(∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P').toReal| ≤ ε / 4 := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact htailG
    have hsplit : ∀ (a b c d : ℝ), |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := by
      intro a b c d
      have : (a + b) - (c + d) = (a - c) + b + (-d) := by ring
      rw [this]
      calc |(a - c) + b + (-d)| ≤ |(a - c) + b| + |-d| := abs_add_le _ _
        _ ≤ |a - c| + |b| + |d| := by rw [abs_neg]; gcongr; exact abs_add_le _ _
    rw [Real.dist_eq]
    have hb := hsplit
      (∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) M) ∂P).toReal
      (∫⁻ ω, ENNReal.ofReal (max (F i ω - M) 0) ∂P).toReal
      (∫⁻ ω, ENNReal.ofReal (min (max (G ω) 0) M) ∂P').toReal
      (∫⁻ ω, ENNReal.ofReal (max (G ω - M) 0) ∂P').toReal
    linarith [hb, h1, h2, h3]
  -- lift to `ENNReal`
  have hLfin : ∫⁻ ω, ENNReal.ofReal (G ω) ∂P' ≠ ∞ :=
    (Integrable.lintegral_lt_top hGint).ne
  have hLi_fin : ∀ i, ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P ≠ ∞ := by
    intro i
    obtain ⟨MF, hMF, hFtail'⟩ := hFtail 1 zero_lt_one
    have hle : ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P ≤
        (∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) MF) ∂P) + ENNReal.ofReal 1 := by
      have hEq : ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P =
          ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) MF) ∂P +
            ∫⁻ ω, ENNReal.ofReal (max (F i ω - MF) 0) ∂P := by
        have hmeas : AEMeasurable
            (fun ω : Ω => ENNReal.ofReal (min (max (F i ω) 0) MF)) P :=
          (ENNReal.measurable_ofReal.comp
            ((measurable_id.max measurable_const).min measurable_const)).comp_aemeasurable (hFmeas i)
        have hadd : ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) MF) ∂P +
            ∫⁻ ω, ENNReal.ofReal (max (F i ω - MF) 0) ∂P =
            ∫⁻ ω, (ENNReal.ofReal (min (max (F i ω) 0) MF) +
              ENNReal.ofReal (max (F i ω - MF) 0)) ∂P :=
          (lintegral_add_left' hmeas _).symm
        rw [hadd]
        exact lintegral_congr fun ω => node_ofReal_eq_trunc_add_tail _ _ hMF
      rw [hEq]
      exact add_le_add_right (hFtail' i) _
    have hfin1 : (∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) MF) ∂P) < ∞ := by
      have hle2 : ∫⁻ ω, ENNReal.ofReal (min (max (F i ω) 0) MF) ∂P ≤
          ∫⁻ _, ENNReal.ofReal MF ∂P := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
        exact min_le_right _ _
      have hconst : ∫⁻ _ : Ω, ENNReal.ofReal MF ∂P = ENNReal.ofReal MF := by simp
      rw [hconst] at hle2
      exact lt_of_le_of_lt hle2 ENNReal.ofReal_lt_top
    have hfin2 : ENNReal.ofReal (1 : ℝ) < ∞ := ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩))
  have hlift : Tendsto (fun i => ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (F i ω) ∂P).toReal)) l
      (𝓝 (ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (G ω) ∂P').toReal))) :=
    ENNReal.tendsto_ofReal hreal
  have heqF : ∀ i, ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (F i ω) ∂P).toReal) =
      ∫⁻ ω, ENNReal.ofReal (F i ω) ∂P := fun i => ENNReal.ofReal_toReal (hLi_fin i)
  have heqG : ENNReal.ofReal ((∫⁻ ω, ENNReal.ofReal (G ω) ∂P').toReal) =
      ∫⁻ ω, ENNReal.ofReal (G ω) ∂P' := ENNReal.ofReal_toReal hLfin
  simpa only [heqF, heqG] using hlift

/-! ### Case of a negative extended mean -/

/-- A law whose extended mean is negative has a smaller positive than negative part, under the
non-degeneracy assumption that at least one part is finite. -/
private lemma node_lintegrals_lt_of_extMean_neg {μ : Measure ℝ}
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean < 0) :
    ∫⁻ x, ENNReal.ofReal x ∂μ < ∫⁻ x, ENNReal.ofReal (-x) ∂μ := by
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  set B : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-x) ∂μ
  have hA : A ≠ ∞ := by
    intro hA
    have hB : B ≠ ∞ := by
      rcases hmean with h | h
      · exact absurd hA h
      · exact h
    have htop : μ.extMean = ⊤ := by
      rw [extMean_spec μ |>.2.1.mpr ⟨hA, hB⟩]
    rw [htop] at hm
    simp at hm
  by_cases hB : B = ∞
  · rw [hB]; exact lt_top_iff_ne_top.mpr hA
  · have hreal : A.toReal < B.toReal := by
      have hE : μ.extMean = ((A.toReal - B.toReal : ℝ) : EReal) := by
        rw [Measure.extMean, ← EReal.coe_ennreal_toReal hA, ← EReal.coe_ennreal_toReal hB,
          ← EReal.coe_sub]
      rw [hE] at hm
      have hm' : A.toReal - B.toReal < (0 : ℝ) := by
        exact EReal.coe_lt_coe_iff.mp (by simpa using hm)
      linarith
    exact (ENNReal.toReal_lt_toReal hA hB).mp hreal

/-- If all values of a sequence are strictly below `t`, then its occupation measure seen from `t`
is zero. -/
private lemma node_futureFrom_occupationMeasure_eq_zero {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    {t : ℝ} (h : ∀ n, X n ω < t) :
    (occupationMeasure X ω).futureFrom t = 0 := by
  ext B hB
  rw [(futureFrom_apply _ t hB).1]
  have hB' : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ) + t) '' B) :=
    (measurableEmbedding_coe_nnreal_add_const t).measurableSet_image.mpr hB
  rw [Kallenberg.occupationMeasure_apply X ω hB']
  have hempty : {n : ℕ | X n ω ∈ (fun x : ℝ≥0 => (x : ℝ) + t) '' B} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, -, hx⟩
    have hxle : t ≤ X n ω := by
      rw [← hx]
      have := x.coe_nonneg
      linarith
    linarith [h n]
  rw [hempty]
  simp

/-- [kallenberg2021], Theorem 12.21 (i), in the case of a negative extended mean: the occupation
measure seen from `t` tends to `0` in distribution. -/
private theorem node_tendstoVaguelyInDistribution_occupationMeasure_zero_of_extMean_neg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (_hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean < 0) :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  intro f hf_cont hf_comp hf_nn
  -- the zero-start walk and its negative
  let Y : ℕ → Ω → ℝ := fun n ω => X n ω - X 0 ω
  have hY : IsRandomWalk Y P := hX.isRandomWalk_sub
  have hstep : HasLaw (Y 1) μ P := by simpa [Y] using hX.hasLaw_step
  have hAB := node_lintegrals_lt_of_extMean_neg hmean hm
  have hlintA : ∫⁻ ω, ENNReal.ofReal (Y 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal x ∂μ :=
    hstep.lintegral_comp ENNReal.measurable_ofReal.aemeasurable
  have hlintB : ∫⁻ ω, ENNReal.ofReal (-Y 1 ω) ∂P = ∫⁻ x, ENNReal.ofReal (-x) ∂μ :=
    hstep.lintegral_comp (ENNReal.measurable_ofReal.comp measurable_neg).aemeasurable
  have hnegY : IsRandomWalk (fun n ω => -Y n ω) P := isRandomWalk_neg hY
  have hcond : ∫⁻ ω, ENNReal.ofReal (-(fun n ω => -Y n ω) 1 ω) ∂P <
      ∫⁻ ω, ENNReal.ofReal ((fun n ω => -Y n ω) 1 ω) ∂P := by
    simp only
    have h1 : (fun ω => ENNReal.ofReal (- -Y 1 ω)) = fun ω => ENNReal.ofReal (Y 1 ω) := by
      funext ω; simp
    rw [h1, hlintA, hlintB]
    exact hAB
  have htop : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => -Y n ω) atTop atTop :=
    (Kallenberg.ae_tendsto_atTop_and_isTransientWalk_of_mean_pos hnegY hcond).1
  -- almost surely the walk tends to `-∞`
  have hXbot : ∀ᵐ ω ∂P, Filter.Tendsto (fun n => X n ω) atTop atBot := by
    filter_upwards [htop] with ω hω
    rw [Filter.tendsto_atBot]
    intro a
    have hev : ∀ᶠ n in atTop, X 0 ω - a < -Y n ω :=
      hω.eventually (Filter.eventually_gt_atTop (X 0 ω - a))
    filter_upwards [hev] with n hn
    have hXeq : X n ω = X 0 ω - (-Y n ω) := by
      simp [Y]
    linarith
  -- measurability of the scalar integrals
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  let F : ℝ → Ω → ℝ := fun t ω => ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)
  have hFmeas : ∀ t, AEMeasurable (F t) P := fun t =>
    node_aemeasurable_integral_futureFrom hXm hf_cont hf_nn t
  -- the limit is `0`
  have hlim : (fun _ : Ω => ∫ x, f x ∂((0 : Measure ℝ≥0) : Measure ℝ≥0)) = fun _ : Ω => (0 : ℝ) := by
    funext ω
    simp
  rw [hlim]
  refine tendstoInDistribution_of_ae_tendsto (Z := fun _ : Ω => (0 : ℝ)) hFmeas ?_ ?_
  · exact aemeasurable_const
  · filter_upwards [hXbot] with ω hω
    obtain ⟨S, hS⟩ := Filter.bddAbove_range_of_tendsto_atTop_atBot hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max S 0)] with t ht
    have hzero : (occupationMeasure X ω).futureFrom t = 0 := by
      refine node_futureFrom_occupationMeasure_eq_zero fun n => ?_
      have hn : X n ω ≤ S := hS ⟨n, rfl⟩
      have h0 : S < t := lt_of_le_of_lt (le_max_left _ _) ht
      linarith
    symm
    rw [hzero]
    simp

/-! ### Uniform bounds for continuous compactly supported tests -/

/-- A continuous compactly supported function on a pseudometric space is bounded and vanishes
outside a closed ball around any point. -/
private lemma exists_abs_le_and_eq_zero_of_lt_dist {α : Type*} [PseudoMetricSpace α] (x₀ : α) {f : α → ℝ}
    (hf_cont : Continuous f) (hf_comp : HasCompactSupport f) :
    ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ (∀ x, |f x| ≤ C) ∧ (∀ x, R < dist x x₀ → f x = 0) := by
  obtain ⟨C₀, hC₀⟩ := hf_cont.bounded_above_of_compact_support hf_comp
  obtain ⟨R₀, hR₀⟩ := hf_comp.isCompact.isBounded.subset_closedBall x₀
  refine ⟨max C₀ 0, max R₀ 0, le_max_right _ _, le_max_right _ _, fun x => ?_, fun x hx => ?_⟩
  · exact (hC₀ x).trans (le_max_left _ _)
  · exact image_eq_zero_of_notMem_tsupport fun hmem =>
      hx.not_ge ((Metric.mem_closedBall.1 (hR₀ hmem)).trans (le_max_left _ _))

/-- The integral of a continuous compactly supported test function against `ξ` seen from `t` is
bounded by a constant times the mass of a fixed translate of `[0, R]`. -/
private lemma node_lintegral_futureFrom_le {f : ℝ≥0 → ℝ} (hf_cont : Continuous f)
    (hf_comp : HasCompactSupport f) :
    ∃ (C R : ℝ), 0 ≤ C ∧ 0 ≤ R ∧ ∀ (ξ : Measure ℝ) (t : ℝ),
      ∫⁻ x, ENNReal.ofReal (f x) ∂(ξ.futureFrom t) ≤
        ENNReal.ofReal C * ξ ((fun y : ℝ => y + t) '' Set.Icc (0 : ℝ) R) := by
  obtain ⟨C, R, hC, hR, hbound, hsupp'⟩ := exists_abs_le_and_eq_zero_of_lt_dist 0 hf_cont hf_comp
  have hsupp : ∀ x : ℝ≥0, R < (x : ℝ) → f x = 0 := fun x hx => hsupp' x (by simpa [NNReal.dist_eq] using hx)
  refine ⟨C, R, hC, hR, fun ξ t => ?_⟩
  let RN : ℝ≥0 := ⟨R, hR⟩
  have hImg : (fun y : ℝ => y + t) '' Set.Icc (0 : ℝ) R =
      (fun x : ℝ≥0 => (x : ℝ) + t) '' Set.Icc (0 : ℝ≥0) RN := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨⟨y, hy.1⟩, ⟨hy.1, ?_⟩, rfl⟩
      exact_mod_cast hy.2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x : ℝ), ⟨x.coe_nonneg, ?_⟩, rfl⟩
      exact_mod_cast hx.2
  rw [hImg, ← (futureFrom_apply ξ t (B := Set.Icc (0 : ℝ≥0) RN) measurableSet_Icc).1]
  have hmono : ∫⁻ x, ENNReal.ofReal (f x) ∂(ξ.futureFrom t) ≤
      ∫⁻ x, ENNReal.ofReal C * (Set.Icc (0 : ℝ≥0) RN).indicator (1 : ℝ≥0 → ℝ≥0∞) x
        ∂(ξ.futureFrom t) := by
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.Icc (0 : ℝ≥0) RN
    · have hxr : (x : ℝ) ≤ R := by exact_mod_cast hx.2
      have hfx : ENNReal.ofReal (f x) ≤ ENNReal.ofReal C :=
        ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hbound x))
      simpa [Set.indicator_of_mem hx, hxr] using hfx
    · have hxr : R < (x : ℝ) := by
        have hx2 : ¬ ((x : ℝ) ≤ R) := fun hle => hx ⟨bot_le, hle⟩
        exact lt_of_not_ge hx2
      have hfx0 : f x = 0 := hsupp x hxr
      simp [Set.indicator_of_notMem hx, hfx0]
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂(ξ.futureFrom t)
      ≤ ∫⁻ x, ENNReal.ofReal C * (Set.Icc (0 : ℝ≥0) RN).indicator (1 : ℝ≥0 → ℝ≥0∞) x
          ∂(ξ.futureFrom t) := hmono
    _ = ENNReal.ofReal C * ∫⁻ x, (Set.Icc (0 : ℝ≥0) RN).indicator (1 : ℝ≥0 → ℝ≥0∞) x
          ∂(ξ.futureFrom t) :=
        lintegral_const_mul (ENNReal.ofReal C)
          (measurable_const.indicator measurableSet_Icc)
    _ = ENNReal.ofReal C * ξ.futureFrom t (Set.Icc (0 : ℝ≥0) RN) := by
        rw [lintegral_indicator_one measurableSet_Icc]

/-- Converting the lower Lebesgue integral of a nonnegative test function against a random
measure into the lower Lebesgue integral of the scalar integral. -/
private lemma node_lintegral_futureFrom_eq_ofReal_integral
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hXm : ∀ n, AEMeasurable (X n) P) (htr : IsTransientWalk X P)
    {f : ℝ≥0 → ℝ} (hf_cont : Continuous f) (hf_comp : HasCompactSupport f)
    (hf_nn : ∀ x, 0 ≤ f x) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂((occupationIntensity X P).futureFrom t) =
      ∫⁻ ω, ENNReal.ofReal (∫ x, f x ∂((occupationMeasure X ω).futureFrom t)) ∂P := by
  have hlin := node_lintegral_futureFrom_occupationIntensity hXm t
    (g := fun x : ℝ≥0 => ENNReal.ofReal (f x))
    (ENNReal.measurable_ofReal.comp hf_cont.measurable)
  rw [hlin]
  obtain ⟨C, R, hC, hR, hle⟩ := node_lintegral_futureFrom_le hf_cont hf_comp
  let RN : ℝ≥0 := ⟨R, hR⟩
  have hImg : (fun x : ℝ≥0 => (x : ℝ) + t) '' Set.Icc (0 : ℝ≥0) RN =
      (fun y : ℝ => y + t) '' Set.Icc (0 : ℝ) R := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(x : ℝ), ⟨x.coe_nonneg, by exact_mod_cast hx.2⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy.1⟩, ⟨bot_le, by exact_mod_cast hy.2⟩, rfl⟩
  refine lintegral_congr_ae ?_
  filter_upwards [(Kallenberg.isTransientWalk_iff_ae_isBoundedlyFinite (X := X) (P := P)).1 htr]
    with ω hfin
  let ξ : Measure ℝ≥0 := (occupationMeasure X ω).futureFrom t
  have hξfin : ξ (Set.Icc (0 : ℝ≥0) RN) < ∞ := by
    have hIcc : (fun x : ℝ≥0 => (x : ℝ) + t) '' Set.Icc (0 : ℝ≥0) RN =
        Set.Icc t (t + R) := by
      rw [hImg]
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      · rintro ⟨hz1, hz2⟩
        exact ⟨z - t, ⟨by linarith, by linarith⟩, by ring⟩
    change ((occupationMeasure X ω).futureFrom t) (Set.Icc (0 : ℝ≥0) RN) < ∞
    rw [(futureFrom_apply _ t measurableSet_Icc).1, hIcc]
    exact hfin.measure_lt_top_of_isBounded (Metric.isBounded_Icc t (t + R))
  have hlin_fin : ∫⁻ x, ENNReal.ofReal (f x) ∂ξ < ∞ := by
    have hle' : ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * ξ (Set.Icc (0 : ℝ≥0) RN) := by
      have h := hle (occupationMeasure X ω) t
      change ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * (occupationMeasure X ω)
          ((fun y : ℝ => y + t) '' Set.Icc (0 : ℝ) R) at h
      rw [← hImg, ← (futureFrom_apply (occupationMeasure X ω) t measurableSet_Icc).1] at h
      exact h
    exact lt_of_le_of_lt hle' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξfin)
  have hF_eq : ∫ x, f x ∂ξ =
      (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
      hf_cont.aestronglyMeasurable]
  change ∫⁻ x, ENNReal.ofReal (f x) ∂ξ =
    ENNReal.ofReal (∫ x, f x ∂ξ)
  rw [hF_eq, ENNReal.ofReal_toReal hlin_fin.ne]

/-- The scalar integrals of a continuous compactly supported nonnegative test function against the
occupation measure seen from `t` have uniformly small upper tails. -/
private lemma node_uniform_tail_futureFrom
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (htr : IsTransientWalk X P)
    {f : ℝ≥0 → ℝ} (hf_cont : Continuous f) (hf_comp : HasCompactSupport f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ∫⁻ ω, ENNReal.ofReal (max ((∫ x, f x ∂((occupationMeasure X ω).futureFrom t)) - M) 0)
          ∂P ≤ ENNReal.ofReal ε := by
  intro ε hε
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  obtain ⟨C, R, hC, hR, hle⟩ := node_lintegral_futureFrom_le hf_cont hf_comp
  let RN : ℝ≥0 := ⟨R, hR⟩
  let B : Set ℝ := Set.Icc (0 : ℝ) R
  have hBmeas : MeasurableSet B := measurableSet_Icc
  have hBbd : Bornology.IsBounded B := Metric.isBounded_Icc (0 : ℝ) R
  obtain ⟨hfin_all, _, hUI⟩ :=
    Kallenberg.Internal.Renewal.uniformIntegrable_occupationMeasure_translate hX htr hBmeas hBbd
  let g : ℝ → Ω → ℝ := fun x ω =>
    (occupationMeasure X ω ((fun y : ℝ => y + x) '' B)).toReal
  let F : ℝ → Ω → ℝ := fun t ω =>
    ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)
  have hFmeas : ∀ t, AEMeasurable (F t) P := fun t =>
    node_aemeasurable_integral_futureFrom hXm hf_cont hf_nn t
  have hFnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ F t ω := fun t =>
    Eventually.of_forall fun ω => integral_nonneg hf_nn
  have hgnn : ∀ x, ∀ᵐ ω ∂P, 0 ≤ g x ω := fun x =>
    Eventually.of_forall fun ω => ENNReal.toReal_nonneg
  have hdom : ∀ t : ℝ, ∀ᵐ ω ∂P, F t ω ≤ C * g t ω := by
    intro t
    filter_upwards [hfin_all] with ω hfinω
    let ξ : Measure ℝ≥0 := (occupationMeasure X ω).futureFrom t
    have hξK : ξ (Set.Icc (0 : ℝ≥0) RN) =
        (occupationMeasure X ω) ((fun y : ℝ => y + t) '' B) := by
      change ((occupationMeasure X ω).futureFrom t) (Set.Icc (0 : ℝ≥0) RN) = _
      rw [(futureFrom_apply _ t measurableSet_Icc).1]
      congr 1
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x : ℝ), ⟨x.coe_nonneg, by exact_mod_cast hx.2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.1⟩, ⟨bot_le, by exact_mod_cast hy.2⟩, rfl⟩
    have hξfin : ξ (Set.Icc (0 : ℝ≥0) RN) < ∞ := by
      rw [hξK]
      exact hfinω t
    have hle' : ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * ξ (Set.Icc (0 : ℝ≥0) RN) := by
      have h := hle (occupationMeasure X ω) t
      change ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * (occupationMeasure X ω)
          ((fun y : ℝ => y + t) '' B) at h
      rw [← hξK] at h
      exact h
    have hF_eq : ∫ x, f x ∂ξ = (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
        hf_cont.aestronglyMeasurable]
    change F t ω ≤ C * g t ω
    dsimp [F]
    rw [hF_eq]
    calc (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal
        ≤ (ENNReal.ofReal C * ξ (Set.Icc (0 : ℝ≥0) RN)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξfin).ne hle'
      _ = (ENNReal.ofReal C * (occupationMeasure X ω)
            ((fun y : ℝ => y + t) '' B)).toReal := by rw [hξK]
      _ = C * g t ω := by
          rw [ENNReal.toReal_mul]
          simp [g, ENNReal.toReal_ofReal hC]
  exact node_uniform_tail_of_uniformIntegrable hFmeas hFnn hUI hgnn hC hdom ε hε

/-- [kallenberg2021], Theorem 12.21 (ii), in the case of a negative extended mean: the intensity
seen from `t` converges vaguely to `0`. -/
private theorem node_tendstoVaguely_occupationIntensity_of_extMean_neg
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (_hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hne : μ.extMean ≠ 0) (hm : μ.extMean < 0) :
    Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  have hzero : (max μ.extMean⁻¹ 0).toENNReal = 0 := by
    have hinv : μ.extMean⁻¹ ≤ 0 := EReal.inv_nonpos_of_nonpos hm.le
    rw [max_eq_right hinv, EReal.toENNReal_zero]
  rw [hzero, zero_smul]
  intro f hf_cont hf_comp hf_nn
  have htr : IsTransientWalk X P :=
    (Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero
      hX hmean hne).1
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  let F : ℝ → Ω → ℝ := fun t ω =>
    ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)
  have hFmeas : ∀ t, AEMeasurable (F t) P := fun t =>
    node_aemeasurable_integral_futureFrom hXm hf_cont hf_nn t
  have hFnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ F t ω := fun t =>
    Eventually.of_forall fun ω => integral_nonneg hf_nn
  have hdistS :=
    node_tendstoVaguelyInDistribution_occupationMeasure_zero_of_extMean_neg hX _hna hmean hm
      f hf_cont hf_comp hf_nn
  have hdist : TendstoInDistribution F atTop (fun _ : Ω => (0 : ℝ)) (fun _ => P) P := by
    refine hdistS.congr ?_ ?_
    · intro t
      filter_upwards with ω
      rfl
    · filter_upwards with ω
      simp
  have hFtail := node_uniform_tail_futureFrom hX htr hf_cont hf_comp hf_nn
  have hconv := node_tendsto_lintegral_of_tendstoInDistribution
    hFmeas aemeasurable_const hFnn (Eventually.of_forall fun _ => le_rfl) hdist hFtail
    (integrable_const (0 : ℝ))
  have hEq : ∀ t : ℝ,
      ∫⁻ x, ENNReal.ofReal (f x) ∂((occupationIntensity X P).futureFrom t) =
        ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P := by
    intro t
    exact node_lintegral_futureFrom_eq_ofReal_integral hXm htr hf_cont hf_comp hf_nn t
  have hEq0 : ∫⁻ x, ENNReal.ofReal (f x) ∂((0 : Measure ℝ≥0) : Measure ℝ≥0) = 0 := by simp
  simp_rw [hEq, hEq0]
  change Tendsto (fun t : ℝ => ∫⁻ ω : Ω, ENNReal.ofReal (F t ω) ∂P) atTop
    (𝓝 (∫⁻ _ : Ω, ENNReal.ofReal (0 : ℝ) ∂P)) at hconv
  simp at hconv
  exact hconv

/-- [kallenberg2021], Theorem 12.21 (ii), for a positive finite mean, assuming the distributional
convergence of Theorem 12.21 (i): the intensity seen from `t` converges vaguely to
`(m⁻¹ ∨ 0) λ`. -/
private theorem node_tendstoVaguely_occupationIntensity_of_tendstoVaguelyInDistribution
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (_hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hne : μ.extMean ≠ 0)
    (hint : Integrable (fun x : ℝ => x) μ) (hpos : 0 < ∫ x, x ∂μ)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω' → ℝ}
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P')
    (hdist : TendstoVaguelyInDistribution
      (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P') :
    Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  have htrX : IsTransientWalk X P :=
    (Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero
      hX hmean hne).1
  have htrY : IsTransientWalk Y P' :=
    (Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero
      hY hmean hne).1
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  have hYm : ∀ n, AEMeasurable (Y n) P' := aemeasurable_of_isRandomWalkFrom hY
  have hslope : (max μ.extMean⁻¹ 0).toENNReal = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ := by
    rw [(extMean_spec μ).1 hint, ← toENNReal_max_inv_coe_ennreal (ENNReal.ofReal_pos.2 hpos).ne',
      EReal.coe_ennreal_ofReal, max_eq_left hpos.le]
  have hstat : (occupationIntensity Y P').futureFrom 0 =
      (max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal := by
    rw [hslope]
    exact (Kallenberg.Internal.Renewal.isStationaryOnHalfLine_occupationMeasure hY hint hpos).2
  rw [← hstat]
  intro f hf_cont hf_comp hf_nn
  let F : ℝ → Ω → ℝ := fun t ω =>
    ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)
  let G : Ω' → ℝ := fun ω' =>
    ∫ x, f x ∂((occupationMeasure Y ω').futureFrom 0)
  have hFmeas : ∀ t, AEMeasurable (F t) P := fun t =>
    node_aemeasurable_integral_futureFrom hXm hf_cont hf_nn t
  have hGmeas : AEMeasurable G P' :=
    node_aemeasurable_integral_futureFrom hYm hf_cont hf_nn 0
  have hFnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ F t ω := fun t =>
    Eventually.of_forall fun ω => integral_nonneg hf_nn
  have hGnn : ∀ᵐ ω' ∂P', 0 ≤ G ω' :=
    Eventually.of_forall fun ω' => integral_nonneg hf_nn
  have hdist' : TendstoInDistribution F atTop G (fun _ => P) P' :=
    hdist f hf_cont hf_comp hf_nn
  have hFtail := node_uniform_tail_futureFrom hX htrX hf_cont hf_comp hf_nn
  -- integrability of `G`
  obtain ⟨C, R, hC, hR, hle⟩ := node_lintegral_futureFrom_le hf_cont hf_comp
  let RN : ℝ≥0 := ⟨R, hR⟩
  let B : Set ℝ := Set.Icc (0 : ℝ) R
  have hBmeas : MeasurableSet B := measurableSet_Icc
  have hBbd : Bornology.IsBounded B := Metric.isBounded_Icc (0 : ℝ) R
  obtain ⟨hfin_allY, _, hUIY⟩ :=
    Kallenberg.Internal.Renewal.uniformIntegrable_occupationMeasure_translate hY htrY hBmeas hBbd
  let gY : ℝ → Ω' → ℝ := fun x ω' =>
    (occupationMeasure Y ω' ((fun y : ℝ => y + x) '' B)).toReal
  have hg0_int : Integrable (gY 0) P' := by
    rw [← memLp_one_iff_integrable]
    exact hUIY.memLp 0
  have hdomG : ∀ᵐ ω' ∂P', ‖G ω'‖ ≤ C * gY 0 ω' := by
    filter_upwards [hfin_allY] with ω' hfinω'
    let ξ : Measure ℝ≥0 := (occupationMeasure Y ω').futureFrom 0
    have hξK : ξ (Set.Icc (0 : ℝ≥0) RN) =
        (occupationMeasure Y ω') ((fun y : ℝ => y + 0) '' B) := by
      change ((occupationMeasure Y ω').futureFrom 0) (Set.Icc (0 : ℝ≥0) RN) = _
      rw [(futureFrom_apply _ 0 measurableSet_Icc).1]
      congr 1
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(x : ℝ), ⟨x.coe_nonneg, by exact_mod_cast hx.2⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy.1⟩, ⟨bot_le, by exact_mod_cast hy.2⟩, rfl⟩
    have hξfin : ξ (Set.Icc (0 : ℝ≥0) RN) < ∞ := by
      rw [hξK]
      exact hfinω' 0
    have hle' : ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * ξ (Set.Icc (0 : ℝ≥0) RN) := by
      have h := hle (occupationMeasure Y ω') 0
      change ∫⁻ x, ENNReal.ofReal (f x) ∂ξ ≤
        ENNReal.ofReal C * (occupationMeasure Y ω')
          ((fun y : ℝ => y + 0) '' B) at h
      rw [← hξK] at h
      exact h
    have hG_eq : G ω' = (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal := by
      dsimp [G]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
        hf_cont.aestronglyMeasurable]
    have hGle : G ω' ≤ C * gY 0 ω' := by
      rw [hG_eq]
      calc (∫⁻ x, ENNReal.ofReal (f x) ∂ξ).toReal
          ≤ (ENNReal.ofReal C * ξ (Set.Icc (0 : ℝ≥0) RN)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξfin).ne hle'
        _ = (ENNReal.ofReal C * (occupationMeasure Y ω')
              ((fun y : ℝ => y + 0) '' B)).toReal := by rw [hξK]
        _ = C * gY 0 ω' := by
            rw [ENNReal.toReal_mul]
            simp [gY, ENNReal.toReal_ofReal hC]
    have hGnn' : 0 ≤ G ω' := integral_nonneg hf_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hGnn']
    exact hGle
  have hGint : Integrable G P' :=
    Integrable.mono' (hg0_int.const_mul C) hGmeas.aestronglyMeasurable hdomG
  have hconv := node_tendsto_lintegral_of_tendstoInDistribution
    hFmeas hGmeas hFnn hGnn hdist' hFtail hGint
  have hEqX : ∀ t : ℝ,
      ∫⁻ x, ENNReal.ofReal (f x) ∂((occupationIntensity X P).futureFrom t) =
        ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P := fun t =>
    node_lintegral_futureFrom_eq_ofReal_integral hXm htrX hf_cont hf_comp hf_nn t
  have hEqY : ∫⁻ x, ENNReal.ofReal (f x) ∂((occupationIntensity Y P').futureFrom 0) =
      ∫⁻ ω', ENNReal.ofReal (G ω') ∂P' :=
    node_lintegral_futureFrom_eq_ofReal_integral hYm htrY hf_cont hf_comp hf_nn 0
  simp_rw [hEqX, hEqY]
  exact hconv

/-! ### Renewal measure estimates for an infinite mean -/

/-- A uniformly bounded shift of the renewal measure, from the uniform integrability of the
occupation measure. -/
private lemma nodeInf_uniform_bound_renewalMeasure
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {B : Set ℝ} (hB : MeasurableSet B) (hBbd : Bornology.IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      μ.renewalMeasure ((fun y : ℝ => y + x) '' B) ≤ ENNReal.ofReal C := by
  have hne : μ.extMean ≠ 0 := by rw [hm]; simp
  obtain ⟨Ω₀, m₀, P₀, S, hP₀, hSm, hS⟩ :=
    Kallenberg.Internal.Renewal.exists_isRandomWalkFrom μ (Measure.dirac 0)
  have htr : IsTransientWalk S P₀ :=
    (Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero
      hS hmean hne).1
  obtain ⟨hfin, _, hUI⟩ :=
    Kallenberg.Internal.Renewal.uniformIntegrable_occupationMeasure_translate hS htr hB hBbd
  obtain ⟨C₀, hC₀⟩ := hUI.2
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  refine ⟨(C₀ : ℝ), C₀.coe_nonneg, fun x => ?_⟩
  let Bx : Set ℝ := (fun y : ℝ => y + x) '' B
  have hBx : MeasurableSet Bx :=
    (Homeomorph.addRight x).measurableEmbedding.measurableSet_image.mpr hB
  let g : Ω₀ → ℝ := fun ω => (occupationMeasure S ω Bx).toReal
  have hocc_meas : AEMeasurable (occupationMeasure S) P₀ :=
    aemeasurable_occupationMeasure (fun n => (hSm n).aemeasurable)
  have hVI : occupationIntensity S P₀ = μ.renewalMeasure := by
    rw [Kallenberg.Internal.Renewal.occupationIntensity_eq_conv_renewalMeasure hS]
    exact Measure.dirac_zero_conv μ.renewalMeasure
  have hbind : μ.renewalMeasure Bx = ∫⁻ ω, occupationMeasure S ω Bx ∂P₀ := by
    rw [← hVI]
    exact Measure.bind_apply hBx hocc_meas
  have hEq : ∫⁻ ω, occupationMeasure S ω Bx ∂P₀ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P₀ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    have hωx := hω x
    exact (ENNReal.ofReal_toReal hωx.ne).symm
  have hEng : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P₀ = eLpNorm g 1 P₀ := by
    rw [eLpNorm_one_eq_lintegral_enorm (hUI.aestronglyMeasurable x)]
    exact (lintegral_enorm_of_nonneg (fun ω => ENNReal.toReal_nonneg)).symm
  calc
    μ.renewalMeasure Bx = ∫⁻ ω, occupationMeasure S ω Bx ∂P₀ := hbind
    _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂P₀ := hEq
    _ = eLpNorm g 1 P₀ := hEng
    _ ≤ (C₀ : ℝ≥0∞) := hC₀ x
    _ = ENNReal.ofReal (C₀ : ℝ) := by simp

/-- Uniform control of the translates of a long symmetric interval by the renewal measure. -/
private lemma nodeInf_renewalTranslate_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ,
      μ.renewalMeasure ((fun y : ℝ => y + s) '' Set.Icc (-R) R) ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, hb⟩ := nodeInf_uniform_bound_renewalMeasure μ hmean hm
    (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R)) (Metric.isBounded_Icc (-R) R)
  exact ⟨C, hC, fun s => hb s⟩

/-- Shifts of a bounded compactly supported function are integrable against the renewal measure. -/
private lemma nodeInf_potential_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {F : ℝ → ℝ} (hcont : Continuous F) {C R C₁ : ℝ}
    (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0)
    (hVb : ∀ s : ℝ,
      μ.renewalMeasure ((fun y : ℝ => y + s) '' Set.Icc (-(R + 1)) (R + 1)) ≤
        ENNReal.ofReal C₁)
    (t : ℝ) :
    Integrable (fun x : ℝ => F (x - t)) μ.renewalMeasure := by
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  let A : Set ℝ := (fun y : ℝ => y + t) '' Set.Icc (-(R + 1)) (R + 1)
  have hAmeas : MeasurableSet A :=
    (Homeomorph.addRight t).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hAfin : μ.renewalMeasure A < ∞ := lt_of_le_of_lt (hVb t) ENNReal.ofReal_lt_top
  have hdom : Integrable (A.indicator fun _ : ℝ => C) μ.renewalMeasure := by
    have h1 : IntegrableOn (fun _ : ℝ => C) A μ.renewalMeasure :=
      integrableOn_const hAfin.ne
    exact h1.integrable_indicator hAmeas
  refine Integrable.mono' hdom (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx]
    exact (Real.norm_eq_abs _).trans_le (hbound (x - t))
  · rw [Set.indicator_of_notMem hx]
    have hout : ¬ (x - t ∈ Set.Icc (-(R + 1)) (R + 1)) := by
      intro hmem
      exact hx ⟨x - t, hmem, by ring⟩
    have habs : R + 1 < |x - t| := by
      by_contra hle
      have hle' : |x - t| ≤ R + 1 := le_of_not_gt hle
      exact hout (abs_le.mp hle')
    have hzero : F (x - t) = 0 := hsupp (x - t) (by linarith)
    rw [hzero, Real.norm_eq_abs, abs_zero]

/-- The renewal potential `t ↦ ∫ F(x - t) ∂V(x)` of a compactly supported test function. -/
private noncomputable def nodeInf_potential (μ : Measure ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, F (x - t) ∂μ.renewalMeasure

/-- Nonnegativity and a uniform upper bound for the renewal potential. -/
private lemma nodeInf_potential_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {F : ℝ → ℝ} (hcont : Continuous F) (hFnn : ∀ x, 0 ≤ F x)
    {C R : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ nodeInf_potential μ F t ∧
      nodeInf_potential μ F t ≤ B := by
  obtain ⟨C₁, hC₁, hVb⟩ := nodeInf_renewalTranslate_bound μ hmean hm (R + 1)
  refine ⟨C * C₁, mul_nonneg hC hC₁, fun t => ?_⟩
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  have hInt := nodeInf_potential_integrable μ hcont hbound hsupp hVb t
  have hnn : 0 ≤ nodeInf_potential μ F t := integral_nonneg fun x => hFnn (x - t)
  refine ⟨hnn, ?_⟩
  let A : Set ℝ := (fun y : ℝ => y + t) '' Set.Icc (-(R + 1)) (R + 1)
  have hAmeas : MeasurableSet A :=
    (Homeomorph.addRight t).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hAfin : μ.renewalMeasure A < ∞ := lt_of_le_of_lt (hVb t) ENNReal.ofReal_lt_top
  have hdom : Integrable (A.indicator fun _ : ℝ => C) μ.renewalMeasure := by
    have h1 : IntegrableOn (fun _ : ℝ => C) A μ.renewalMeasure :=
      integrableOn_const hAfin.ne
    exact h1.integrable_indicator hAmeas
  have hmono : nodeInf_potential μ F t ≤
      ∫ x, A.indicator (fun _ : ℝ => C) x ∂μ.renewalMeasure := by
    refine integral_mono_ae hInt hdom (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      exact le_trans (le_abs_self _) (hbound (x - t))
    · rw [Set.indicator_of_notMem hx]
      have hout : ¬ (x - t ∈ Set.Icc (-(R + 1)) (R + 1)) := by
        intro hmem
        exact hx ⟨x - t, hmem, by ring⟩
      have habs : R + 1 < |x - t| := by
        by_contra hle
        exact hout (abs_le.mp (le_of_not_gt hle))
      change F (x - t) ≤ 0
      rw [hsupp (x - t) (by linarith)]
  have hiconst : ∫ x, A.indicator (fun _ : ℝ => C) x ∂μ.renewalMeasure =
      C * (μ.renewalMeasure A).toReal := by
    rw [integral_indicator_const C hAmeas]
    simp [Measure.real, mul_comm]
  have hAreal : (μ.renewalMeasure A).toReal ≤ C₁ := by
    have hle := hVb t
    calc (μ.renewalMeasure A).toReal
        ≤ (ENNReal.ofReal C₁).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = C₁ := ENNReal.toReal_ofReal hC₁
  calc nodeInf_potential μ F t
      ≤ ∫ x, A.indicator (fun _ : ℝ => C) x ∂μ.renewalMeasure := hmono
    _ = C * (μ.renewalMeasure A).toReal := hiconst
    _ ≤ C * C₁ := mul_le_mul_of_nonneg_left hAreal hC

/-- The renewal potential of a compactly supported test function is uniformly continuous. -/
private lemma nodeInf_potential_uniformContinuous (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {F : ℝ → ℝ} (hcont : Continuous F) (hcomp : HasCompactSupport F)
    {C R : ℝ} (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0) :
    UniformContinuous (nodeInf_potential μ F) := by
  obtain ⟨C₁, hC₁, hVb⟩ := nodeInf_renewalTranslate_bound μ hmean hm (R + 1)
  have hFuc : UniformContinuous F := hcomp.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff] at hFuc ⊢
  intro ε hε
  have hden : 0 < C₁ + 1 := by linarith
  have hη : 0 < ε / (2 * (C₁ + 1)) := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀, hδ₀F⟩ := hFuc (ε / (2 * (C₁ + 1))) hη
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun s t hst => ?_⟩
  have hst1 : |s - t| < 1 := by
    have h1 : dist s t < 1 := lt_of_lt_of_le hst (min_le_right _ _)
    simpa [Real.dist_eq] using h1
  have hst0 : |s - t| < δ₀ := by
    have h1 : dist s t < δ₀ := lt_of_lt_of_le hst (min_le_left _ _)
    simpa [Real.dist_eq] using h1
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  have hInts := nodeInf_potential_integrable μ hcont hbound hsupp hVb s
  have hIntt := nodeInf_potential_integrable μ hcont hbound hsupp hVb t
  let A : Set ℝ := (fun y : ℝ => y + t) '' Set.Icc (-(R + 1)) (R + 1)
  have hAmeas : MeasurableSet A :=
    (Homeomorph.addRight t).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hAfin : μ.renewalMeasure A < ∞ := lt_of_le_of_lt (hVb t) ENNReal.ofReal_lt_top
  have hdom : Integrable (A.indicator fun _ : ℝ => ε / (2 * (C₁ + 1))) μ.renewalMeasure := by
    have h1 : IntegrableOn (fun _ : ℝ => ε / (2 * (C₁ + 1))) A μ.renewalMeasure :=
      integrableOn_const hAfin.ne
    exact h1.integrable_indicator hAmeas
  have hdiff_int : Integrable (fun x : ℝ => F (x - s) - F (x - t)) μ.renewalMeasure :=
    hInts.sub hIntt
  have hdom_point : ∀ᵐ x ∂μ.renewalMeasure,
      |F (x - s) - F (x - t)| ≤ A.indicator (fun _ : ℝ => ε / (2 * (C₁ + 1))) x := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hdist_xy : dist (x - s) (x - t) < δ₀ := by
        have : dist (x - s) (x - t) = |t - s| := by
          rw [Real.dist_eq]
          congr 1
          ring
        rw [this, abs_sub_comm]
        exact hst0
      have hd := hδ₀F hdist_xy
      rw [Real.dist_eq] at hd
      exact le_of_lt hd
    · rw [Set.indicator_of_notMem hx]
      have hout : ¬ (x - t ∈ Set.Icc (-(R + 1)) (R + 1)) := by
        intro hmem
        exact hx ⟨x - t, hmem, by ring⟩
      have habst : R + 1 < |x - t| := by
        by_contra hle
        exact hout (abs_le.mp (le_of_not_gt hle))
      have houts : R < |x - s| := by
        have htri : |x - t| ≤ |x - s| + |s - t| := by
          have : x - t = (x - s) + (s - t) := by ring
          rw [this]
          exact abs_add_le _ _
        linarith
      have hzs : F (x - s) = 0 := hsupp (x - s) houts
      have hzt : F (x - t) = 0 := hsupp (x - t) (by linarith)
      rw [hzs, hzt, sub_self, abs_zero]
  have habs : |nodeInf_potential μ F s - nodeInf_potential μ F t| ≤
      ∫ x, A.indicator (fun _ : ℝ => ε / (2 * (C₁ + 1))) x ∂μ.renewalMeasure := by
    calc |nodeInf_potential μ F s - nodeInf_potential μ F t|
        = |(∫ x, F (x - s) ∂μ.renewalMeasure) -
            (∫ x, F (x - t) ∂μ.renewalMeasure)| := by
          rw [nodeInf_potential, nodeInf_potential]
      _ = |∫ x, (F (x - s) - F (x - t)) ∂μ.renewalMeasure| := by
          rw [integral_sub hInts hIntt]
      _ ≤ ∫ x, |F (x - s) - F (x - t)| ∂μ.renewalMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, A.indicator (fun _ : ℝ => ε / (2 * (C₁ + 1))) x ∂μ.renewalMeasure :=
          integral_mono_ae (hInts.sub hIntt).abs hdom hdom_point
  have hiconst : ∫ x, A.indicator (fun _ : ℝ => ε / (2 * (C₁ + 1))) x ∂μ.renewalMeasure =
      (ε / (2 * (C₁ + 1))) * (μ.renewalMeasure A).toReal := by
    rw [integral_indicator_const (ε / (2 * (C₁ + 1))) hAmeas]
    simp [Measure.real, mul_comm]
  have hAreal : (μ.renewalMeasure A).toReal ≤ C₁ := by
    calc (μ.renewalMeasure A).toReal
        ≤ (ENNReal.ofReal C₁).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVb t)
      _ = C₁ := ENNReal.toReal_ofReal hC₁
  have hle : (ε / (2 * (C₁ + 1))) * (μ.renewalMeasure A).toReal < ε := by
    have hC1lt : C₁ < 2 * (C₁ + 1) := by linarith
    have hstrict := mul_lt_mul_of_pos_left hC1lt hη
    calc (ε / (2 * (C₁ + 1))) * (μ.renewalMeasure A).toReal
        ≤ (ε / (2 * (C₁ + 1))) * C₁ := mul_le_mul_of_nonneg_left hAreal hη.le
      _ < (ε / (2 * (C₁ + 1))) * (2 * (C₁ + 1)) := hstrict
      _ = ε := by field_simp
  rw [Real.dist_eq]
  calc |nodeInf_potential μ F s - nodeInf_potential μ F t|
      ≤ ∫ x, A.indicator (fun _ : ℝ => ε / (2 * (C₁ + 1))) x ∂μ.renewalMeasure := habs
    _ = (ε / (2 * (C₁ + 1))) * (μ.renewalMeasure A).toReal := hiconst
    _ < ε := hle

/-- The lower Lebesgue integral defining the renewal potential is finite and has the expected real
value. -/
private lemma nodeInf_potential_lintegral_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {F : ℝ → ℝ} (hcont : Continuous F) (hFnn : ∀ x, 0 ≤ F x)
    {C R : ℝ} (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (F (x - t)) ∂μ.renewalMeasure =
      ENNReal.ofReal (nodeInf_potential μ F t) := by
  obtain ⟨C₁, _, hVb⟩ := nodeInf_renewalTranslate_bound μ hmean hm (R + 1)
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  have hInt := nodeInf_potential_integrable μ hcont hbound hsupp hVb t
  have hnn : 0 ≤ᵐ[μ.renewalMeasure] fun x : ℝ => F (x - t) :=
    Eventually.of_forall fun x => hFnn (x - t)
  have hIntEq := integral_eq_lintegral_of_nonneg_ae hnn
    (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hfin : ∫⁻ x, ENNReal.ofReal (F (x - t)) ∂μ.renewalMeasure ≠ ∞ :=
    (Integrable.lintegral_lt_top hInt).ne
  calc
    ∫⁻ x, ENNReal.ofReal (F (x - t)) ∂μ.renewalMeasure
        = ENNReal.ofReal ((∫⁻ x, ENNReal.ofReal (F (x - t)) ∂μ.renewalMeasure).toReal) :=
          (ENNReal.ofReal_toReal hfin).symm
    _ = ENNReal.ofReal (nodeInf_potential μ F t) := by
          rw [nodeInf_potential, ← hIntEq]

/-- The renewal equation for the potential of a compactly supported test function. -/
private lemma nodeInf_potential_renewal_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {F : ℝ → ℝ} (hcont : Continuous F) (hcomp : HasCompactSupport F)
    (hFnn : ∀ x, 0 ≤ F x) {C R : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0) (hR : 0 ≤ R)
    {t : ℝ} (ht : R < t) :
    nodeInf_potential μ F t = ∫ y, nodeInf_potential μ F (t - y) ∂μ := by
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  let f : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (F (z - t))
  have hfmeas : Measurable f :=
    ENNReal.measurable_ofReal.comp (hcont.comp (continuous_id.sub continuous_const)).measurable
  have hlin : ∀ s : ℝ,
      ∫⁻ x, ENNReal.ofReal (F (x - s)) ∂μ.renewalMeasure =
        ENNReal.ofReal (nodeInf_potential μ F s) := fun s =>
    nodeInf_potential_lintegral_eq μ hmean hm hcont hFnn hbound hsupp s
  have hstep1 : ∫⁻ z, f z ∂μ.renewalMeasure =
      ∫⁻ z, f z ∂Measure.dirac 0 + ∫⁻ z, f z ∂(μ.conv μ.renewalMeasure) := by
    conv_lhs => rw [renewalMeasure_eq_dirac_add_conv μ]
    rw [lintegral_add_measure]
  have hstep2 : ∫⁻ z, f z ∂(μ.conv μ.renewalMeasure) =
      ∫⁻ y, ENNReal.ofReal (nodeInf_potential μ F (t - y)) ∂μ := by
    rw [Measure.lintegral_conv hfmeas]
    refine lintegral_congr fun y => ?_
    calc ∫⁻ x, f (y + x) ∂μ.renewalMeasure
        = ∫⁻ x, ENNReal.ofReal (F (x - (t - y))) ∂μ.renewalMeasure := by
          refine lintegral_congr fun x => ?_
          dsimp [f]
          congr 2
          ring
      _ = ENNReal.ofReal (nodeInf_potential μ F (t - y)) := hlin (t - y)
  have hdirac : ∫⁻ z, f z ∂Measure.dirac 0 = ENNReal.ofReal (F (-t)) := by
    simp [f]
  have hFneg : F (-t) = 0 := by
    apply hsupp
    rw [abs_neg, abs_of_nonneg (le_trans hR ht.le)]
    exact ht
  have hlin_eq : ∫⁻ z, f z ∂μ.renewalMeasure =
      ∫⁻ y, ENNReal.ofReal (nodeInf_potential μ F (t - y)) ∂μ := by
    calc ∫⁻ z, f z ∂μ.renewalMeasure
        = ∫⁻ z, f z ∂Measure.dirac 0 + ∫⁻ z, f z ∂(μ.conv μ.renewalMeasure) := hstep1
      _ = ENNReal.ofReal (F (-t)) +
            ∫⁻ y, ENNReal.ofReal (nodeInf_potential μ F (t - y)) ∂μ := by
          rw [hdirac, hstep2]
      _ = ∫⁻ y, ENNReal.ofReal (nodeInf_potential μ F (t - y)) ∂μ := by
          rw [hFneg, ENNReal.ofReal_zero, zero_add]
  have hboundPot := nodeInf_potential_bound μ hmean hm hcont hFnn hC hbound hsupp
  obtain ⟨B, hB, hBpot⟩ := hboundPot
  have huc := nodeInf_potential_uniformContinuous μ hmean hm hcont hcomp hbound hsupp
  have hcontPot : Continuous (nodeInf_potential μ F) := huc.continuous
  have hpotMeas : AEMeasurable (fun y : ℝ => nodeInf_potential μ F (t - y)) μ :=
    (hcontPot.comp (continuous_const.sub continuous_id)).aemeasurable
  have hpotInt : Integrable (fun y : ℝ => nodeInf_potential μ F (t - y)) μ := by
    refine Integrable.of_bound hpotMeas.aestronglyMeasurable B ?_
    refine Eventually.of_forall fun y => ?_
    have h0 := (hBpot (t - y)).1
    have h1 := (hBpot (t - y)).2
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hnnPot : 0 ≤ᵐ[μ] fun y : ℝ => nodeInf_potential μ F (t - y) :=
    Eventually.of_forall fun y => (hBpot (t - y)).1
  have htoReal := congrArg ENNReal.toReal hlin_eq
  rw [hlin t] at htoReal
  have hleft : (ENNReal.ofReal (nodeInf_potential μ F t)).toReal = nodeInf_potential μ F t :=
    ENNReal.toReal_ofReal (hBpot t).1
  have hright : (∫⁻ y, ENNReal.ofReal (nodeInf_potential μ F (t - y)) ∂μ).toReal =
      ∫ y, nodeInf_potential μ F (t - y) ∂μ := by
    have hEq := integral_eq_lintegral_of_nonneg_ae hnnPot
      ((hcontPot.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    rw [← hEq]
  rw [hleft, hright] at htoReal
  exact htoReal

/-- An infinite positive part forces a positive element in the additive submonoid generated by the
support. -/
private lemma nodeInf_exists_pos_mem_closure_support (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (htop : ∫⁻ x, ENNReal.ofReal x ∂μ = ∞) :
    ∃ a ∈ AddSubmonoid.closure (μ.support : Set ℝ), 0 < a := by
  have hIoi : 0 < μ (Set.Ioi 0) := by
    by_contra hle
    push Not at hle
    have h0 : μ (Set.Ioi 0) = 0 := le_antisymm hle (zero_le)
    have hae : ∀ᵐ x ∂μ, x ≤ 0 := by
      rw [MeasureTheory.ae_iff]
      have hset : {x : ℝ | ¬ x ≤ 0} = Set.Ioi 0 := by ext x; simp
      rw [hset]
      exact h0
    have hzero : ∫⁻ x, ENNReal.ofReal x ∂μ = 0 := by
      refine (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.aemeasurable)).mpr ?_
      filter_upwards [hae] with x hx
      exact ENNReal.ofReal_of_nonpos hx
    rw [hzero] at htop
    simp at htop
  exact exists_pos_mem_closure_support hIoi

/-- A limit value of the renewal potential at a diverging sequence is preserved under subtracting
any element of the additive submonoid generated by the support. -/
private lemma nodeInf_submonoid_mem_of_limsup
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤)
    {F : ℝ → ℝ} (hcont : Continuous F) (hcomp : HasCompactSupport F) (hFnn : ∀ x, 0 ≤ F x)
    {C R : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, |F x| ≤ C) (hsupp : ∀ x, R < |x| → F x = 0)
    (hR : 0 ≤ R) {t : ℕ → ℝ} {c : ℝ}
    (ht_top : Tendsto t atTop atTop)
    (ht_lim : Tendsto (fun n => nodeInf_potential μ F (t n)) atTop (𝓝 c))
    (hc_eq : limsup (nodeInf_potential μ F) atTop = c) :
    ∀ s ∈ AddSubmonoid.closure (μ.support : Set ℝ),
      Tendsto (fun n => nodeInf_potential μ F (t n - s)) atTop (𝓝 c) := by
  let u := nodeInf_potential μ F
  obtain ⟨B, hB, hBpot⟩ := nodeInf_potential_bound μ hmean hm hcont hFnn hC hbound hsupp
  have hjump : ∀ (s : ℕ → ℝ), Tendsto s atTop atTop → ∀ w : ℝ,
      limsup (fun n => u (s n - w)) atTop ≤ c := by
    intro s hs w
    have hs_top : Tendsto (fun n => s n - w) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-w) hs
      simpa [sub_eq_add_neg] using h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun a => (hBpot a).2)
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
      isCoboundedUnder_le_of_le atTop fun a => (hBpot a).1
    have hev : ∀ᶠ a in atTop, u a ≤ c + ε :=
      (limsup_le_iff' (f := atTop) (u := u) (x := c) hcobdd hbdd).1 (by rw [hc_eq]) (c + ε)
        (by linarith)
    have hcov : ∀ᶠ n in atTop, u (s n - w) ≤ c + ε := hs_top.eventually hev
    have hcobdd_s : IsCoboundedUnder (· ≤ ·) atTop (fun n => u (s n - w)) :=
      isCoboundedUnder_le_of_le atTop fun n => (hBpot (s n - w)).1
    exact limsup_le_of_le hcobdd_s hcov
  have huc := nodeInf_potential_uniformContinuous μ hmean hm hcont hcomp hbound hsupp
  have hcont_u : Continuous u := huc.continuous
  have hren : ∀ s : ℝ, R < s → u s = ∫ w, u (s - w) ∂μ := fun s hs =>
    nodeInf_potential_renewal_eq μ hmean hm hcont hcomp hFnn hC hbound hsupp hR hs
  let D : Set ℝ := {y | Tendsto (fun n => u (t n - y)) atTop (𝓝 c)}
  have hD0 : (0 : ℝ) ∈ D := by
    show Tendsto (fun n => u (t n - 0)) atTop (𝓝 c)
    simpa using ht_lim
  have hDadd : ∀ y ∈ D, ∀ z ∈ μ.support, y + z ∈ D := by
    intro y hy z hz
    have hAs : Tendsto (fun n => u (t n - y)) atTop (𝓝 c) := hy
    have hs_top : Tendsto (fun n => t n - y) atTop atTop := by
      have h := tendsto_atTop_add_const_right atTop (-y) ht_top
      simpa [sub_eq_add_neg] using h
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      set δ : ℝ := (c - a) / 6 with hδdef
      have hδ : 0 < δ := by dsimp [δ]; linarith
      by_contra hnot
      rw [Filter.not_eventually] at hnot
      have hfreq : ∃ᶠ n in atTop, u (t n - (y + z)) ≤ c - 3 * δ := by
        refine hnot.mono fun n hn => ?_
        have hle : u (t n - (y + z)) ≤ a := le_of_not_gt hn
        dsimp [δ] at *
        linarith
      obtain ⟨idx, hidx_top, hidx_le⟩ :=
        Filter.subseq_forall_of_frequently (x := id)
          (p := fun n : ℕ => u (t n - (y + z)) ≤ c - 3 * δ) tendsto_id hfreq
      let s' : ℕ → ℝ := fun k => t (idx k) - y
      have hs'_top : Tendsto s' atTop atTop := by
        have h := tendsto_atTop_add_const_right atTop (-y) (ht_top.comp hidx_top)
        simpa [s', sub_eq_add_neg] using h
      have hAs' : Tendsto (fun k => u (s' k)) atTop (𝓝 c) := by
        simpa [s', Function.comp_def] using hAs.comp hidx_top
      have hAs'z : ∀ k, u (s' k - z) ≤ c - 3 * δ := fun k => by
        have hk := hidx_le k
        have hEq : s' k - z = t (idx k) - (y + z) := by dsimp [s']; ring
        rwa [hEq]
      have huc_metric := Metric.uniformContinuous_iff.mp huc
      obtain ⟨r₀, hr₀, hr₀uc⟩ := huc_metric δ hδ
      let Bset : Set ℝ := Metric.ball z (min r₀ 1)
      have hr : 0 < min r₀ 1 := lt_min hr₀ zero_lt_one
      have hBmeas : MeasurableSet Bset := Metric.isOpen_ball.measurableSet
      have hμBpos : 0 < μ Bset :=
        (Measure.mem_support_iff_forall z).1 hz Bset
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      have hμBreal : 0 < (μ Bset).toReal :=
        ENNReal.toReal_pos hμBpos.ne' (measure_ne_top μ Bset)
      let cB : ℝ := 2 * δ * (μ Bset).toReal
      have hcB : 0 < cB := by dsimp [cB]; positivity
      let φ : ℕ → ℝ → ℝ := fun k w => max (u (s' k - w) - c) 0
      let ψ : ℕ → ℝ → ℝ := fun k w => max (c - u (s' k - w)) 0
      have hAcomp : ∀ k, Measurable (fun w : ℝ => u (s' k - w)) := fun k =>
        hcont_u.measurable.comp (measurable_const.sub measurable_id)
      have hφmeas : ∀ k, Measurable (φ k) := fun k =>
        ((hAcomp k).sub measurable_const).max measurable_const
      have hψmeas : ∀ k, Measurable (ψ k) := fun k =>
        (measurable_const.sub (hAcomp k)).max measurable_const
      have hφnn : ∀ k w, 0 ≤ φ k w := fun k w => le_max_right _ _
      have hψnn : ∀ k w, 0 ≤ ψ k w := fun k w => le_max_right _ _
      let M : ℝ := B + |c|
      have hMnn : 0 ≤ M := by dsimp [M]; positivity
      have hφle : ∀ k w, φ k w ≤ M := by
        intro k w
        refine max_le ?_ hMnn
        have h1 := (hBpot (s' k - w)).2
        have h2 : -c ≤ |c| := neg_le_abs c
        dsimp [M]
        linarith
      have hψle : ∀ k w, ψ k w ≤ M := by
        intro k w
        refine max_le ?_ hMnn
        have h1 := (hBpot (s' k - w)).1
        have h2 : c ≤ |c| := le_abs_self c
        dsimp [M]
        linarith
      have hφint : ∀ k, Integrable (φ k) μ := fun k =>
        Integrable.of_bound (hφmeas k).aestronglyMeasurable M (by
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hφnn k w)]
          exact hφle k w)
      have hψint : ∀ k, Integrable (ψ k) μ := fun k =>
        Integrable.of_bound (hψmeas k).aestronglyMeasurable M (by
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (hψnn k w)]
          exact hψle k w)
      have hψ_lower : ∀ k, cB ≤ ∫ w, ψ k w ∂μ := fun k => by
        have hint_ind : Integrable (Bset.indicator fun _ : ℝ => 2 * δ) μ :=
          (integrable_const (2 * δ)).indicator hBmeas
        have hle_ae : (Bset.indicator fun _ : ℝ => 2 * δ) ≤ᵐ[μ] ψ k := by
          filter_upwards with w
          by_cases hw : w ∈ Bset
          · rw [Set.indicator_of_mem hw]
            have hwdist : dist w z < min r₀ 1 := hw
            have hw0 : dist w z < r₀ := lt_of_lt_of_le hwdist (min_le_left _ _)
            have hdist_s : dist (s' k - w) (s' k - z) < r₀ := by
              have heq : dist (s' k - w) (s' k - z) = dist w z := by
                rw [Real.dist_eq, Real.dist_eq]
                have hsub : (s' k - w) - (s' k - z) = z - w := by ring
                rw [hsub, abs_sub_comm]
              rwa [heq]
            have hd := hr₀uc hdist_s
            have hd' : |u (s' k - w) - u (s' k - z)| < δ := by
              rw [Real.dist_eq] at hd
              simpa [u] using hd
            have hle_z := hAs'z k
            have hlt : u (s' k - w) < c - 2 * δ := by
              have := (abs_lt.mp hd').2
              linarith
            have hcu : 2 * δ ≤ c - u (s' k - w) := by linarith
            dsimp [ψ]
            exact le_trans hcu (le_max_left _ _)
          · rw [Set.indicator_of_notMem hw]
            exact hψnn k w
        have hmono := integral_mono_ae hint_ind (hψint k) hle_ae
        have hind_val : ∫ w, (Bset.indicator fun _ : ℝ => 2 * δ) w ∂μ = cB := by
          rw [integral_indicator_const (2 * δ) hBmeas]
          simp [Measure.real, cB]
          ring
        rwa [hind_val] at hmono
      have hlimφ_le0 : ∀ w : ℝ, limsup (fun k => φ k w) atTop ≤ 0 := by
        intro w
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have hlim : limsup (fun k => u (s' k - w)) atTop ≤ c := hjump s' hs'_top w
        have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun k => u (s' k - w)) :=
          isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => (hBpot _).2)
        have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun k => u (s' k - w)) :=
          isCoboundedUnder_le_of_le atTop fun k => (hBpot _).1
        have hev : ∀ᶠ k in atTop, u (s' k - w) ≤ c + ε :=
          (limsup_le_iff' hcobdd hbdd).1 hlim (c + ε) (by linarith)
        have hevφ : ∀ᶠ k in atTop, φ k w ≤ ε := hev.mono fun k hk => by
          dsimp [φ]
          exact max_le (by linarith) hε.le
        have hcobddφ : IsCoboundedUnder (· ≤ ·) atTop (fun k => φ k w) :=
          isCoboundedUnder_le_of_le atTop fun k => le_max_right _ _
        calc limsup (fun k => φ k w) atTop ≤ ε := limsup_le_of_le hcobddφ hevφ
          _ = 0 + ε := by ring
      have hlimφ_eq0 : ∀ w : ℝ, limsup (fun k => φ k w) atTop = 0 := fun w =>
        le_antisymm (hlimφ_le0 w)
          (le_limsup_of_frequently_le (Frequently.of_forall fun k => hφnn k w)
            (isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => hφle k w)))
      have hlim_int_φ : limsup (fun k => ∫ w, φ k w ∂μ) atTop ≤ 0 := by
        have hzero : ∫ w, limsup (fun k => φ k w) atTop ∂μ = 0 := by
          have hEq := integral_congr_ae (μ := μ)
            (f := fun w : ℝ => limsup (fun k => φ k w) atTop)
            (g := fun _ : ℝ => (0 : ℝ))
            (Eventually.of_forall fun w => hlimφ_eq0 w)
          simpa using hEq
        simpa [hzero] using
          limsup_integral_le_integral_limsup (ν := μ) (g := φ) (B := M) hφmeas hφnn hφle
      have hφ_int_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k => ∫ w, φ k w ∂μ) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => by
          calc ∫ w, φ k w ∂μ ≤ ∫ _w : ℝ, M ∂μ :=
                integral_mono (hφint k) (integrable_const M) fun w => hφle k w
            _ = M := by simp)
      have hφ_lt : ∀ᶠ k in atTop, (∫ w, φ k w ∂μ) < cB / 2 :=
        eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim_int_φ (by linarith [half_pos hcB]))
          hφ_int_bdd
      have hclose : ∀ᶠ k in atTop, |u (s' k) - c| < cB / 2 := by
        have hdiff : Tendsto (fun k => u (s' k) - c) atTop (𝓝 0) := by
          simpa using hAs'.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c))
        have h := (Metric.tendsto_nhds.mp hdiff) (cB / 2) (half_pos hcB)
        filter_upwards [h] with k hk
        simpa [Real.dist_eq, sub_zero] using hk
      have hR_ev : ∀ᶠ k in atTop, R < s' k :=
        hs'_top.eventually (eventually_gt_atTop R)
      have hall : ∀ᶠ k in atTop,
          (∫ w, φ k w ∂μ) < cB / 2 ∧ |u (s' k) - c| < cB / 2 ∧ R < s' k := by
        filter_upwards [hφ_lt, hclose, hR_ev] with k h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨k, hkφ, hkclose, hkR⟩ := hall.exists
      have hren_k := hren (s' k) hkR
      have hint_u : Integrable (fun w : ℝ => u (s' k - w)) μ := by
        refine Integrable.of_bound
          ((hcont_u.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) B ?_
        refine Eventually.of_forall fun w => ?_
        have h0 := (hBpot (s' k - w)).1
        have h1 := (hBpot (s' k - w)).2
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact h1
      have hsplit : u (s' k) - c = (∫ w, φ k w ∂μ) - ∫ w, ψ k w ∂μ := by
        calc u (s' k) - c = ∫ w, (u (s' k - w) - c) ∂μ := by
              rw [hren_k, integral_sub hint_u (integrable_const c)]
              simp
          _ = ∫ w, (φ k w - ψ k w) ∂μ := by
              refine integral_congr_ae (Eventually.of_forall fun w => ?_)
              dsimp [φ, ψ]
              rcases le_total c (u (s' k - w)) with h | h
              · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
                ring
              · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
                ring
          _ = (∫ w, φ k w ∂μ) - ∫ w, ψ k w ∂μ :=
              integral_sub (hφint k) (hψint k)
      have hneg : -(u (s' k) - c) < cB / 2 := by
        have := (abs_lt.mp hkclose).1
        linarith
      have hψlt : ∫ w, ψ k w ∂μ < cB := by
        linarith [hsplit, hkφ, hneg]
      exact not_lt_of_ge (hψ_lower k) hψlt
    · intro b hb
      have hup := hjump (fun n => t n - y) hs_top z
      have hup' : limsup (fun n => u (t n - (y + z))) atTop ≤ c := by
        have hfun : (fun n => u (t n - (y + z))) = fun n => u (t n - y - z) := by
          funext n
          apply congrArg u
          ring
        rwa [hfun]
      have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n => u (t n - (y + z))) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hBpot _).2)
      have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n => u (t n - (y + z))) :=
        isCoboundedUnder_le_of_le atTop fun n => (hBpot _).1
      have hev := (limsup_le_iff' hcobdd hbdd).1 hup' ((c + b) / 2) (by linarith)
      filter_upwards [hev] with n hn
      linarith
  have hSigD : ∀ s ∈ AddSubmonoid.closure (μ.support : Set ℝ), s ∈ D := by
    intro s hs
    refine AddSubmonoid.closure_induction_left (motive := fun s _ => s ∈ D) hD0 ?_ hs
    intro x hx y _ hyD
    simpa [add_comm] using hDadd y hyD x hx
  intro s hs
  exact hSigD s hs

/-- The probability of an upward crossing of the level `t` at step `n`, in terms of the law at
time `n` and the step law. -/
private lemma nodeInf_up_transition_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {S : ℕ → Ω → ℝ} (hS : IsRandomWalk S P)
    (hstep : HasLaw (fun ω => S 1 ω - S 0 ω) μ P) (hSm : ∀ n, Measurable (S n))
    (n : ℕ) (t : ℝ) :
    P {ω | S n ω ≤ t ∧ t < S (n + 1) ω} =
      ∫⁻ x in Set.Iic t, μ (Set.Ioi (t - x)) ∂(P.map (S n)) := by
  have hμprob : IsProbabilityMeasure μ := by
    rw [← hstep.map_eq]
    infer_instance
  have : SFinite μ := inferInstance
  have hind : IndepFun (S n) (fun ω => S (n + 1) ω - S n ω) P :=
    (Kallenberg.Internal.RandomWalk.indepFun_past_future hS n 1).comp
      (φ := fun x : Fin (n + 1) → ℝ => x (Fin.last n))
      (ψ := fun y : Fin (1 + 1) → ℝ => y (Fin.last 1))
      (measurable_pi_apply _) (measurable_pi_apply _)
  let D : Ω → ℝ := fun ω => S (n + 1) ω - S n ω
  have hDm : Measurable D := (hSm (n + 1)).sub (hSm n)
  have hstep0 : P.map (fun ω => S 1 ω - S 0 ω) = μ := hstep.map_eq
  have hmapS1 : P.map (fun ω => S 1 ω) = μ := by
    have hfun : (fun ω => S 1 ω) =ᵐ[P] fun ω => S 1 ω - S 0 ω := by
      filter_upwards [hS.zero_ae] with ω h
      simp [h]
    rw [Measure.map_congr hfun, hstep0]
  have hDlaw : P.map D = μ := by
    rw [show P.map D = P.map (fun ω => S (n + 1) ω - S n ω) from rfl,
      (Kallenberg.Internal.RandomWalk.identDistrib_step_one hS n).map_eq]
    exact hmapS1
  have hpair : P.map (fun ω => (S n ω, D ω)) = (P.map (S n)).prod μ := by
    rw [← hDlaw]
    exact hind.map_prod_eq_prod_map_map (hSm n).aemeasurable hDm.aemeasurable
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ t ∧ t < p.1 + p.2}
  have hAmeas : MeasurableSet A := by
    change MeasurableSet {p : ℝ × ℝ | p.1 ≤ t ∧ t < p.1 + p.2}
    measurability
  have hset : {ω | S n ω ≤ t ∧ t < S (n + 1) ω} =
      (fun ω => (S n ω, D ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, D]
    constructor <;> intro h
    · exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨h.1, by linarith [h.2]⟩
  rw [hset, ← Measure.map_apply_of_aemeasurable
    ((hSm n).aemeasurable.prodMk hDm.aemeasurable) hAmeas, hpair,
    Measure.prod_apply hAmeas]
  have hpre : ∀ x : ℝ, μ (Prod.mk x ⁻¹' A) =
      (Set.Iic t).indicator (fun x : ℝ => μ (Set.Ioi (t - x))) x := by
    intro x
    by_cases hx : x ≤ t
    · rw [Set.indicator_of_mem (s := Set.Iic t) hx]
      have hEq : Prod.mk x ⁻¹' A = Set.Ioi (t - x) := by
        ext y
        constructor
        · rintro ⟨_, h2⟩
          exact (show t - x < y by linarith)
        · intro h
          have hy : t - x < y := h
          refine ⟨hx, ?_⟩
          change t < x + y
          linarith
      rw [hEq]
    · rw [Set.indicator_of_notMem (s := Set.Iic t) hx]
      have hempty : Prod.mk x ⁻¹' A = ∅ := by
        ext y
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx h.1
      rw [hempty, measure_empty]
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂(P.map (S n))
      = ∫⁻ x, (Set.Iic t).indicator (fun x : ℝ => μ (Set.Ioi (t - x))) x
          ∂(P.map (S n)) := lintegral_congr hpre
    _ = ∫⁻ x in Set.Iic t, μ (Set.Ioi (t - x)) ∂(P.map (S n)) :=
          lintegral_indicator measurableSet_Iic _

/-- The probability of a downward crossing of the level `t` at step `n`, in terms of the law at
time `n` and the step law. -/
private lemma nodeInf_down_transition_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} {S : ℕ → Ω → ℝ} (hS : IsRandomWalk S P)
    (hstep : HasLaw (fun ω => S 1 ω - S 0 ω) μ P) (hSm : ∀ n, Measurable (S n))
    (n : ℕ) (t : ℝ) :
    P {ω | S (n + 1) ω ≤ t ∧ t < S n ω} =
      ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂(P.map (S n)) := by
  have hμprob : IsProbabilityMeasure μ := by
    rw [← hstep.map_eq]
    infer_instance
  have : SFinite μ := inferInstance
  have hind : IndepFun (S n) (fun ω => S (n + 1) ω - S n ω) P :=
    (Kallenberg.Internal.RandomWalk.indepFun_past_future hS n 1).comp
      (φ := fun x : Fin (n + 1) → ℝ => x (Fin.last n))
      (ψ := fun y : Fin (1 + 1) → ℝ => y (Fin.last 1))
      (measurable_pi_apply _) (measurable_pi_apply _)
  let D : Ω → ℝ := fun ω => S (n + 1) ω - S n ω
  have hDm : Measurable D := (hSm (n + 1)).sub (hSm n)
  have hstep0 : P.map (fun ω => S 1 ω - S 0 ω) = μ := hstep.map_eq
  have hmapS1 : P.map (fun ω => S 1 ω) = μ := by
    have hfun : (fun ω => S 1 ω) =ᵐ[P] fun ω => S 1 ω - S 0 ω := by
      filter_upwards [hS.zero_ae] with ω h
      simp [h]
    rw [Measure.map_congr hfun, hstep0]
  have hDlaw : P.map D = μ := by
    rw [show P.map D = P.map (fun ω => S (n + 1) ω - S n ω) from rfl,
      (Kallenberg.Internal.RandomWalk.identDistrib_step_one hS n).map_eq]
    exact hmapS1
  have hpair : P.map (fun ω => (S n ω, D ω)) = (P.map (S n)).prod μ := by
    rw [← hDlaw]
    exact hind.map_prod_eq_prod_map_map (hSm n).aemeasurable hDm.aemeasurable
  let A : Set (ℝ × ℝ) := {p | p.1 + p.2 ≤ t ∧ t < p.1}
  have hAmeas : MeasurableSet A := by
    change MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ t ∧ t < p.1}
    measurability
  have hset : {ω | S (n + 1) ω ≤ t ∧ t < S n ω} =
      (fun ω => (S n ω, D ω)) ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, D]
    constructor <;> intro h
    · exact ⟨by linarith [h.1], h.2⟩
    · exact ⟨by linarith [h.1], h.2⟩
  rw [hset, ← Measure.map_apply_of_aemeasurable
    ((hSm n).aemeasurable.prodMk hDm.aemeasurable) hAmeas, hpair,
    Measure.prod_apply hAmeas]
  have hpre : ∀ x : ℝ, μ (Prod.mk x ⁻¹' A) =
      (Set.Ioi t).indicator (fun x : ℝ => μ (Set.Iic (t - x))) x := by
    intro x
    by_cases hx : t < x
    · rw [Set.indicator_of_mem (s := Set.Ioi t) hx]
      have hEq : Prod.mk x ⁻¹' A = Set.Iic (t - x) := by
        ext y
        constructor
        · rintro ⟨h1, _⟩
          exact (show y ≤ t - x by linarith)
        · intro h
          have hy : y ≤ t - x := h
          refine ⟨?_, hx⟩
          change x + y ≤ t
          linarith
      rw [hEq]
    · rw [Set.indicator_of_notMem (s := Set.Ioi t) hx]
      have hempty : Prod.mk x ⁻¹' A = ∅ := by
        ext y
        simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx h.2
      rw [hempty, measure_empty]
  calc ∫⁻ x, μ (Prod.mk x ⁻¹' A) ∂(P.map (S n))
      = ∫⁻ x, (Set.Ioi t).indicator (fun x : ℝ => μ (Set.Iic (t - x))) x
          ∂(P.map (S n)) := lintegral_congr hpre
    _ = ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂(P.map (S n)) :=
          lintegral_indicator measurableSet_Ioi _

/-- Pathwise crossing-count inequality for a real sequence and a level `t`. -/
private lemma nodeInf_crossing_pathwise_real (x : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
        (if x j ≤ t ∧ t < x (j + 1) then (1 : ℝ) else 0)) ≤
      1 + ∑ j ∈ Finset.range N,
        (if x (j + 1) ≤ t ∧ t < x j then (1 : ℝ) else 0) := by
  let A : ℕ → ℝ := fun j => if x j ≤ t then 1 else 0
  have hterm : ∀ j : ℕ,
      (if x j ≤ t ∧ t < x (j + 1) then (1 : ℝ) else 0) -
          (if x (j + 1) ≤ t ∧ t < x j then (1 : ℝ) else 0) =
        A j - A (j + 1) := by
    intro j
    by_cases h1 : x j ≤ t <;> by_cases h2 : x (j + 1) ≤ t
    · have h1' : ¬ t < x j := not_lt.mpr h1
      have h2' : ¬ t < x (j + 1) := not_lt.mpr h2
      simp [A, h1, h2, h1', h2']
    · have h1' : ¬ t < x j := not_lt.mpr h1
      have h2' : t < x (j + 1) := lt_of_not_ge h2
      simp [A, h1, h2, h1', h2']
    · have h1' : t < x j := lt_of_not_ge h1
      have h2' : ¬ t < x (j + 1) := not_lt.mpr h2
      simp [A, h1, h2, h1', h2']
    · have h1' : t < x j := lt_of_not_ge h1
      have h2' : t < x (j + 1) := lt_of_not_ge h2
      simp [A, h1, h2, h1', h2']
  have hsum : (∑ j ∈ Finset.range N,
        (if x j ≤ t ∧ t < x (j + 1) then (1 : ℝ) else 0)) -
      ∑ j ∈ Finset.range N,
        (if x (j + 1) ≤ t ∧ t < x j then (1 : ℝ) else 0) = A 0 - A N := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j ∈ Finset.range N,
          ((if x j ≤ t ∧ t < x (j + 1) then (1 : ℝ) else 0) -
            (if x (j + 1) ≤ t ∧ t < x j then (1 : ℝ) else 0))
        = ∑ j ∈ Finset.range N, (A j - A (j + 1)) :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ = A 0 - A N := Finset.sum_range_sub' A N
  have hA0 : A 0 ≤ 1 := by dsimp [A]; split_ifs <;> norm_num
  have hAN : 0 ≤ A N := by dsimp [A]; split_ifs <;> norm_num
  linarith

/-- Pathwise crossing-count inequality in natural numbers. -/
private lemma nodeInf_crossing_pathwise_nat (x : ℕ → ℝ) (t : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N, if x j ≤ t ∧ t < x (j + 1) then 1 else 0) ≤
      1 + ∑ j ∈ Finset.range N, if x (j + 1) ≤ t ∧ t < x j then 1 else 0 := by
  let up : ℕ := ∑ j ∈ Finset.range N, if x j ≤ t ∧ t < x (j + 1) then 1 else 0
  let down : ℕ := ∑ j ∈ Finset.range N, if x (j + 1) ≤ t ∧ t < x j then 1 else 0
  have hreal := nodeInf_crossing_pathwise_real x t N
  have hcast_up : (up : ℝ) = ∑ j ∈ Finset.range N,
      (if x j ≤ t ∧ t < x (j + 1) then (1 : ℝ) else 0) := by
    dsimp [up]
    push_cast
    rfl
  have hcast_down : (down : ℝ) = ∑ j ∈ Finset.range N,
      (if x (j + 1) ≤ t ∧ t < x j then (1 : ℝ) else 0) := by
    dsimp [down]
    push_cast
    rfl
  rw [← hcast_up, ← hcast_down] at hreal
  have hreal' : (up : ℝ) ≤ 1 + down := by simpa using hreal
  have : up ≤ 1 + down := by exact_mod_cast hreal'
  simpa [up, down] using this

/-- The sum of the tails `μ (-∞, -j]` is controlled by the negative first moment. -/
private lemma nodeInf_tsum_measure_Iic_le (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑' j : ℕ, μ (Set.Iic (-(j : ℝ)))) ≤
      1 + ∫⁻ x, ENNReal.ofReal (-x) ∂μ := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun j x => (Set.Iic (-(j : ℝ))).indicator (fun _ => 1) x
  have hf_meas : ∀ j, Measurable (f j) := fun j =>
    measurable_const.indicator measurableSet_Iic
  have hsum_rewrite : (∑' j : ℕ, μ (Set.Iic (-(j : ℝ)))) =
      ∫⁻ x, ∑' j : ℕ, f j x ∂μ := by
    rw [lintegral_tsum (fun j => (hf_meas j).aemeasurable)]
    refine tsum_congr fun j => ?_
    dsimp [f]
    exact (lintegral_indicator_one measurableSet_Iic).symm
  rw [hsum_rewrite]
  have hR : (1 : ℝ≥0∞) + ∫⁻ x, ENNReal.ofReal (-x) ∂μ =
      ∫⁻ x, (1 + ENNReal.ofReal (-x)) ∂μ := by
    have h1 : (1 : ℝ≥0∞) = ∫⁻ _x : ℝ, (1 : ℝ≥0∞) ∂μ := by simp
    calc (1 : ℝ≥0∞) + ∫⁻ x, ENNReal.ofReal (-x) ∂μ
        = (∫⁻ _x : ℝ, (1 : ℝ≥0∞) ∂μ) + ∫⁻ x, ENNReal.ofReal (-x) ∂μ := by
          conv_lhs => rw [h1]
      _ = ∫⁻ x, (1 + ENNReal.ofReal (-x)) ∂μ :=
          (lintegral_add_left measurable_const _).symm
  rw [hR]
  refine lintegral_mono fun x => ?_
  by_cases hx : 0 < x
  · have hzero : ∀ j : ℕ, f j x = 0 := by
      intro j
      have hxle : ¬ x ≤ -(j : ℝ) := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have : -(j : ℝ) ≤ 0 := by linarith
        linarith
      have hmem : x ∉ Set.Iic (-(j : ℝ)) := by simpa using hxle
      exact Set.indicator_of_notMem hmem _
    simp [hzero]
  · push Not at hx
    let n : ℕ := ⌊-x⌋₊
    have hnx : (n : ℝ) ≤ -x := Nat.floor_le (by linarith)
    have hfin : ∀ j : ℕ, j ∉ Finset.range (n + 1) → f j x = 0 := by
      intro j hj
      have hjn : n + 1 ≤ j := by simpa [Finset.mem_range, not_lt] using hj
      have hgt : -x < (j : ℝ) := by
        have h1 : (n : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjn
        have h2 : -x < (n : ℝ) + 1 := Nat.lt_floor_add_one (-x)
        linarith
      have hnot : ¬ x ≤ -(j : ℝ) := by linarith
      have hmem : x ∉ Set.Iic (-(j : ℝ)) := by simpa using hnot
      exact Set.indicator_of_notMem hmem _
    have htsum : (∑' j : ℕ, f j x) = ∑ j ∈ Finset.range (n + 1), f j x :=
      tsum_eq_sum hfin
    have hfx_one : ∀ j ∈ Finset.range (n + 1), f j x = 1 := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
      have hmem : x ≤ -(j : ℝ) := by linarith
      exact Set.indicator_of_mem hmem 1
    rw [htsum, Finset.sum_congr rfl hfx_one]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hle : ((n : ℝ) + 1) ≤ 1 + (-x) := by linarith
    calc ((n + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal ((n : ℝ) + 1) := by
          push_cast
          rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (1 + (-x)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 + ENNReal.ofReal (-x) := by
          rw [ENNReal.ofReal_add zero_le_one (by linarith)]
          simp

/-- Uniform bound for the expected number of downward crossings of a level. -/
private lemma nodeInf_down_integral_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {C : ℝ} (hV : ∀ s : ℝ,
      μ.renewalMeasure ((fun y : ℝ => y + s) '' Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal C)
    (t : ℝ) :
    ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂μ.renewalMeasure ≤
      ENNReal.ofReal C * (∑' j : ℕ, μ (Set.Iic (-(j : ℝ)))) := by
  let g : ℝ → ℝ≥0∞ := fun x => μ (Set.Iic (t - x))
  let h : ℝ → ℝ≥0∞ := fun x =>
    ∑' j : ℕ, (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)).indicator
      (fun _ => μ (Set.Iic (-(j : ℝ)))) x
  have hterm_meas : ∀ j : ℕ, Measurable fun x : ℝ =>
      (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)).indicator
        (fun _ => μ (Set.Iic (-(j : ℝ)))) x := fun j =>
    measurable_const.indicator measurableSet_Ico
  have hpoint : ∀ x ∈ Set.Ioi t, g x ≤ h x := by
    intro x hx
    have hxpos : 0 ≤ x - t := sub_nonneg.mpr hx.le
    let j : ℕ := ⌊x - t⌋₊
    have hj1 : (j : ℝ) ≤ x - t := Nat.floor_le hxpos
    have hj2 : x - t < (j : ℝ) + 1 := Nat.lt_floor_add_one (x - t)
    have hmem : x ∈ Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1) := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    have hthresh : t - x ≤ -(j : ℝ) := by linarith
    have hmono : g x ≤ μ (Set.Iic (-(j : ℝ))) := measure_mono fun y hy => by
      exact le_trans hy hthresh
    have hterm : (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)).indicator
        (fun _ => μ (Set.Iic (-(j : ℝ)))) x = μ (Set.Iic (-(j : ℝ))) :=
      Set.indicator_of_mem hmem _
    have hle_tsum : (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)).indicator
        (fun _ => μ (Set.Iic (-(j : ℝ)))) x ≤
          ∑' k : ℕ, (Set.Ico (t + (k : ℝ)) (t + (k : ℝ) + 1)).indicator
            (fun _ => μ (Set.Iic (-(k : ℝ)))) x := by
      simpa using (ENNReal.le_tsum
        (f := fun k : ℕ => (Set.Ico (t + (k : ℝ)) (t + (k : ℝ) + 1)).indicator
          (fun _ => μ (Set.Iic (-(k : ℝ))) ) x) j)
    exact le_trans hmono (le_trans (le_of_eq hterm.symm) hle_tsum)
  have hind_restrict : ∫⁻ x in Set.Ioi t, g x ∂μ.renewalMeasure ≤
      ∫⁻ x, h x ∂μ.renewalMeasure := by
    rw [← lintegral_indicator measurableSet_Ioi (f := g)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Set.Ioi t
    · rw [Set.indicator_of_mem hx]
      exact hpoint x hx
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  refine le_trans hind_restrict ?_
  have hlin_h : ∫⁻ x, h x ∂μ.renewalMeasure =
      ∑' j : ℕ, μ (Set.Iic (-(j : ℝ))) *
        μ.renewalMeasure (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)) := by
    dsimp [h]
    rw [lintegral_tsum (fun j => (hterm_meas j).aemeasurable)]
    refine tsum_congr fun j => ?_
    rw [lintegral_indicator_const measurableSet_Ico]
  rw [hlin_h]
  have hIcc_bound : ∀ j : ℕ,
      μ.renewalMeasure (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)) ≤
        ENNReal.ofReal C := by
    intro j
    have hsub : Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1) ⊆
        Set.Icc (t + (j : ℝ)) (t + (j : ℝ) + 1) := Set.Ico_subset_Icc_self
    have hEq : (fun y : ℝ => y + (t + (j : ℝ))) '' Set.Icc (0 : ℝ) 1 =
        Set.Icc (t + (j : ℝ)) (t + (j : ℝ) + 1) := by
      have := Set.image_add_const_Icc (a := t + (j : ℝ)) (b := (0 : ℝ)) (c := 1)
      simpa [add_comm, add_left_comm, add_assoc] using this
    calc μ.renewalMeasure (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1))
        ≤ μ.renewalMeasure (Set.Icc (t + (j : ℝ)) (t + (j : ℝ) + 1)) :=
          measure_mono hsub
      _ = μ.renewalMeasure ((fun y : ℝ => y + (t + (j : ℝ))) '' Set.Icc (0 : ℝ) 1) := by rw [hEq]
      _ ≤ ENNReal.ofReal C := hV (t + (j : ℝ))
  calc (∑' j : ℕ, μ (Set.Iic (-(j : ℝ))) *
        μ.renewalMeasure (Set.Ico (t + (j : ℝ)) (t + (j : ℝ) + 1)))
      ≤ ∑' j : ℕ, μ (Set.Iic (-(j : ℝ))) * ENNReal.ofReal C := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        exact mul_le_mul_right (hIcc_bound j) (μ (Set.Iic (-(j : ℝ))))
    _ = (∑' j : ℕ, μ (Set.Iic (-(j : ℝ)))) * ENNReal.ofReal C :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal C * (∑' j : ℕ, μ (Set.Iic (-(j : ℝ)))) := mul_comm _ _

/-- Uniform bound for the expected number of upward crossings of any level. -/
private lemma nodeInf_crossing_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ,
      ∫⁻ x in Set.Iic t, μ (Set.Ioi (t - x)) ∂μ.renewalMeasure ≤ ENNReal.ofReal C' := by
  have htop_spec := (extMean_spec μ).2.1.mp hm
  have hBne : ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞ := htop_spec.2
  let B : ℝ := (∫⁻ x, ENNReal.ofReal (-x) ∂μ).toReal
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  obtain ⟨C, hC, hV⟩ := nodeInf_uniform_bound_renewalMeasure μ hmean hm
    (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1)) (Metric.isBounded_Icc 0 1)
  refine ⟨1 + C * (1 + B), by positivity, fun t => ?_⟩
  obtain ⟨Ω₀, m₀, P₀, S, hP₀, hSm, hS⟩ :=
    Kallenberg.Internal.Renewal.exists_isRandomWalkFrom μ (Measure.dirac 0)
  let V := μ.renewalMeasure
  have : SFinite V := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  have hVsum : V = Measure.sum (fun n => P₀.map (S n)) := by
    have hVI : occupationIntensity S P₀ = V := by
      rw [Kallenberg.Internal.Renewal.occupationIntensity_eq_conv_renewalMeasure hS]
      exact Measure.dirac_zero_conv μ.renewalMeasure
    rw [← hVI]
    exact (Kallenberg.lintegral_occupationIntensity
      (fun n => (hSm n).aemeasurable)).2
  have hmapS1 : P₀.map (fun ω => S 1 ω) = μ := by
    have hfun : (fun ω => S 1 ω) =ᵐ[P₀] fun ω => S 1 ω - S 0 ω := by
      filter_upwards [hS.hasLaw_zero.ae_eq_of_dirac] with ω hω
      simp [hω]
    rw [Measure.map_congr hfun, hS.hasLaw_step.map_eq]
  have hSwalk : IsRandomWalk S P₀ := by
    have hS' : IsRandomWalkFrom S (P₀.map (fun ω => S 1 ω)) (Measure.dirac 0) P₀ := by
      rwa [hmapS1]
    exact (Kallenberg.Internal.Renewal.isRandomWalk_iff_isRandomWalkFrom_dirac).2 hS'
  let upSet : ℕ → Set Ω₀ := fun n => {ω | S n ω ≤ t ∧ t < S (n + 1) ω}
  let downSet : ℕ → Set Ω₀ := fun n => {ω | S (n + 1) ω ≤ t ∧ t < S n ω}
  have hupSet_meas : ∀ n, MeasurableSet (upSet n) := fun n =>
    ((hSm n) measurableSet_Iic).inter ((hSm (n + 1)) measurableSet_Ioi)
  have hdownSet_meas : ∀ n, MeasurableSet (downSet n) := fun n =>
    ((hSm (n + 1)) measurableSet_Iic).inter ((hSm n) measurableSet_Ioi)
  let upProb : ℕ → ℝ≥0∞ := fun n => P₀ (upSet n)
  let downProb : ℕ → ℝ≥0∞ := fun n => P₀ (downSet n)
  have hup_eq : ∑' n : ℕ, upProb n =
      ∫⁻ x in Set.Iic t, μ (Set.Ioi (t - x)) ∂V := by
    calc ∑' n : ℕ, upProb n
        = ∑' n : ℕ, ∫⁻ x, (Set.Iic t).indicator (fun x : ℝ => μ (Set.Ioi (t - x))) x
            ∂(P₀.map (S n)) := by
          refine tsum_congr fun n => ?_
          rw [lintegral_indicator measurableSet_Iic]
          exact nodeInf_up_transition_eq hSwalk hS.hasLaw_step hSm n t
      _ = ∫⁻ x, (Set.Iic t).indicator (fun x : ℝ => μ (Set.Ioi (t - x))) x ∂V := by
          rw [hVsum, lintegral_sum_measure]
      _ = ∫⁻ x in Set.Iic t, μ (Set.Ioi (t - x)) ∂V :=
          lintegral_indicator measurableSet_Iic _
  have hdown_eq : ∑' n : ℕ, downProb n =
      ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂V := by
    calc ∑' n : ℕ, downProb n
        = ∑' n : ℕ, ∫⁻ x, (Set.Ioi t).indicator (fun x : ℝ => μ (Set.Iic (t - x))) x
            ∂(P₀.map (S n)) := by
          refine tsum_congr fun n => ?_
          rw [lintegral_indicator measurableSet_Ioi]
          exact nodeInf_down_transition_eq hSwalk hS.hasLaw_step hSm n t
      _ = ∫⁻ x, (Set.Ioi t).indicator (fun x : ℝ => μ (Set.Iic (t - x))) x ∂V := by
          rw [hVsum, lintegral_sum_measure]
      _ = ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂V :=
          lintegral_indicator measurableSet_Ioi _
  have hpartial : ∀ N : ℕ, (∑ j ∈ Finset.range N, upProb j) ≤
      1 + ∑ j ∈ Finset.range N, downProb j := by
    intro N
    let upCount : Ω₀ → ℕ := fun ω =>
      ∑ j ∈ Finset.range N, if S j ω ≤ t ∧ t < S (j + 1) ω then 1 else 0
    let downCount : Ω₀ → ℕ := fun ω =>
      ∑ j ∈ Finset.range N, if S (j + 1) ω ≤ t ∧ t < S j ω then 1 else 0
    have hfunup : (fun ω => (upCount ω : ℝ≥0∞)) =
        fun ω => ∑ j ∈ Finset.range N,
          (upSet j).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      funext ω
      dsimp [upCount, upSet]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : S j ω ≤ t ∧ t < S (j + 1) ω <;> simp [h]
    have hfundown : (fun ω => (downCount ω : ℝ≥0∞)) =
        fun ω => ∑ j ∈ Finset.range N,
          (downSet j).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      funext ω
      dsimp [downCount, downSet]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : S (j + 1) ω ≤ t ∧ t < S j ω <;> simp [h]
    have hlint_up : ∫⁻ ω, (upCount ω : ℝ≥0∞) ∂P₀ =
        ∑ j ∈ Finset.range N, upProb j := by
      rw [hfunup, lintegral_finsetSum _ (fun j _ =>
        measurable_const.indicator (hupSet_meas j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact lintegral_indicator_one (hupSet_meas j)
    have hlint_down : ∫⁻ ω, (downCount ω : ℝ≥0∞) ∂P₀ =
        ∑ j ∈ Finset.range N, downProb j := by
      rw [hfundown, lintegral_finsetSum _ (fun j _ =>
        measurable_const.indicator (hdownSet_meas j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact lintegral_indicator_one (hdownSet_meas j)
    have hle_point : ∀ ω,
        (upCount ω : ℝ≥0∞) ≤ 1 + (downCount ω : ℝ≥0∞) := by
      intro ω
      have hnat := nodeInf_crossing_pathwise_nat (fun j => S j ω) t N
      have hcast : (upCount ω : ℝ≥0∞) ≤ ((1 + downCount ω : ℕ) : ℝ≥0∞) := by
        exact Nat.cast_le.mpr hnat
      simpa [Nat.cast_add] using hcast
    have hlint_le := lintegral_mono
      (μ := P₀) (f := fun ω => (upCount ω : ℝ≥0∞))
      (g := fun ω => 1 + (downCount ω : ℝ≥0∞)) hle_point
    rw [lintegral_add_left measurable_const, lintegral_const] at hlint_le
    simp only [one_mul, measure_univ] at hlint_le
    rw [hlint_up, hlint_down] at hlint_le
    exact hlint_le
  have htsum_up_le : (∑' n : ℕ, upProb n) ≤ 1 + (∑' n : ℕ, downProb n) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have h1 := hpartial N
    have h2 : (∑ j ∈ Finset.range N, downProb j) ≤ ∑' n : ℕ, downProb n :=
      ENNReal.sum_le_tsum (Finset.range N)
    exact h1.trans (add_le_add le_rfl h2)
  rw [← hup_eq]
  refine htsum_up_le.trans ?_
  rw [hdown_eq]
  have hdown_le : ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂V ≤
      ENNReal.ofReal C * (1 + ENNReal.ofReal B) := by
    have hsum := nodeInf_tsum_measure_Iic_le μ
    have hstep1 := mul_le_mul_right hsum (ENNReal.ofReal C)
    have hstep2 : ENNReal.ofReal C * (1 + ∫⁻ x, ENNReal.ofReal (-x) ∂μ) =
        ENNReal.ofReal C * (1 + ENNReal.ofReal B) := by
      rw [show ∫⁻ x, ENNReal.ofReal (-x) ∂μ = ENNReal.ofReal B from
        (ENNReal.ofReal_toReal hBne).symm]
    exact (nodeInf_down_integral_le μ (C := C) hV t).trans (hstep1.trans (le_of_eq hstep2))
  have hCm : ENNReal.ofReal C * (1 + ENNReal.ofReal B) =
      ENNReal.ofReal (C * (1 + B)) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    rw [← ENNReal.ofReal_add zero_le_one hB0]
    rw [ENNReal.ofReal_mul hC]
  have htarget : (1 : ℝ≥0∞) + ENNReal.ofReal (C * (1 + B)) =
      ENNReal.ofReal (1 + C * (1 + B)) := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_add zero_le_one (by positivity)).symm
  calc (1 : ℝ≥0∞) + ∫⁻ x in Set.Ioi t, μ (Set.Iic (t - x)) ∂V
      ≤ 1 + ENNReal.ofReal C * (1 + ENNReal.ofReal B) := add_le_add le_rfl hdown_le
    _ = 1 + ENNReal.ofReal (C * (1 + B)) := by rw [hCm]
    _ = ENNReal.ofReal (1 + C * (1 + B)) := htarget

/-- A positive arithmetic progression of tail masses has infinite sum when the positive first
moment is infinite. -/
private lemma nodeInf_tsum_tail_progression_eq_top (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (htop : ∫⁻ x, ENNReal.ofReal x ∂μ = ∞) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    (∑' i : ℕ, μ (Set.Ioi (a + d * (i : ℝ)))) = ∞ := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun i x =>
    (Set.Ioi (a + d * (i : ℝ))).indicator (fun _ => 1) x
  have hf_meas : ∀ i, Measurable (f i) := fun i =>
    measurable_const.indicator measurableSet_Ioi
  have hsum_rewrite : (∑' i : ℕ, μ (Set.Ioi (a + d * (i : ℝ)))) =
      ∫⁻ x, ∑' i : ℕ, f i x ∂μ := by
    rw [lintegral_tsum (fun i => (hf_meas i).aemeasurable)]
    refine tsum_congr fun i => ?_
    dsimp [f]
    exact (lintegral_indicator_one measurableSet_Ioi).symm
  rw [hsum_rewrite]
  let N : ℝ → ℝ≥0∞ := fun x => ∑' i : ℕ, f i x
  have hpoint : ∀ x : ℝ, ENNReal.ofReal x ≤
      ENNReal.ofReal a + ENNReal.ofReal (a + 2 * d) * N x := by
    intro x
    by_cases hxa : x ≤ a
    · have hxle : ENNReal.ofReal x ≤ ENNReal.ofReal a := by
        rcases le_or_gt 0 x with hx0 | hxneg
        · exact ENNReal.ofReal_le_ofReal hxa
        · rw [ENNReal.ofReal_of_nonpos (le_of_lt hxneg)]
          exact bot_le
      exact hxle.trans (le_add_of_nonneg_right bot_le)
    · have hax : a < x := lt_of_not_ge hxa
      have hxnonneg : 0 ≤ x := le_trans ha hax.le
      let n : ℕ := ⌊(x - a) / d⌋₊
      have hdiv0 : 0 ≤ (x - a) / d := div_nonneg (by linarith) hd.le
      have hn_le : ((n : ℝ) * d) ≤ x - a := by
        have h1 : (n : ℝ) ≤ (x - a) / d := Nat.floor_le hdiv0
        have h2 := mul_le_mul_of_nonneg_right h1 hd.le
        rwa [div_mul_cancel₀ _ hd.ne'] at h2
      have hn_lt : x - a < ((n : ℝ) + 1) * d := by
        have h1 : (x - a) / d < (n : ℝ) + 1 := Nat.lt_floor_add_one ((x - a) / d)
        have h2 := mul_lt_mul_of_pos_right h1 hd
        rwa [div_mul_cancel₀ _ hd.ne'] at h2
      have hf0 : f 0 x = 1 := by
        dsimp [f]
        apply Set.indicator_of_mem
        simpa using hax
      have hN_ge1 : (1 : ℝ≥0∞) ≤ N x := by
        have h := ENNReal.le_tsum (f := fun i : ℕ => f i x) 0
        simpa [N, hf0] using h
      have hf_i : ∀ i < n, f i x = 1 := by
        intro i hi
        have hi_lt : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
        have hdi : (i : ℝ) * d < (n : ℝ) * d := by
          have hilt : (i : ℝ) < n := by exact_mod_cast hi
          nlinarith [hd]
        have hthresh : a + d * (i : ℝ) < x := by
          have hnd : (n : ℝ) * d ≤ x - a := hn_le
          linarith
        dsimp [f]
        exact Set.indicator_of_mem hthresh 1
      have hN_gen : (n : ℝ≥0∞) ≤ N x := by
        have hfinite : (n : ℝ≥0∞) = ∑ i ∈ Finset.range n, f i x := by
          rw [Finset.sum_congr rfl (fun i hi => hf_i i (Finset.mem_range.mp hi))]
          simp
        rw [hfinite]
        exact ENNReal.sum_le_tsum (Finset.range n)
      have hmain : ENNReal.ofReal x ≤ ENNReal.ofReal (a + 2 * d) * N x := by
        by_cases hn0 : n = 0
        · have hxle : x ≤ a + 2 * d := by
            have h:= hn_lt
            rw [hn0] at h
            norm_num at h
            linarith
          calc ENNReal.ofReal x ≤ ENNReal.ofReal (a + 2 * d) := ENNReal.ofReal_le_ofReal hxle
            _ = ENNReal.ofReal (a + 2 * d) * 1 := by rw [mul_one]
            _ ≤ ENNReal.ofReal (a + 2 * d) * N x :=
                mul_le_mul_right hN_ge1 _
        · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
          have hxle : x ≤ (a + 2 * d) * n := by
            have h1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
            have h2 : ((n : ℝ) + 1) * d ≤ (2 * (n : ℝ)) * d :=
              mul_le_mul_of_nonneg_right h1 hd.le
            have h3 : x - a < 2 * (n : ℝ) * d := by
              calc x - a < ((n : ℝ) + 1) * d := hn_lt
                _ ≤ (2 * (n : ℝ)) * d := h2
                _ = 2 * (n : ℝ) * d := by ring
            have ha_le : a ≤ a * (n : ℝ) := by nlinarith
            nlinarith
          calc ENNReal.ofReal x ≤ ENNReal.ofReal ((a + 2 * d) * n) :=
                ENNReal.ofReal_le_ofReal hxle
            _ = ENNReal.ofReal (a + 2 * d) * (n : ℝ≥0∞) := by
                rw [ENNReal.ofReal_mul (by positivity)]
                norm_num
            _ ≤ ENNReal.ofReal (a + 2 * d) * N x := mul_le_mul_right hN_gen _
      exact hmain.trans (le_add_of_nonneg_left bot_le)
  have hint : ∫⁻ x, ENNReal.ofReal x ∂μ ≤
      ENNReal.ofReal a + ENNReal.ofReal (a + 2 * d) *
        ∫⁻ x, ∑' i : ℕ, f i x ∂μ := by
    have hm : ∫⁻ x, ENNReal.ofReal x ∂μ ≤
        ∫⁻ x, (ENNReal.ofReal a + ENNReal.ofReal (a + 2 * d) * N x) ∂μ :=
      lintegral_mono hpoint
    rw [lintegral_add_left measurable_const] at hm
    have hconst : ∫⁻ _x : ℝ, ENNReal.ofReal a ∂μ = ENNReal.ofReal a := by simp
    rw [hconst] at hm
    have hNint : ∫⁻ x, ENNReal.ofReal (a + 2 * d) * N x ∂μ =
        ENNReal.ofReal (a + 2 * d) * ∫⁻ x, N x ∂μ :=
      lintegral_const_mul _ (Measurable.tsum fun i => hf_meas i)
    rw [hNint] at hm
    dsimp [N] at hm
    exact hm
  by_contra hne
  have hfin : (∫⁻ x, ∑' i : ℕ, f i x ∂μ) < ∞ := lt_top_iff_ne_top.mpr hne
  have hrhs : ENNReal.ofReal a + ENNReal.ofReal (a + 2 * d) *
      ∫⁻ x, ∑' i : ℕ, f i x ∂μ < ∞ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
  rw [htop] at hint
  have : (∞ : ℝ≥0∞) < ∞ := lt_of_le_of_lt hint hrhs
  exact lt_irrefl _ this

/-- A lower bound on the potential at a point gives a lower bound on the mass of the corresponding
translate of the support interval. -/
private lemma nodeInf_interval_mass_of_potential_ge
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) {F : ℝ → ℝ} (hcont : Continuous F) (hFnn : ∀ x, 0 ≤ F x)
    {C R L : ℝ} (hL0 : 0 < L) (hbound : ∀ x, |F x| ≤ C) (hLC : C ≤ L)
    (hsupp : ∀ x, R < |x| → F x = 0) {s c : ℝ} (hc0 : 0 < c) (hge : c ≤ nodeInf_potential μ F s) :
    ENNReal.ofReal (c / (2 * L)) ≤
      μ.renewalMeasure ((fun y : ℝ => y + s) '' Set.Icc (-R) R) := by
  obtain ⟨C₁, hC₁, hVb⟩ := nodeInf_renewalTranslate_bound μ hmean hm (R + 1)
  let I : Set ℝ := (fun y : ℝ => y + s) '' Set.Icc (-R) R
  let A : Set ℝ := (fun y : ℝ => y + s) '' Set.Icc (-(R + 1)) (R + 1)
  have hI_sub_A : I ⊆ A := by
    rintro z ⟨y, hy, rfl⟩
    exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, rfl⟩
  have hIfin : μ.renewalMeasure I < ∞ :=
    lt_of_le_of_lt (measure_mono hI_sub_A) (lt_of_le_of_lt (hVb s) ENNReal.ofReal_lt_top)
  have hImeas : MeasurableSet I :=
    (Homeomorph.addRight s).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hFL : ∀ x, ENNReal.ofReal (F (x - s)) ≤
      ENNReal.ofReal L * I.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx, mul_one]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (le_trans (hbound _) hLC))
    · rw [Set.indicator_of_notMem hx, mul_zero]
      by_cases hxmem : x - s ∈ Set.Icc (-R) R
      · exact absurd ⟨x - s, hxmem, by ring⟩ hx
      · have hnot : ¬ |x - s| ≤ R := by
          intro habs
          exact hxmem (abs_le.mp habs)
        have hgt : R < |x - s| := lt_of_not_ge hnot
        rw [hsupp (x - s) hgt, ENNReal.ofReal_zero]
  have hle_lin : ∫⁻ x, ENNReal.ofReal (F (x - s)) ∂μ.renewalMeasure ≤
      ∫⁻ x, ENNReal.ofReal L * I.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) x
        ∂μ.renewalMeasure := lintegral_mono hFL
  rw [lintegral_const_mul _ (measurable_const.indicator hImeas)] at hle_lin
  have hIntOne : ∫⁻ a, I.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) a
      ∂μ.renewalMeasure = μ.renewalMeasure I := lintegral_indicator_one hImeas
  rw [hIntOne] at hle_lin
  have hlin := nodeInf_potential_lintegral_eq μ hmean hm hcont hFnn hbound hsupp s
  have hc_le : ENNReal.ofReal c ≤
      ENNReal.ofReal L * μ.renewalMeasure I := by
    calc ENNReal.ofReal c ≤ ENNReal.ofReal (nodeInf_potential μ F s) :=
          ENNReal.ofReal_le_ofReal hge
      _ = ∫⁻ x, ENNReal.ofReal (F (x - s)) ∂μ.renewalMeasure := hlin.symm
      _ ≤ ENNReal.ofReal L * μ.renewalMeasure I := hle_lin
  have hfin_rhs : ENNReal.ofReal L * μ.renewalMeasure I ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIfin).ne
  have hreal : c ≤ L * (μ.renewalMeasure I).toReal := by
    have hto := ENNReal.toReal_mono hfin_rhs hc_le
    rw [ENNReal.toReal_ofReal hc0.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL0.le] at hto
    exact hto
  have hdiv : c / (2 * L) ≤ (μ.renewalMeasure I).toReal := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * L)]
    nlinarith
  exact (ENNReal.ofReal_le_iff_le_toReal hIfin.ne).mpr hdiv

/-- Lower bound for the crossing integrand on one translated support interval. -/
private lemma nodeInf_interval_integral_lower (μ : Measure ℝ) {V : Measure ℝ}
    {R t x a : ℝ} (hmass : ENNReal.ofReal a ≤
      V ((fun y : ℝ => y + (t - x)) '' Set.Icc (-R) R)) :
    ENNReal.ofReal a * μ (Set.Ioi (x + R)) ≤
      ∫⁻ z in (fun y : ℝ => y + (t - x)) '' Set.Icc (-R) R,
        μ (Set.Ioi (t - z)) ∂V := by
  let I : Set ℝ := (fun y : ℝ => y + (t - x)) '' Set.Icc (-R) R
  have hImeas : MeasurableSet I :=
    (Homeomorph.addRight (t - x)).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  let g : ℝ → ℝ≥0∞ := fun z => μ (Set.Ioi (t - z))
  have hmono : ∀ z, I.indicator (fun _ : ℝ => μ (Set.Ioi (x + R))) z ≤
      I.indicator g z := by
    intro z
    by_cases hz : z ∈ I
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
      refine measure_mono ?_
      rintro y hy
      rcases hz with ⟨u, hu, rfl⟩
      simp only [Set.mem_Ioi] at hy ⊢
      linarith [hu.1]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have hbase : ∫⁻ z, I.indicator (fun _ : ℝ => μ (Set.Ioi (x + R))) z ∂V =
      μ (Set.Ioi (x + R)) * V I := lintegral_indicator_const hImeas _
  have h1 : μ (Set.Ioi (x + R)) * V I ≤
      ∫⁻ z, I.indicator g z ∂V := by
    rw [← hbase]
    exact lintegral_mono hmono
  have h2 : ∫⁻ z, I.indicator g z ∂V = ∫⁻ z in I, μ (Set.Ioi (t - z)) ∂V :=
    lintegral_indicator hImeas g
  have hmul := mul_le_mul_left hmass (μ (Set.Ioi (x + R)))
  calc ENNReal.ofReal a * μ (Set.Ioi (x + R))
      ≤ V I * μ (Set.Ioi (x + R)) := hmul
    _ = μ (Set.Ioi (x + R)) * V I := mul_comm _ _
    _ ≤ ∫⁻ z, I.indicator g z ∂V := h1
    _ = ∫⁻ z in I, μ (Set.Ioi (t - z)) ∂V := h2

/-- The sum of the crossing integrands over separated intervals is bounded by the integral over
the negative half-line. -/
private lemma nodeInf_crossing_sum_lower (μ : Measure ℝ) {V : Measure ℝ}
    {R t a : ℝ} {x : ℕ → ℝ} {N : ℕ}
    (hxR : ∀ i : ℕ, R ≤ x i)
    (hsep : ∀ i j : ℕ, i < N → j < N → i ≠ j → 2 * R < |x j - x i|)
    (hmass : ∀ i < N, ENNReal.ofReal a ≤
      V ((fun y : ℝ => y + (t - x i)) '' Set.Icc (-R) R)) :
    (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))) * ENNReal.ofReal a ≤
      ∫⁻ z in Set.Iic t, μ (Set.Ioi (t - z)) ∂V := by
  let g : ℝ → ℝ≥0∞ := fun z => μ (Set.Ioi (t - z))
  let I : ℕ → Set ℝ := fun i => (fun y : ℝ => y + (t - x i)) '' Set.Icc (-R) R
  have hI_meas : ∀ i, MeasurableSet (I i) := fun i =>
    (Homeomorph.addRight (t - x i)).measurableEmbedding.measurableSet_image.mpr measurableSet_Icc
  have hgmono : Monotone g := by
    intro z₁ z₂ hz
    dsimp [g]
    refine measure_mono ?_
    intro y hy
    simp only [Set.mem_Ioi] at hy ⊢
    linarith
  have hgmeas : Measurable g := hgmono.measurable
  have hI_sub : ∀ i < N, I i ⊆ Set.Iic t := by
    intro i hi z hz
    rcases hz with ⟨y, hy, rfl⟩
    have hxiR : R ≤ x i := hxR i
    change y + (t - x i) ≤ t
    linarith [hy.2]
  have huniq : ∀ z : ℝ, ∀ i j : ℕ, i < N → j < N → z ∈ I i → z ∈ I j → i = j := by
    intro z i j hi hj hzi hzj
    by_contra hne
    rcases hzi with ⟨yi, hyi, hzi_eq⟩
    rcases hzj with ⟨yj, hyj, hzj_eq⟩
    have hcent : |x j - x i| ≤ 2 * R := by
      have h1 : x j - x i = yj - yi := by linarith
      rw [h1]
      exact abs_le.mpr ⟨by linarith [hyi.2, hyj.1], by linarith [hyi.1, hyj.2]⟩
    linarith [hsep i j hi hj hne]
  have hsum_eq_int : ∑ i ∈ Finset.range N, ∫⁻ z in I i, g z ∂V =
      ∫⁻ z, ∑ i ∈ Finset.range N, (I i).indicator g z ∂V := by
    rw [lintegral_finsetSum _ (fun i _ => hgmeas.indicator (hI_meas i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (lintegral_indicator (hI_meas i) g).symm
  have hcross : ∑ i ∈ Finset.range N, ∫⁻ z in I i, g z ∂V ≤
      ∫⁻ z in Set.Iic t, g z ∂V := by
    rw [hsum_eq_int, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ Set.Iic t
    · rw [Set.indicator_of_mem hz]
      by_cases hex : ∃ i ∈ Finset.range N, z ∈ I i
      · obtain ⟨i0, hi0, hzi0⟩ := hex
        have hsum_eq : ∑ i ∈ Finset.range N, (I i).indicator g z = g z := by
          rw [Finset.sum_eq_single i0]
          · simp [Set.indicator_of_mem hzi0]
          · intro i hi hne
            have hznot : z ∉ I i := fun hzi =>
              hne (huniq z i i0 (Finset.mem_range.mp hi) (Finset.mem_range.mp hi0) hzi hzi0)
            simp [Set.indicator_of_notMem hznot]
          · intro hi0not
            exact absurd hi0 hi0not
        rw [hsum_eq]
      · push Not at hex
        have hsum0 : ∑ i ∈ Finset.range N, (I i).indicator g z = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp [Set.indicator_of_notMem (hex i hi)]
        rw [hsum0]
        exact bot_le
    · rw [Set.indicator_of_notMem hz]
      have hsum0 : ∑ i ∈ Finset.range N, (I i).indicator g z = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hznot : z ∉ I i := fun hzi =>
          hz (hI_sub i (Finset.mem_range.mp hi) hzi)
        simp [Set.indicator_of_notMem hznot]
      rw [hsum0]
  rw [Finset.sum_mul]
  calc ∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R)) * ENNReal.ofReal a
      ≤ ∑ i ∈ Finset.range N, ∫⁻ z in I i, g z ∂V := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_comm]
        exact nodeInf_interval_integral_lower μ (hmass i (Finset.mem_range.mp hi))
    _ ≤ ∫⁻ z in Set.Iic t, g z ∂V := hcross

/-- For an infinite positive mean, the renewal potential of a nonnegative continuous compactly
supported test function tends to `0` at infinity. -/
private lemma nodeInf_potential_limsup_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) (hna : μ.IsNonArithmetic)
    {F : ℝ → ℝ} (hcont : Continuous F) (hcomp : HasCompactSupport F) (hFnn : ∀ x, 0 ≤ F x) :
    limsup (nodeInf_potential μ F) atTop = 0 := by
  obtain ⟨C, R, hC, hR, hbound, hsupp'⟩ := exists_abs_le_and_eq_zero_of_lt_dist 0 hcont hcomp
  have hsupp : ∀ x, R < |x| → F x = 0 := fun x hx => hsupp' x (by rwa [Real.dist_0_eq_abs])
  obtain ⟨B, hB, hBpot⟩ :=
    nodeInf_potential_bound μ hmean hm hcont hFnn hC hbound hsupp
  have huc := nodeInf_potential_uniformContinuous μ hmean hm hcont hcomp hbound hsupp
  obtain ⟨Ccross, hCcross0, hCcross⟩ := nodeInf_crossing_bound μ hmean hm
  have htopPos : ∫⁻ x, ENNReal.ofReal x ∂μ = ∞ := ((extMean_spec μ).2.1.mp hm).1
  have hposMem := nodeInf_exists_pos_mem_closure_support μ htopPos
  let u := nodeInf_potential μ F
  let c := limsup u atTop
  have hc_nonneg : 0 ≤ c := by
    refine le_limsup_of_frequently_le (Frequently.of_forall fun t => (hBpot t).1)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => (hBpot t).2))
  have hc_le : c ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hcpos : 0 < c := hnot
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
      isCoboundedUnder_le_of_le atTop fun t => (hBpot t).1
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => (hBpot t).2)
    obtain ⟨t, ht_lim, ht_top⟩ :=
      exists_seq_tendsto_limsup (u := u) (f := atTop) hcobdd hbdd
    have hsub := nodeInf_submonoid_mem_of_limsup μ hmean hm hcont hcomp hFnn hC hbound
      hsupp hR ht_top ht_lim (by rfl)
    -- uniformity constants
    obtain ⟨δ, hδpos, hδuc⟩ :=
      Metric.uniformContinuous_iff.mp huc (c / 4) (by linarith)
    obtain ⟨K₀, hK₀⟩ := exists_forall_ge_exists_mem_closure_support_abs_sub_lt hna hposMem hδpos
    let K : ℝ := max (max K₀ 0) R
    let d : ℝ := 4 * max R 1
    have hdpos : 0 < d := by dsimp [d]; positivity
    have hd_gt : 2 * R < d := by
      dsimp [d]
      have h1 : R ≤ max R 1 := le_max_left _ _
      have h2 : 1 ≤ max R 1 := le_max_right _ _
      nlinarith
    let x : ℕ → ℝ := fun i => K + d * (i : ℝ)
    have hx_ge_K : ∀ i : ℕ, K ≤ x i := fun i => by
      dsimp [x]
      have : 0 ≤ d * (i : ℝ) := mul_nonneg hdpos.le (Nat.cast_nonneg i)
      linarith
    have hx_ge_R : ∀ i : ℕ, R ≤ x i := fun i =>
      le_trans (le_max_right (max K₀ 0) R) (hx_ge_K i)
    have hx_ge_K0 : ∀ i : ℕ, K₀ ≤ x i := fun i =>
      le_trans (le_trans (le_max_left K₀ 0) (le_max_left (max K₀ 0) R)) (hx_ge_K i)
    have hpoint_ge : ∀ i : ℕ, ∀ᶠ k in atTop, c / 2 ≤ u (t k - x i) := by
      intro i
      obtain ⟨s, hsSig, hsdist⟩ := hK₀ (x i) (hx_ge_K0 i)
      have hlim_s : Tendsto (fun k => u (t k - s)) atTop (𝓝 c) := hsub s hsSig
      have hleft : ∀ᶠ k in atTop, c - c / 4 < u (t k - s) :=
        (tendsto_order.1 hlim_s).1 (c - c / 4) (by linarith)
      have hright : ∀ᶠ k in atTop,
          dist (u (t k - x i)) (u (t k - s)) < c / 4 := by
        have hdist_arg : ∀ k : ℕ, dist (t k - x i) (t k - s) < δ := by
          intro k
          have heq : dist (t k - x i) (t k - s) = |x i - s| := by
            rw [Real.dist_eq]
            have hsub' : (t k - x i) - (t k - s) = s - x i := by ring
            rw [hsub', abs_sub_comm]
          exact heq.trans_lt hsdist
        exact Eventually.of_forall fun k => hδuc (hdist_arg k)
      filter_upwards [hleft, hright] with k h1 h2
      have hd' : |u (t k - x i) - u (t k - s)| < c / 4 := by
        simpa [Real.dist_eq] using h2
      linarith [(abs_lt.mp hd').1]
    -- choose a vertical scale dominating `F`
    let L : ℝ := max C 1
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hLC : C ≤ L := le_max_left _ _
    have hboundL : ∀ z, |F z| ≤ L := fun z => le_trans (hbound z) hLC
    let a : ℝ := (c / 2) / (2 * L)
    have ha0 : 0 < a := by dsimp [a]; positivity
    have htail_x : (∑' i : ℕ, μ (Set.Ioi (x i + R))) = ∞ := by
      have hfun : (fun i : ℕ => μ (Set.Ioi (x i + R))) =
          fun i : ℕ => μ (Set.Ioi ((K + R) + d * (i : ℝ))) := by
        funext i
        have harg : x i + R = (K + R) + d * (i : ℝ) := by dsimp [x]; ring
        rw [harg]
      rw [hfun]
      exact nodeInf_tsum_tail_progression_eq_top μ htopPos (by positivity) hdpos
    have hpartial : ∀ N : ℕ, (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))) ≤
        ENNReal.ofReal (Ccross / a) := by
      intro N
      have hall : ∀ᶠ k in atTop, ∀ i < N, c / 2 ≤ u (t k - x i) := by
        have h := (Filter.eventually_all_finset (Finset.range N)).2
          (fun i _ => hpoint_ge i)
        simpa [Finset.mem_range] using h
      obtain ⟨k, hkN⟩ := hall.exists
      have hmass : ∀ i < N, ENNReal.ofReal a ≤
          μ.renewalMeasure ((fun y : ℝ => y + (t k - x i)) '' Set.Icc (-R) R) := by
        intro i hi
        exact nodeInf_interval_mass_of_potential_ge μ hmean hm hcont hFnn hL0 hboundL le_rfl
          hsupp (c := c / 2) (by linarith) (hkN i hi)
      have hsep : ∀ i j : ℕ, i < N → j < N → i ≠ j → 2 * R < |x j - x i| := by
        intro i j hi hj hij
        have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hlt
            have hnonneg : 0 ≤ (j : ℝ) - (i : ℝ) := by linarith
            rw [abs_of_nonneg hnonneg]
            linarith
          · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hgt
            have hnonpos : (j : ℝ) - (i : ℝ) ≤ 0 := by linarith
            rw [abs_of_nonpos hnonpos]
            linarith
        have hcent : |x j - x i| = d * |(j : ℝ) - (i : ℝ)| := by
          dsimp [x]
          have heq : (K + d * (j : ℝ)) - (K + d * (i : ℝ)) = d * ((j : ℝ) - (i : ℝ)) := by
            ring
          rw [heq, abs_mul, abs_of_pos hdpos]
        have hprod : d ≤ d * |(j : ℝ) - (i : ℝ)| := by
          simpa using mul_le_mul_of_nonneg_left hdiff hdpos.le
        linarith
      have hcross := nodeInf_crossing_sum_lower (μ := μ) (V := μ.renewalMeasure)
        (R := R) (t := t k) (a := a) (x := x) (N := N) hx_ge_R hsep hmass
      have hcross_le : (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))) * ENNReal.ofReal a ≤
          ENNReal.ofReal Ccross :=
        hcross.trans (hCcross (t k))
      have hsum_le_N : (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))) ≤ (N : ℝ≥0∞) := by
        calc ∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))
            ≤ ∑ _i ∈ Finset.range N, (1 : ℝ≥0∞) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simpa using (measure_mono (μ := μ) (Set.subset_univ (Set.Ioi (x i + R))))
          _ = (N : ℝ≥0∞) := by simp
      have hsum_lt : (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))) < ∞ :=
        lt_of_le_of_lt hsum_le_N (by simp)
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcross_le
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha0.le,
        ENNReal.toReal_ofReal hCcross0] at hto
      have hdiv : (∑ i ∈ Finset.range N, μ (Set.Ioi (x i + R))).toReal ≤ Ccross / a := by
        rw [le_div_iff₀ ha0]
        linarith
      rw [← ENNReal.ofReal_toReal hsum_lt.ne]
      exact ENNReal.ofReal_le_ofReal hdiv
    have htsum_le : (∑' i : ℕ, μ (Set.Ioi (x i + R))) ≤ ENNReal.ofReal (Ccross / a) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le hpartial
    have hfin : (∑' i : ℕ, μ (Set.Ioi (x i + R))) < ∞ :=
      lt_of_le_of_lt htsum_le ENNReal.ofReal_lt_top
    rw [htail_x] at hfin
    exact (not_lt_of_ge le_top) hfin
  exact le_antisymm hc_le hc_nonneg

/-- For an infinite positive mean, the renewal potential of a nonnegative continuous compactly
supported test function converges to `0` at infinity. -/
private lemma nodeInf_potential_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) (hna : μ.IsNonArithmetic)
    {F : ℝ → ℝ} (hcont : Continuous F) (hcomp : HasCompactSupport F) (hFnn : ∀ x, 0 ≤ F x) :
    Tendsto (nodeInf_potential μ F) atTop (𝓝 0) := by
  obtain ⟨C, R, hC, hR, hbound, hsupp'⟩ := exists_abs_le_and_eq_zero_of_lt_dist 0 hcont hcomp
  have hsupp : ∀ x, R < |x| → F x = 0 := fun x hx => hsupp' x (by rwa [Real.dist_0_eq_abs])
  obtain ⟨B, hB, hBpot⟩ :=
    nodeInf_potential_bound μ hmean hm hcont hFnn hC hbound hsupp
  have hlim := nodeInf_potential_limsup_zero μ hmean hm hna hcont hcomp hFnn
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    refine Eventually.of_forall fun t => ?_
    linarith [(hBpot t).1]
  · intro b hb
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (nodeInf_potential μ F) :=
      isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => (hBpot t).2)
    exact eventually_lt_of_limsup_lt (by rw [hlim]; exact hb) hbdd

/-- Integrating a function on the half-line viewed from `t` amounts to integrating its translate on
`[t, ∞)`. -/
private lemma nodeInf_lintegral_futureFrom_eq_restrict (ξ : Measure ℝ) (t : ℝ)
    {F : ℝ → ℝ} :
    ∫⁻ y : ℝ≥0, ENNReal.ofReal (F (y : ℝ)) ∂(ξ.futureFrom t) =
      ∫⁻ z in Set.Ici t, ENNReal.ofReal (F (z - t)) ∂ξ := by
  let e : ℝ≥0 → ℝ := fun y => (y : ℝ) + t
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (F (z - t))
  have hf : MeasurableEmbedding e := measurableEmbedding_coe_nnreal_add_const t
  have hrange : Set.range e = Set.Ici t := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact le_add_of_nonneg_left y.coe_nonneg
    · intro hz
      refine ⟨⟨z - t, sub_nonneg.mpr hz⟩, ?_⟩
      show ((⟨z - t, sub_nonneg.mpr hz⟩ : ℝ≥0) : ℝ) + t = z
      rw [Subtype.coe_mk]
      ring
  have hmap : (ξ.futureFrom t).map e = ξ.restrict (Set.Ici t) := by
    simpa [Measure.futureFrom, hrange] using hf.map_comap ξ
  have hLM := hf.lintegral_map (μ := ξ.futureFrom t) (f := g)
  rw [hmap] at hLM
  symm
  calc ∫⁻ z in Set.Ici t, ENNReal.ofReal (F (z - t)) ∂ξ
      = ∫⁻ z in Set.Ici t, g z ∂ξ := rfl
    _ = ∫⁻ y : ℝ≥0, g (e y) ∂(ξ.futureFrom t) := hLM
    _ = ∫⁻ y : ℝ≥0, ENNReal.ofReal (F (y : ℝ)) ∂(ξ.futureFrom t) := by
        refine lintegral_congr fun y => ?_
        dsimp [g, e]
        congr 2
        ring

/-- For an infinite positive mean, the occupation intensity viewed from `t` integrated against a
nonnegative continuous compactly supported test function converges to `0`. -/
private lemma nodeInf_lintegral_futureFrom_occupationIntensity_tendsto_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) :
    ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Tendsto (fun t : ℝ => ∫⁻ x, ENNReal.ofReal (f x)
        ∂((occupationIntensity X P).futureFrom t)) atTop (𝓝 0) := by
  intro f hf_cont hf_comp hf_nn
  have hμprob : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hνprob : IsProbabilityMeasure ν := hX.hasLaw_zero.isProbabilityMeasure_iff.1 inferInstance
  have : SFinite μ.renewalMeasure := sfinite_renewalMeasure_of_isProbabilityMeasure μ
  obtain ⟨Cf, Rf, hCf, hRf, _, hfsupp'⟩ := exists_abs_le_and_eq_zero_of_lt_dist 0 hf_cont hf_comp
  have hfsupp : ∀ x : ℝ≥0, Rf < (x : ℝ) → f x = 0 := fun x hx => hfsupp' x (by simpa [NNReal.dist_eq] using hx)
  let fR : ℝ → ℝ := fun z => f ⟨max z 0, le_max_right _ _⟩
  have hfR_cont : Continuous fR :=
    hf_cont.comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)
  let clamp : ℝ → ℝ := fun z => min 1 (max 0 (1 + z))
  have hclamp_cont : Continuous clamp :=
    continuous_const.min (continuous_const.max (continuous_const.add continuous_id))
  let F : ℝ → ℝ := fun z => fR z * clamp z
  have hFcont : Continuous F := hfR_cont.mul hclamp_cont
  have hFnn : ∀ z : ℝ, 0 ≤ F z := by
    intro z
    have h1 : 0 ≤ fR z := hf_nn ⟨max z 0, le_max_right _ _⟩
    have h2 : 0 ≤ clamp z := le_min (by norm_num) (le_max_left _ _)
    exact mul_nonneg h1 h2
  have hF_apply : ∀ (z : ℝ) (hz : 0 ≤ z), F z = f ⟨z, hz⟩ := by
    intro z hz
    have hclamp1 : clamp z = 1 := by
      dsimp [clamp]
      have h1z : 0 ≤ 1 + z := by linarith
      have h1z' : 1 ≤ 1 + z := by linarith
      refine le_antisymm (min_le_left _ _) ?_
      exact le_min le_rfl (le_trans h1z' (le_max_right 0 (1 + z)))
    dsimp [F, fR]
    rw [hclamp1, mul_one]
    congr 1
    exact Subtype.ext (max_eq_left hz)
  have hFcomp : HasCompactSupport F := by
    let Rb : ℝ := max Rf 0
    refine HasCompactSupport.intro' (K := Set.Icc (-1 : ℝ) Rb) isCompact_Icc isClosed_Icc ?_
    intro z hznot
    by_cases hneg : z < -1
    · have hle0 : 1 + z ≤ 0 := by linarith
      have hclamp0 : clamp z = 0 := by
        dsimp [clamp]
        refine le_antisymm ?_ (le_min (by norm_num) (le_max_left _ _))
        exact le_trans (min_le_right _ _) (max_le le_rfl hle0)
      dsimp [F]
      rw [hclamp0, mul_zero]
    · push Not at hneg
      have hle : -1 ≤ z := hneg
      have hznt : ¬ z ≤ Rb := fun hleRb => hznot ⟨hle, hleRb⟩
      have hzgt : Rb < z := lt_of_not_ge hznt
      have hRb0 : 0 ≤ Rb := le_max_right Rf 0
      have hz0 : 0 ≤ z := le_trans hRb0 hzgt.le
      have hRz : Rf < z := lt_of_le_of_lt (le_max_left Rf 0) hzgt
      rw [hF_apply z hz0]
      exact hfsupp ⟨z, hz0⟩ hRz
  obtain ⟨CF, RF, hCF, hRF, hFbound, hFsupp'⟩ := exists_abs_le_and_eq_zero_of_lt_dist 0 hFcont hFcomp
  have hFsupp : ∀ x, RF < |x| → F x = 0 := fun x hx => hFsupp' x (by rwa [Real.dist_0_eq_abs])
  obtain ⟨BF, hBF0, hBF⟩ :=
    nodeInf_potential_bound μ hmean hm hFcont hFnn hCF hFbound hFsupp
  have hpot_zero := nodeInf_potential_tendsto_zero μ hmean hm hna hFcont hFcomp hFnn
  have hucF := nodeInf_potential_uniformContinuous μ hmean hm hFcont hFcomp hFbound hFsupp
  have hcont_u : Continuous (nodeInf_potential μ F) := hucF.continuous
  let I : ℝ → ℝ≥0∞ := fun t => ∫⁻ x, ENNReal.ofReal (f x)
    ∂((occupationIntensity X P).futureFrom t)
  let J : ℝ → ℝ≥0∞ := fun t => ∫⁻ a, ENNReal.ofReal (nodeInf_potential μ F (t - a)) ∂ν
  have hle : ∀ t : ℝ, I t ≤ J t := by
    intro t
    have hrepr1 : I t = ∫⁻ z in Set.Ici t, ENNReal.ofReal (F (z - t))
        ∂(occupationIntensity X P) := by
      have h := nodeInf_lintegral_futureFrom_eq_restrict (occupationIntensity X P) t (F := F)
      rw [← h]
      refine lintegral_congr fun y : ℝ≥0 => ?_
      rw [hF_apply (y : ℝ) y.coe_nonneg]
      congr 2
    have hrepr2 : ∫⁻ z, ENNReal.ofReal (F (z - t)) ∂(occupationIntensity X P) = J t := by
      rw [Kallenberg.Internal.Renewal.occupationIntensity_eq_conv_renewalMeasure hX]
      have hgmeas : Measurable fun z : ℝ => ENNReal.ofReal (F (z - t)) :=
        ENNReal.measurable_ofReal.comp
          (hFcont.measurable.comp (measurable_id.sub measurable_const))
      rw [Measure.lintegral_conv hgmeas]
      refine lintegral_congr fun a => ?_
      calc ∫⁻ z : ℝ, ENNReal.ofReal (F (a + z - t)) ∂μ.renewalMeasure
          = ∫⁻ z : ℝ, ENNReal.ofReal (F (z - (t - a))) ∂μ.renewalMeasure := by
            refine lintegral_congr fun z => ?_
            rw [show a + z - t = z - (t - a) by ring]
        _ = ENNReal.ofReal (nodeInf_potential μ F (t - a)) :=
            nodeInf_potential_lintegral_eq μ hmean hm hFcont hFnn hFbound hFsupp (t - a)
    rw [hrepr1, ← hrepr2]
    simpa using lintegral_mono_set (μ := occupationIntensity X P) (Set.subset_univ (Set.Ici t))
  have hJ_zero : Tendsto J atTop (𝓝 0) := by
    have hmeas_F : ∀ᶠ t in (atTop : Filter ℝ), Measurable fun a : ℝ =>
        ENNReal.ofReal (nodeInf_potential μ F (t - a)) :=
      Eventually.of_forall fun t =>
        ENNReal.measurable_ofReal.comp
          (hcont_u.measurable.comp (measurable_const.sub measurable_id))
    have hbound_F : ∀ᶠ t in (atTop : Filter ℝ), ∀ᵐ a ∂ν,
        ENNReal.ofReal (nodeInf_potential μ F (t - a)) ≤ ENNReal.ofReal BF :=
      Eventually.of_forall fun t => Eventually.of_forall fun a =>
        ENNReal.ofReal_le_ofReal (hBF (t - a)).2
    have hfin_bound : ∫⁻ _a : ℝ, ENNReal.ofReal BF ∂ν ≠ ∞ := by
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top
    have hlim_point : ∀ᵐ a ∂ν, Tendsto (fun t : ℝ =>
        ENNReal.ofReal (nodeInf_potential μ F (t - a))) atTop
          (𝓝 0) := by
      refine Eventually.of_forall fun a => ?_
      have hta : Tendsto (fun t : ℝ => t - a) atTop atTop := by
        have h := tendsto_atTop_add_const_right atTop (-a) tendsto_id
        simpa [sub_eq_add_neg] using h
      have hu0 := hpot_zero.comp hta
      have hcont_ofReal : Continuous fun x : ℝ => ENNReal.ofReal x := ENNReal.continuous_ofReal
      have hcomp := (hcont_ofReal.tendsto (0 : ℝ)).comp hu0
      have hzero : ENNReal.ofReal (0 : ℝ) = 0 := by simp
      simpa [Function.comp_def, hzero] using hcomp
    have hJ := tendsto_lintegral_filter_of_dominated_convergence (μ := ν) (l := atTop)
      (F := fun t a => ENNReal.ofReal (nodeInf_potential μ F (t - a)))
      (f := fun _ => (0 : ℝ≥0∞)) (bound := fun _ => ENNReal.ofReal BF)
      hmeas_F hbound_F hfin_bound hlim_point
    simpa [J] using hJ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ_zero
    (fun t => bot_le) hle

/-- A nonnegative scalar random variable whose expected upper integral tends to zero converges in
distribution to zero. -/
private lemma nodeInf_tendstoInDistribution_zero_of_lintegral_tendsto
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → Ω → ℝ} (hFmeas : ∀ t, AEMeasurable (F t) P)
    (hFnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ F t ω)
    (hlin : Tendsto (fun t : ℝ => ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P) atTop (𝓝 0)) :
    TendstoInDistribution F atTop (fun _ : Ω => (0 : ℝ)) (fun _ => P) P := by
  have hTM : TendstoInMeasure P F atTop (fun _ : Ω => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_enorm]
    intro ε hεpos hεtop
    have hbound : ∀ t : ℝ,
        P {ω | ε ≤ ‖F t ω - (0 : ℝ)‖ₑ} ≤ ε⁻¹ * ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P := by
      intro t
      have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
        (f := fun ω => ‖F t ω - (0 : ℝ)‖ₑ) ((hFmeas t).sub aemeasurable_const).enorm ε
      have hEnorm : ∫⁻ ω, ‖F t ω - (0 : ℝ)‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hFnn t] with ω hω
        rw [sub_zero, Real.enorm_of_nonneg hω]
      rw [hEnorm] at hmarkov
      calc P {ω | ε ≤ ‖F t ω - (0 : ℝ)‖ₑ}
          = (1 : ℝ≥0∞) * P {ω | ε ≤ ‖F t ω - (0 : ℝ)‖ₑ} := (one_mul _).symm
        _ = (ε⁻¹ * ε) * P {ω | ε ≤ ‖F t ω - (0 : ℝ)‖ₑ} := by
            rw [mul_comm ε⁻¹ ε, ENNReal.mul_inv_cancel hεpos.ne' hεtop]
        _ = ε⁻¹ * (ε * P {ω | ε ≤ ‖F t ω - (0 : ℝ)‖ₑ}) := by rw [mul_assoc]
        _ ≤ ε⁻¹ * ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P :=
            mul_le_mul_right hmarkov ε⁻¹
    have hcont : Continuous fun x : ℝ≥0∞ => ε⁻¹ * x :=
      ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hεpos.ne')
    have hbound_lim : Tendsto (fun t : ℝ => ε⁻¹ * ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P)
        atTop (𝓝 0) := by
      have h := (hcont.tendsto (0 : ℝ≥0∞)).comp hlin
      simpa [Function.comp_def] using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
      (fun t => bot_le) hbound
  exact hTM.tendstoInDistribution hFmeas

/-- A finite positive extended mean gives an integrable first moment with positive integral. -/
private lemma nodeInf_integrable_and_pos_of_extMean_pos_finite (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (hpos : 0 < μ.extMean) (hne_top : μ.extMean ≠ ⊤) :
    Integrable (fun x : ℝ => x) μ ∧ 0 < ∫ x, x ∂μ := by
  set A : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal x ∂μ
  set B : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (-x) ∂μ
  have hBne : B ≠ ∞ := by
    intro hB
    have hbot : μ.extMean = ⊥ := (extMean_spec μ).2.2.mpr hB
    rw [hbot] at hpos
    simp at hpos
  have hAne : A ≠ ∞ := by
    intro hA
    have htop : μ.extMean = ⊤ := (extMean_spec μ).2.1.mpr ⟨hA, hBne⟩
    exact hne_top htop
  have hpoint : ∀ x : ℝ, ‖x‖ₑ ≤ ENNReal.ofReal x + ENNReal.ofReal (-x) := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [Real.enorm_of_nonneg hx]
      exact le_add_of_nonneg_right bot_le
    · rw [Real.enorm_eq_ofReal_abs, abs_of_neg hx]
      exact le_add_of_nonneg_left bot_le
  have hfin_enorm : ∫⁻ x, ‖x‖ₑ ∂μ < ∞ := by
    have hle : ∫⁻ x, ‖x‖ₑ ∂μ ≤ A + B := by
      calc ∫⁻ x, ‖x‖ₑ ∂μ ≤ ∫⁻ x, (ENNReal.ofReal x + ENNReal.ofReal (-x)) ∂μ :=
            lintegral_mono hpoint
        _ = A + B := lintegral_add_left (ENNReal.measurable_ofReal) _
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hAne,
      lt_top_iff_ne_top.mpr hBne⟩)
  have hint : Integrable (fun x : ℝ => x) μ :=
    ⟨continuous_id.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hfin_enorm⟩
  refine ⟨hint, ?_⟩
  have hspec := (extMean_spec μ).1 hint
  rw [hspec] at hpos
  simpa using hpos

/-- [kallenberg2021], Theorem 12.21 (i), in the case of an infinite positive extended mean. -/
private theorem nodeInf_tendstoVaguelyInDistribution_zero_of_extMean_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  intro f hf_cont hf_comp hf_nn
  have hXm : ∀ n, AEMeasurable (X n) P := aemeasurable_of_isRandomWalkFrom hX
  have hne : μ.extMean ≠ 0 := by rw [hm]; simp
  have htr : IsTransientWalk X P :=
    (Kallenberg.Internal.Renewal.isTransientWalk_and_isBoundedlyFinite_of_extMean_ne_zero
      hX hmean hne).1
  let F : ℝ → Ω → ℝ := fun t ω =>
    ∫ x, f x ∂((occupationMeasure X ω).futureFrom t)
  have hFmeas : ∀ t, AEMeasurable (F t) P := fun t =>
    node_aemeasurable_integral_futureFrom hXm hf_cont hf_nn t
  have hFnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ F t ω := fun t =>
    Eventually.of_forall fun ω => integral_nonneg hf_nn
  have hlinInt := nodeInf_lintegral_futureFrom_occupationIntensity_tendsto_zero hX hna hmean hm
    f hf_cont hf_comp hf_nn
  have hlin : Tendsto (fun t : ℝ => ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P) atTop (𝓝 0) := by
    have hEq : ∀ t : ℝ,
        ∫⁻ x, ENNReal.ofReal (f x) ∂((occupationIntensity X P).futureFrom t) =
          ∫⁻ ω, ENNReal.ofReal (F t ω) ∂P := fun t =>
      node_lintegral_futureFrom_eq_ofReal_integral hXm htr hf_cont hf_comp hf_nn t
    simpa [hEq] using hlinInt
  simpa [F] using nodeInf_tendstoInDistribution_zero_of_lintegral_tendsto hFmeas hFnn hlin

/-- [kallenberg2021], Theorem 12.21 (ii), in the case of an infinite positive mean: the intensity
seen from `t` converges vaguely to `0`. -/
private theorem nodeInf_tendstoVaguely_occupationIntensity_of_extMean_top
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean = ⊤) :
    Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  have hzero : (max μ.extMean⁻¹ 0).toENNReal = 0 := by
    rw [hm]
    simp
  rw [hzero, zero_smul]
  intro f hf_cont hf_comp hf_nn
  have hlim := nodeInf_lintegral_futureFrom_occupationIntensity_tendsto_zero hX hna hmean hm
    f hf_cont hf_comp hf_nn
  simpa using hlim

/-! ### Public targets -/

/-- [kallenberg2021], Theorem 12.21 (i), for a mean `m ∈ [-∞, 0)` or `m = ∞`. -/
theorem tendstoVaguelyInDistribution_occupationMeasure_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hm : μ.extMean < 0 ∨ μ.extMean = ⊤) :
    TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ (occupationMeasure X ω).futureFrom t) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  rcases hm with hneg | htop
  · exact node_tendstoVaguelyInDistribution_occupationMeasure_zero_of_extMean_neg
      hX hna hmean hneg
  · exact nodeInf_tendstoVaguelyInDistribution_zero_of_extMean_top hX hna hmean htop

/-- [kallenberg2021], Theorem 12.21 (ii), for every mean `m ∈ [-∞, ∞] \ {0}`. For a mean in `(0, ∞)`
it follows from (i) and uniform integrability. -/
theorem tendstoVaguely_occupationIntensity
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic)
    (hmean : ∫⁻ x, ENNReal.ofReal x ∂μ ≠ ∞ ∨ ∫⁻ x, ENNReal.ofReal (-x) ∂μ ≠ ∞)
    (hne : μ.extMean ≠ 0) :
    Measure.TendstoVaguely (fun t : ℝ ↦ (occupationIntensity X P).futureFrom t) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  have hμprob : IsProbabilityMeasure μ :=
    hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  rcases lt_trichotomy μ.extMean 0 with hneg | hzero | hpos
  · exact node_tendstoVaguely_occupationIntensity_of_extMean_neg hX hna hmean hne hneg
  · exact absurd hzero hne
  · by_cases htop : μ.extMean = ⊤
    · exact nodeInf_tendstoVaguely_occupationIntensity_of_extMean_top hX hna hmean htop
    · obtain ⟨hint, hposInt⟩ :=
        nodeInf_integrable_and_pos_of_extMean_pos_finite μ hpos htop
      obtain ⟨_, _, _, _, hDelayProb, _⟩ :=
        Kallenberg.Internal.Renewal.ladderHeightLaw_spec hint hposInt
      let nodeInfDelayProb : IsProbabilityMeasure μ.ladderHeightLaw.equilibriumDelay := hDelayProb
      obtain ⟨Ω', m', P', Y, hP', _, hY⟩ :=
        Kallenberg.Internal.Renewal.exists_isRandomWalkFrom μ μ.ladderHeightLaw.equilibriumDelay
      let nodeInfP'Prob : IsProbabilityMeasure P' := hP'
      have hdist := tendstoVaguelyInDistribution_occupationMeasure hX hna hint hposInt hY
      exact node_tendstoVaguely_occupationIntensity_of_tendstoVaguelyInDistribution
        hX hna hmean hne hint hposInt hY hdist
