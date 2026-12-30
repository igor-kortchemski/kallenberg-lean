/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonProductTailBound
public import Kallenberg.Internal.PointProcesses.PoissonProductDecoupling
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.PiSystem
public import Kallenberg.Internal.PointProcesses.FiniteKernelProductIntegral
public import Kallenberg.Internal.PointProcesses.TruncMarginalEstimate
public import Kallenberg.Internal.PointProcesses.PoissonReductionMarginal

/-! # Auxiliary results ([kallenberg2021], 15.21)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DoublePoissonIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- The column version of `tendsto_lintegral_oneSubExpNeg_rows`, obtained by swapping the two
coordinates and the two processes. -/
private lemma tendsto_lintegral_oneSubExpNeg_cols
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {η : Ω → Measure T}
    {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {g : S × T → ℝ≥0∞} (hg : Measurable g) {B : Set T} (hB : MeasurableSet B) (hBfin : ν B < ∞)
    (hKfin : ∀ᵐ t ∂ν, t ∈ B → ∀ᵐ ω ∂P, ∫⁻ s, g (s, t) ∂ξ ω < ∞) :
    Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∫⁻ z, (Set.univ ×ˢ B).indicator g z ∂(ξ ω).prod (η ω)) ∂P)
      atTop (𝓝 0) := by
  let g' : T × S → ℝ≥0∞ := fun z => g (z.2, z.1)
  have hg' : Measurable g' := hg.comp measurable_swap
  have h := tendsto_lintegral_oneSubExpNeg_rows hη hξ hind.symm hg' hB hBfin hKfin
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
    ae_sigmaFinite_of_isPoissonProcess hη] with ω hξω hηω
  let _ : SigmaFinite (ξ ω) := hξω
  let _ : SigmaFinite (η ω) := hηω
  congr 2
  have hswap := lintegral_prod_swap (μ := ξ ω) (ν := η ω)
    (f := fun z : S × T => (Set.univ ×ˢ B).indicator g z)
  -- hswap : ∫ z, f z.swap ∂η.prod ξ = ∫ z, f z ∂ξ.prod η
  have hfun : (fun z : T × S => (B ×ˢ Set.univ).indicator g' z) =
      fun z : T × S => (Set.univ ×ˢ B).indicator g z.swap := by
    funext z
    by_cases hz : z.1 ∈ B
    · have hz' : z.swap ∈ Set.univ ×ˢ B := ⟨trivial, hz⟩
      have hz2 : z ∈ B ×ˢ Set.univ := ⟨hz, trivial⟩
      rw [Set.indicator_of_mem hz2, Set.indicator_of_mem hz']
      rfl
    · have hz' : z.swap ∉ Set.univ ×ˢ B := by
        simp [Set.mem_prod, hz]
      have hz2 : z ∉ B ×ˢ Set.univ := by
        simp [Set.mem_prod, hz]
      rw [Set.indicator_of_notMem hz2, Set.indicator_of_notMem hz']
  rw [hfun]
  exact hswap

/-- Step for `ae_lintegral_prod_lt_top_iff_of_intensities`: the conditions are sufficient. -/
private lemma ae_lintegral_prod_lt_top_of_intensities_suff
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {f : S × T → ℝ≥0} (hf : Measurable f)
    (hB : (∀ᵐ s ∂μ, truncMarginalFst ν (fun z => (f z : ℝ≥0∞)) s < ∞) ∧
      (∀ᵐ t ∂ν, truncMarginalSnd μ (fun z => (f z : ℝ≥0∞)) t < ∞) ∧
      (μ {s | 1 < truncMarginalFst ν (fun z => (f z : ℝ≥0∞)) s} < ∞ ∧
        ν {t | 1 < truncMarginalSnd μ (fun z => (f z : ℝ≥0∞)) t} < ∞) ∧
      ∫⁻ z in {z : S × T | max (truncMarginalFst ν (fun z => (f z : ℝ≥0∞)) z.1)
        (truncMarginalSnd μ (fun z => (f z : ℝ≥0∞)) z.2) ≤ 1},
        min (f z : ℝ≥0∞) 1 ∂μ.prod ν < ∞) :
    ∀ᵐ ω ∂P, ∫⁻ z, (f z : ℝ≥0∞) ∂(ξ ω).prod (η ω) < ∞ := by
  classical
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let _ : SigmaFinite ν := hη.sigmaFinite
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let F : S × T → ℝ≥0∞ := fun z => (f z : ℝ≥0∞)
  let g : S × T → ℝ≥0∞ := fun z => min (F z) 1
  let f₁ : S → ℝ≥0∞ := truncMarginalFst ν F
  let f₂ : T → ℝ≥0∞ := truncMarginalSnd μ F
  have hF_meas : Measurable F := measurable_coe_nnreal_ennreal.comp hf
  have hg : Measurable g := hF_meas.min measurable_const
  have hf₁_meas : Measurable f₁ := measurable_truncMarginalFst hF_meas
  have hf₂_meas : Measurable f₂ := measurable_truncMarginalSnd hF_meas
  have hf₁_eq : ∀ s, f₁ s = ∫⁻ t, g (s, t) ∂ν := by
    intro s; simp [f₁, g, F, truncMarginalFst]
  have hf₂_eq : ∀ t, f₂ t = ∫⁻ s, g (s, t) ∂μ := by
    intro t; simp [f₂, g, F, truncMarginalSnd]
  rcases hB with ⟨hf₁fin, hf₂fin, ⟨hH1fin, hH2fin⟩, hRfin⟩
  let H₁ : Set S := {s | 1 < f₁ s}
  let H₂ : Set T := {t | 1 < f₂ t}
  let R : Set (S × T) := {z | max (f₁ z.1) (f₂ z.2) ≤ 1}
  have hH₁_meas : MeasurableSet H₁ := measurableSet_lt measurable_const hf₁_meas
  have hH₂_meas : MeasurableSet H₂ := measurableSet_lt measurable_const hf₂_meas
  have hR_meas : MeasurableSet R :=
    measurableSet_le ((hf₁_meas.comp measurable_fst).max (hf₂_meas.comp measurable_snd))
      measurable_const
  let gR : S × T → ℝ≥0∞ := R.indicator g
  let g1 : S × T → ℝ≥0∞ := (H₁ ×ˢ Set.univ).indicator g
  let g2 : S × T → ℝ≥0∞ := (Set.univ ×ˢ H₂).indicator g
  have hgR : Measurable gR := hg.indicator hR_meas
  have hg1 : Measurable g1 := hg.indicator (hH₁_meas.prod MeasurableSet.univ)
  have hg2 : Measurable g2 := hg.indicator (MeasurableSet.univ.prod hH₂_meas)
  let X : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, g z ∂(ξ ω).prod (η ω)
  let XR : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, gR z ∂(ξ ω).prod (η ω)
  let X1 : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, g1 z ∂(ξ ω).prod (η ω)
  let X2 : Ω → ℝ≥0∞ := fun ω => ∫⁻ z, g2 z ∂(ξ ω).prod (η ω)
  have hX_meas : AEMeasurable X P :=
    aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hg
  have hXR_meas : AEMeasurable XR P :=
    aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hgR
  have hX1_meas : AEMeasurable X1 P :=
    aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hg1
  have hX2_meas : AEMeasurable X2 P :=
    aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hg2
  have hdecomp : ∀ z : S × T, g z ≤ gR z + g1 z + g2 z := by
    intro z
    by_cases hzR : z ∈ R
    · rw [show gR z = g z from Set.indicator_of_mem hzR _]
      exact le_trans (le_add_right le_rfl) (le_add_right le_rfl)
    · have hmax : 1 < max (f₁ z.1) (f₂ z.2) := lt_of_not_ge hzR
      have hRz : z ∉ R := hzR
      have hgR0 : gR z = 0 := Set.indicator_of_notMem hRz _
      rw [hgR0]
      rw [lt_max_iff] at hmax
      rcases hmax with h1 | h2
      · have hmem : z ∈ H₁ ×ˢ Set.univ := ⟨h1, trivial⟩
        rw [show g1 z = g z from Set.indicator_of_mem hmem _]
        rw [zero_add]
        exact le_self_add
      · have hmem : z ∈ Set.univ ×ˢ H₂ := ⟨trivial, h2⟩
        rw [show g2 z = g z from Set.indicator_of_mem hmem _]
        rw [zero_add]
        exact self_le_add_left _ _
  have hX_le : ∀ ω, X ω ≤ XR ω + X1 ω + X2 ω := by
    intro ω
    have h := lintegral_mono (μ := (ξ ω).prod (η ω)) hdecomp
    have hsum : ∫⁻ z, (gR z + g1 z + g2 z) ∂(ξ ω).prod (η ω) =
        XR ω + X1 ω + X2 ω := by
      rw [lintegral_add_left (μ := (ξ ω).prod (η ω))
          (f := fun z => gR z + g1 z) (g := g2) (hgR.add hg1),
        lintegral_add_left (μ := (ξ ω).prod (η ω))
          (f := gR) (g := g1) hgR]
    exact h.trans_eq hsum
  have hHfin_rows : ∀ᵐ s ∂μ, s ∈ H₁ → ∀ᵐ ω ∂P, ∫⁻ t, g (s, t) ∂η ω < ∞ := by
    filter_upwards [hf₁fin] with s hs hmem
    have hgs : Measurable (fun t : T => g (s, t)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    exact ae_lintegral_poisson_lt_top hη hgs (by rw [← hf₁_eq s]; exact hs)
  have hKfin_cols : ∀ᵐ t ∂ν, t ∈ H₂ → ∀ᵐ ω ∂P, ∫⁻ s, g (s, t) ∂ξ ω < ∞ := by
    filter_upwards [hf₂fin] with t ht hmem
    have hgt : Measurable (fun s : S => g (s, t)) :=
      hg.comp (measurable_id.prodMk measurable_const)
    exact ae_lintegral_poisson_lt_top hξ hgt (by rw [← hf₂_eq t]; exact ht)
  have hXR_fin : ∀ᵐ ω ∂P, XR ω < ∞ := by
    have hE : ∫⁻ ω, XR ω ∂P = ∫⁻ z, gR z ∂μ.prod ν :=
      lintegral_lintegral_prod_poisson hξ hη hind hgR
    have hfin : ∫⁻ z, gR z ∂μ.prod ν < ∞ := by
      have hind_eq : ∫⁻ z, gR z ∂μ.prod ν = ∫⁻ z in R, g z ∂μ.prod ν := by
        rw [show gR = R.indicator g from rfl, lintegral_indicator hR_meas]
      rw [hind_eq]
      simpa [g, F, R, f₁, f₂] using hRfin
    exact ae_lt_top' hXR_meas (by rw [hE]; exact hfin.ne)
  have hXR_tendsto : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
      ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * XR ω) ∂P) atTop (𝓝 0) := by
    have hlim := tendsto_lintegral_oneSubExpNeg_inv_mul hXR_meas
    have hP0 : P {ω | XR ω = ∞} = 0 := by
      have hae := hXR_fin
      rw [ae_iff] at hae
      simpa [not_lt] using hae
    simpa [hP0] using hlim
  have hX1_tendsto := tendsto_lintegral_oneSubExpNeg_rows hξ hη hind hg hH₁_meas
    hH1fin hHfin_rows
  have hX2_tendsto := tendsto_lintegral_oneSubExpNeg_cols hξ hη hind hg hH₂_meas
    hH2fin hKfin_cols
  have hψ_meas : ∀ (Y : Ω → ℝ≥0∞), AEMeasurable Y P →
      ∀ n, AEMeasurable (fun ω => ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * Y ω)) P := by
    intro Y hY n
    exact (measurable_oneSubExpNeg.comp
      (measurable_const.mul measurable_id)).comp_aemeasurable hY
  have hle_int : ∀ n : ℕ, ∫⁻ ω, ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X ω) ∂P ≤
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * XR ω) ∂P) +
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X1 ω) ∂P) +
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X2 ω) ∂P) := by
    intro n
    let t : ℝ≥0∞ := (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
    have hpoint : ∀ ω, ENNReal.oneSubExpNeg (t * X ω) ≤
        ENNReal.oneSubExpNeg (t * XR ω) + ENNReal.oneSubExpNeg (t * X1 ω) +
          ENNReal.oneSubExpNeg (t * X2 ω) := by
      intro ω
      have h1 : t * X ω ≤ t * (XR ω + X1 ω + X2 ω) := by
        gcongr
        exact hX_le ω
      have h2 : t * (XR ω + X1 ω + X2 ω) = t * XR ω + t * X1 ω + t * X2 ω := by
        rw [mul_add, mul_add]
      have h3 := oneSubExpNeg_mono (h1.trans_eq h2)
      calc
        ENNReal.oneSubExpNeg (t * X ω)
          ≤ ENNReal.oneSubExpNeg (t * XR ω + t * X1 ω + t * X2 ω) := h3
        _ = ENNReal.oneSubExpNeg ((t * XR ω + t * X1 ω) + t * X2 ω) := by rw [add_assoc]
        _ ≤ ENNReal.oneSubExpNeg (t * XR ω + t * X1 ω) + ENNReal.oneSubExpNeg (t * X2 ω) :=
            oneSubExpNeg_add_le _ _
        _ ≤ (ENNReal.oneSubExpNeg (t * XR ω) + ENNReal.oneSubExpNeg (t * X1 ω)) +
              ENNReal.oneSubExpNeg (t * X2 ω) :=
            add_le_add (oneSubExpNeg_add_le _ _) le_rfl
    calc
      ∫⁻ ω, ENNReal.oneSubExpNeg (t * X ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.oneSubExpNeg (t * XR ω) + ENNReal.oneSubExpNeg (t * X1 ω) +
            ENNReal.oneSubExpNeg (t * X2 ω)) ∂P := lintegral_mono hpoint
      _ = (∫⁻ ω, ENNReal.oneSubExpNeg (t * XR ω) ∂P) +
            (∫⁻ ω, ENNReal.oneSubExpNeg (t * X1 ω) ∂P) +
            (∫⁻ ω, ENNReal.oneSubExpNeg (t * X2 ω) ∂P) := by
          rw [lintegral_add_left' (μ := P)
              (f := fun ω => ENNReal.oneSubExpNeg (t * XR ω) +
                ENNReal.oneSubExpNeg (t * X1 ω))
              (g := fun ω => ENNReal.oneSubExpNeg (t * X2 ω))
              ((hψ_meas XR hXR_meas n).add (hψ_meas X1 hX1_meas n)),
            lintegral_add_left' (μ := P)
              (f := fun ω => ENNReal.oneSubExpNeg (t * XR ω))
              (g := fun ω => ENNReal.oneSubExpNeg (t * X1 ω))
              (hψ_meas XR hXR_meas n)]
  have hS_tendsto : Tendsto (fun n : ℕ =>
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * XR ω) ∂P) +
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X1 ω) ∂P) +
      (∫⁻ ω, ENNReal.oneSubExpNeg ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X2 ω) ∂P)) atTop (𝓝 0) := by
    have hX1' : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X1 ω) ∂P) atTop (𝓝 0) := by
      simpa [X1] using hX1_tendsto
    have hX2' : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
        ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X2 ω) ∂P) atTop (𝓝 0) := by
      simpa [X2] using hX2_tendsto
    simpa using (hXR_tendsto.add hX1').add hX2'
  have hT_tendsto : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.oneSubExpNeg
      ((((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * X ω) ∂P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hS_tendsto
      (Filter.Eventually.of_forall fun _ => bot_le) (Filter.Eventually.of_forall hle_int)
  have hXfin : ∀ᵐ ω ∂P, X ω < ∞ := by
    have hlim := tendsto_lintegral_oneSubExpNeg_inv_mul hX_meas
    have hP0 : P {ω | X ω = ∞} = 0 := tendsto_nhds_unique hlim hT_tendsto
    rw [ae_iff]
    simpa [not_lt] using hP0
  have hmin_iff := ae_lintegral_prod_lt_top_iff_min hξ hη hf
  exact (by
    simpa [X, g, F] using hmin_iff.mpr hXfin)

/-! ### Necessity of the three conditions -/

private lemma oneSubExpNeg_pos {x : ℝ≥0∞} (hx : 0 < x) : 0 < ENNReal.oneSubExpNeg x := by
  rw [pos_iff_ne_zero]
  intro h0
  have h := min_le_two_mul_oneSubExpNeg x
  rw [h0, mul_zero] at h
  exact absurd h (not_le_of_gt (lt_min hx one_pos))

/-- An almost surely finite random variable has arbitrarily small tails. -/
private lemma exists_nat_measure_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hfin : ∀ᵐ ω ∂P, X ω < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ K : ℕ, P {ω | (K : ℝ≥0∞) < X ω} < ε := by
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun K : ℕ => {ω | (K : ℝ≥0∞) < X ω})
    (fun K => nullMeasurableSet_lt aemeasurable_const hX)
    (fun i j hij ω (hω : (j : ℝ≥0∞) < X ω) =>
      lt_of_le_of_lt (by exact_mod_cast hij : (i : ℝ≥0∞) ≤ j) hω)
    ⟨0, measure_ne_top _ _⟩
  have hzero : P (⋂ K : ℕ, {ω | (K : ℝ≥0∞) < X ω}) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hfin)
    intro ω hω hlt
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
    exact lt_asymm hn (Set.mem_iInter.1 hω n)
  rw [hzero] at h
  exact (h.eventually (Iio_mem_nhds hε)).exists

/-- Necessity of the conditions on the rows: if `ξ η g` is almost surely finite and `g ≤ 1`, then
the first marginal of `g` is finite almost everywhere, and it exceeds `1` on a set of finite measure
only. -/
private lemma rows_of_ae_lintegral_prod_lt_top
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {g : S × T → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ z, g z ≤ 1)
    (hX : ∀ᵐ ω ∂P, ∫⁻ z, g z ∂(ξ ω).prod (η ω) < ∞) :
    (∀ᵐ s ∂μ, ∫⁻ t, g (s, t) ∂ν < ∞) ∧ μ {s | 1 < ∫⁻ t, g (s, t) ∂ν} < ∞ := by
  classical
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let _ : SigmaFinite ν := hη.sigmaFinite
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let c : ℕ → ℝ≥0∞ := fun n => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  let H : Ω × S → ℝ≥0∞ := fun p => ∫⁻ t, g (p.2, t) ∂finiteKernelOnMeasure ν (η p.1)
  have hH : Measurable H := measurable_joint_row_finiteKernel hη.measurable hg
  have hψH : ∀ a : ℝ≥0∞, Measurable fun p => ENNReal.oneSubExpNeg (a * H p) := fun a =>
    measurable_oneSubExpNeg.comp (measurable_const.mul hH)
  have hgood : ∀ᵐ ω ∂P, finiteKernelOnMeasure ν (η ω) = η ω := by
    filter_upwards [ae_of_ae_map hη.measurable.aemeasurable
      (ae_mem_finiteOnSets_of_isPoissonProcess hη.sigmaFinite hη)] with ω hω
    exact finiteKernelOnMeasure_apply ν hω
  have hgs : ∀ s, Measurable fun t => g (s, t) := fun s =>
    hg.comp (measurable_const.prodMk measurable_id)
  let f₁ : S → ℝ≥0∞ := fun s => ∫⁻ t, g (s, t) ∂ν
  have hf₁ : Measurable f₁ := Measurable.lintegral_prod_right' (ν := ν) (f := g) hg
  -- the law of one row
  have hrow : ∀ (a : ℝ≥0∞) (s : S), ∫⁻ ω, ENNReal.oneSubExpNeg (a * H (ω, s)) ∂P =
      ENNReal.oneSubExpNeg (∫⁻ t, ENNReal.oneSubExpNeg (a * g (s, t)) ∂ν) := by
    intro a s
    rw [← lintegral_oneSubExpNeg_poisson hη ((hgs s).const_mul a)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood] with ω hω
    simp only [H, hω]
    rw [lintegral_const_mul a (hgs s)]
  have hrow_ge : ∀ (a : ℝ≥0∞) (s : S), a ≤ 1 → ENNReal.oneSubExpNeg (a * f₁ s / 2) ≤
      ∫⁻ ω, ENNReal.oneSubExpNeg (a * H (ω, s)) ∂P := by
    intro a s ha
    rw [hrow]
    refine oneSubExpNeg_mono ?_
    refine ENNReal.div_le_of_le_mul' ?_
    have hm : Measurable fun t => ENNReal.oneSubExpNeg (a * g (s, t)) :=
      measurable_oneSubExpNeg.comp ((hgs s).const_mul a)
    rw [← lintegral_const_mul a (hgs s), ← lintegral_const_mul 2 hm]
    refine lintegral_mono fun t => ?_
    have h := min_le_two_mul_oneSubExpNeg (a * g (s, t))
    rwa [min_eq_left (mul_le_one' ha (hg1 _))] at h
  -- the mixed `ψ` expectations tend to zero
  have hlim : Tendsto (fun n => ∫⁻ ω, ENNReal.oneSubExpNeg
      (∫⁻ s, ENNReal.oneSubExpNeg (c n * H (ω, s)) ∂μ) ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_oneSubExpNeg_inv_mul
      (aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hg)
    have hP0 : P {ω | ∫⁻ z, g z ∂(ξ ω).prod (η ω) = ∞} = 0 := by
      rw [ae_iff] at hX
      simpa [not_lt] using hX
    rw [hP0] at h
    refine h.congr fun n => ?_
    have hcond := lintegral_oneSubExpNeg_prod_poisson hξ hη hind (hg.const_mul (c n))
    simp only [lintegral_const_mul (c n) hg] at hcond
    refine hcond.trans (lintegral_congr_ae ?_)
    filter_upwards [hgood] with ω hω
    simp only [H, hω]
    congr 1
    refine lintegral_congr fun s => ?_
    rw [lintegral_const_mul (c n) (hgs s)]
  have hc1 : ∀ n, c n ≤ 1 := fun n => by
    simp only [c]
    rw [ENNReal.inv_le_one]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hc0 : ∀ n, c n ≠ 0 := fun n => ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  constructor
  · -- finiteness almost everywhere
    let A : Set S := {s | f₁ s = ∞}
    have hA : MeasurableSet A := hf₁ (measurableSet_singleton ∞)
    have hAinf : ∀ s, ∀ᵐ ω ∂P, s ∈ A → H (ω, s) = ∞ := by
      intro s
      by_cases hs : s ∈ A
      · have hHs : Measurable fun ω => H (ω, s) := hH.comp (measurable_id.prodMk measurable_const)
        have h := tendsto_lintegral_oneSubExpNeg_inv_mul (P := P) hHs.aemeasurable
        have hone : ∀ n : ℕ, 1 ≤ ∫⁻ ω, ENNReal.oneSubExpNeg (c n * H (ω, s)) ∂P := by
          intro n
          have h1 := hrow_ge (c n) s (hc1 n)
          have hs' : f₁ s = ∞ := hs
          rw [hs', ENNReal.mul_top (hc0 n), ENNReal.top_div_of_ne_top (by simp),
            oneSubExpNeg_spec.2] at h1
          exact h1
        have hge : 1 ≤ P {ω | H (ω, s) = ∞} := ge_of_tendsto' h hone
        have h1 : ∀ᵐ ω ∂P, H (ω, s) = ∞ :=
          (mem_ae_iff_prob_eq_one (hHs (measurableSet_singleton ∞))).2
            (le_antisymm prob_le_one hge)
        filter_upwards [h1] with ω hω _ using hω
      · exact Filter.Eventually.of_forall fun ω h => absurd h hs
    have hmeas : MeasurableSet {x : S × Ω | x.1 ∈ A → H (x.2, x.1) = ∞} :=
      MeasurableSet.imp (measurable_fst hA)
        ((hH.comp measurable_swap) (measurableSet_singleton ∞))
    have hAω : ∀ᵐ ω ∂P, ∀ᵐ s ∂μ, s ∈ A → H (ω, s) = ∞ :=
      (Measure.ae_ae_comm (p := fun s ω => s ∈ A → H (ω, s) = ∞) hmeas).1
        (Filter.Eventually.of_forall hAinf)
    have hle : ENNReal.oneSubExpNeg (μ A) ≤ 0 := by
      refine ge_of_tendsto' hlim fun n => ?_
      calc ENNReal.oneSubExpNeg (μ A) = ∫⁻ _ : Ω, ENNReal.oneSubExpNeg (μ A) ∂P := by simp
        _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hAω] with ω hω
          refine oneSubExpNeg_mono ?_
          rw [← lintegral_indicator_one hA]
          refine lintegral_mono_ae ?_
          filter_upwards [hω] with s hs
          by_cases hsA : s ∈ A
          · rw [hs hsA, ENNReal.mul_top (hc0 n), oneSubExpNeg_spec.2]
            simp [hsA]
          · simp [hsA]
    have hμA : μ A = 0 := by
      by_contra hne
      exact absurd hle (not_le_of_gt (oneSubExpNeg_pos (pos_iff_ne_zero.2 hne)))
    rw [ae_iff]
    simpa [A, f₁, not_lt] using hμA
  · -- the set of high rows has finite measure
    let Y : Ω → ℝ≥0∞ := fun ω => ∫⁻ s, ENNReal.oneSubExpNeg (H (ω, s)) ∂μ
    have hψH1 : Measurable fun p => ENNReal.oneSubExpNeg (H p) :=
      measurable_oneSubExpNeg.comp hH
    have hY : Measurable Y := Measurable.lintegral_prod_right' (ν := μ) hψH1
    have hYfin : ∀ᵐ ω ∂P, Y ω < ∞ := by
      have hset : MeasurableSet {ω | Y ω = ∞} := hY (measurableSet_singleton ∞)
      have hle : P {ω | Y ω = ∞} ≤ 0 := by
        refine ge_of_tendsto' hlim fun n => ?_
        rw [← lintegral_indicator_one hset]
        refine lintegral_mono fun ω => ?_
        by_cases hω : Y ω = ∞
        · have htop : ∫⁻ s, ENNReal.oneSubExpNeg (c n * H (ω, s)) ∂μ = ∞ := by
            have hms : Measurable fun s => ENNReal.oneSubExpNeg (c n * H (ω, s)) :=
              (hψH (c n)).comp (measurable_const.prodMk measurable_id)
            have hbound : Y ω ≤ ((n + 1 : ℕ) : ℝ≥0∞) *
                ∫⁻ s, ENNReal.oneSubExpNeg (c n * H (ω, s)) ∂μ := by
              rw [← lintegral_const_mul _ hms]
              refine lintegral_mono fun s => ?_
              have h := oneSubExpNeg_nsmul_le (n + 1) (c n * H (ω, s))
              rwa [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (ENNReal.natCast_ne_top _),
                one_mul] at h
            rw [hω, top_le_iff] at hbound
            by_contra hne
            exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hne hbound
          rw [htop, oneSubExpNeg_spec.2]
          simp [hω]
        · simp [hω]
      rw [ae_iff]
      simpa [not_lt] using hle
    let D : Set S := {s | 1 < f₁ s}
    have hD : MeasurableSet D := measurableSet_lt measurable_const hf₁
    let q : ℝ≥0∞ := ENNReal.oneSubExpNeg (1 / 2)
    have hq0 : 0 < q := oneSubExpNeg_pos (by simp)
    have hqtop : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (oneSubExpNeg_le_one _)
    have hq2 : 0 < q / 2 := ENNReal.half_pos hq0.ne'
    obtain ⟨K, hK⟩ := exists_nat_measure_lt hY.aemeasurable hYfin hq2
    let Dn : ℕ → Set S := fun n => D ∩ spanningSets μ n
    have hDn : ∀ n, MeasurableSet (Dn n) := fun n => hD.inter (measurableSet_spanningSets μ n)
    have hDnfin : ∀ n, μ (Dn n) ≠ ∞ := fun n =>
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top μ n)).ne
    have hbd : ∀ n, μ (Dn n) ≤ K / (q / 2) := by
      intro n
      have hlow : q * μ (Dn n) ≤
          ∫⁻ ω, ∫⁻ s in Dn n, ENNReal.oneSubExpNeg (H (ω, s)) ∂μ ∂P := by
        rw [lintegral_lintegral_swap (f := fun ω s => ENNReal.oneSubExpNeg (H (ω, s)))
          hψH1.aemeasurable, ← setLIntegral_const]
        refine setLIntegral_mono' (hDn n) fun s hs => ?_
        have hs1 : 1 < f₁ s := hs.1
        have h := hrow_ge 1 s le_rfl
        simp only [one_mul] at h
        refine le_trans (oneSubExpNeg_mono ?_) h
        exact ENNReal.div_le_div_right hs1.le 2
      have hset : MeasurableSet {ω | (K : ℝ≥0∞) < Y ω} := measurableSet_lt measurable_const hY
      have hup : ∫⁻ ω, ∫⁻ s in Dn n, ENNReal.oneSubExpNeg (H (ω, s)) ∂μ ∂P ≤
          K + μ (Dn n) * (q / 2) := by
        calc ∫⁻ ω, ∫⁻ s in Dn n, ENNReal.oneSubExpNeg (H (ω, s)) ∂μ ∂P
            ≤ ∫⁻ ω, ((K : ℝ≥0∞) +
                {ω | (K : ℝ≥0∞) < Y ω}.indicator (fun _ => μ (Dn n)) ω) ∂P := by
              refine lintegral_mono fun ω => ?_
              by_cases hω : (K : ℝ≥0∞) < Y ω
              · have h1 : ∫⁻ s in Dn n, ENNReal.oneSubExpNeg (H (ω, s)) ∂μ ≤ μ (Dn n) := by
                  rw [← setLIntegral_one]
                  exact lintegral_mono fun s => oneSubExpNeg_le_one _
                rw [Set.indicator_of_mem (show ω ∈ {ω | (K : ℝ≥0∞) < Y ω} from hω)]
                exact h1.trans le_add_self
              · exact ((setLIntegral_le_lintegral _ _).trans (not_lt.1 hω)).trans le_self_add
          _ = K + μ (Dn n) * P {ω | (K : ℝ≥0∞) < Y ω} := by
              rw [lintegral_add_left measurable_const, lintegral_indicator hset,
                setLIntegral_const]
              simp
          _ ≤ K + μ (Dn n) * (q / 2) := by gcongr
      have hsum := hlow.trans hup
      rw [← ENNReal.add_halves q, add_mul, ENNReal.add_halves q, mul_comm (μ (Dn n))] at hsum
      have hcancel := (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top (ENNReal.div_ne_top hqtop (by simp)) (hDnfin n))).1 hsum
      rw [ENNReal.le_div_iff_mul_le (Or.inl hq2.ne')
        (Or.inl (ENNReal.div_ne_top hqtop (by simp))), mul_comm]
      exact hcancel
    have hDeq : D = ⋃ n, Dn n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hmono : Monotone Dn := fun i j hij =>
      Set.inter_subset_inter_right _ (monotone_spanningSets μ hij)
    change μ D < ∞
    rw [hDeq, hmono.measure_iUnion]
    exact lt_of_le_of_lt (iSup_le hbd)
      (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hq2.ne')

/-- Necessity of the third condition: if `ξ η g` is almost surely finite and `g ≤ 1`, then `g` is
integrable over the pairs whose two marginals are at most `1`. -/
private lemma setLIntegral_low_lt_top_of_ae_lintegral_prod_lt_top
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {g : S × T → ℝ≥0∞} (hg : Measurable g) (hg1 : ∀ z, g z ≤ 1)
    (hX : ∀ᵐ ω ∂P, ∫⁻ z, g z ∂(ξ ω).prod (η ω) < ∞) :
    ∫⁻ z in {z : S × T | max (∫⁻ t, g (z.1, t) ∂ν) (∫⁻ s, g (s, z.2) ∂μ) ≤ 1}, g z ∂μ.prod ν
      < ∞ := by
  classical
  let _ : SigmaFinite μ := hξ.sigmaFinite
  let _ : SigmaFinite ν := hη.sigmaFinite
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let R : Set (S × T) := {z | max (∫⁻ t, g (z.1, t) ∂ν) (∫⁻ s, g (s, z.2) ∂μ) ≤ 1}
  have hR : MeasurableSet R :=
    measurableSet_le (((Measurable.lintegral_prod_right' (ν := ν) (f := g) hg).comp
      measurable_fst).max ((Measurable.lintegral_prod_left' (μ := μ) (f := g) hg).comp
      measurable_snd)) measurable_const
  let E : ℕ → Set (S × T) := fun n => R ∩ (spanningSets μ n ×ˢ spanningSets ν n)
  have hE : ∀ n, MeasurableSet (E n) := fun n =>
    hR.inter ((measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n))
  have hEmono : Monotone E := fun i j hij => Set.inter_subset_inter_right _
    (Set.prod_mono (monotone_spanningSets μ hij) (monotone_spanningSets ν hij))
  have hEeq : R = ⋃ n, E n := by
    have huniv : (⋃ n, spanningSets μ n ×ˢ spanningSets ν n) = Set.univ := by
      rw [Set.iUnion_prod_of_monotone (monotone_spanningSets μ) (monotone_spanningSets ν),
        iUnion_spanningSets, iUnion_spanningSets, Set.univ_prod_univ]
    rw [← Set.inter_iUnion, huniv, Set.inter_univ]
  have hε : 0 < ENNReal.oneSubExpNeg 1 / 8 :=
    ENNReal.div_pos (oneSubExpNeg_pos one_pos).ne' (by simp)
  obtain ⟨K, hK⟩ := exists_nat_measure_lt
    (aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη hg) hX hε
  have hbd : ∀ n, ∫⁻ z in E n, g z ∂μ.prod ν ≤ 2 * max (K : ℝ≥0∞) 1 := by
    intro n
    let u : S × T → ℝ≥0∞ := (E n).indicator g
    have hu : Measurable u := hg.indicator (hE n)
    have hug : ∀ z, u z ≤ g z := fun z => Set.indicator_le_self _ _ z
    have hu1 : ∀ z, u z ≤ 1 := fun z => (hug z).trans (hg1 z)
    have hint : ∫⁻ z in E n, g z ∂μ.prod ν = ∫⁻ z, u z ∂μ.prod ν :=
      (lintegral_indicator (hE n) g).symm
    rw [hint]
    have hufin : ∫⁻ z, u z ∂μ.prod ν < ∞ := by
      rw [← hint]
      calc ∫⁻ z in E n, g z ∂μ.prod ν ≤ ∫⁻ _ in E n, 1 ∂μ.prod ν := lintegral_mono hg1
        _ = (μ.prod ν) (E n) := setLIntegral_one _
        _ ≤ (μ.prod ν) (spanningSets μ n ×ˢ spanningSets ν n) :=
            measure_mono Set.inter_subset_right
        _ = μ (spanningSets μ n) * ν (spanningSets ν n) := Measure.prod_prod _ _
        _ < ∞ := ENNReal.mul_lt_top (measure_spanningSets_lt_top μ n)
            (measure_spanningSets_lt_top ν n)
    have hs1 : essSup (fun s => ∫⁻ t, u (s, t) ∂ν) μ ≤ 1 := by
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun s => ?_)
      change ∫⁻ t, u (s, t) ∂ν ≤ 1
      by_cases hs : ∫⁻ t, g (s, t) ∂ν ≤ 1
      · exact (lintegral_mono fun t => hug (s, t)).trans hs
      · have hz : ∀ t, u (s, t) = 0 := fun t =>
          Set.indicator_of_notMem (fun hmem => hs ((le_max_left _ _).trans hmem.1)) _
        simp [hz]
    have hs2 : essSup (fun t => ∫⁻ s, u (s, t) ∂μ) ν ≤ 1 := by
      refine essSup_le_of_ae_le 1 (Filter.Eventually.of_forall fun t => ?_)
      change ∫⁻ s, u (s, t) ∂μ ≤ 1
      by_cases ht : ∫⁻ s, g (s, t) ∂μ ≤ 1
      · exact (lintegral_mono fun s => hug (s, t)).trans ht
      · have hz : ∀ s, u (s, t) = 0 := fun s =>
          Set.indicator_of_notMem (fun hmem => ht ((le_max_right _ _).trans hmem.1)) _
        simp [hz]
    by_contra hnot
    have hlt : 2 * max (K : ℝ≥0∞) 1 < ∫⁻ z, u z ∂μ.prod ν := not_le.1 hnot
    have hhalf : max (K : ℝ≥0∞) 1 ≤ (∫⁻ z, u z ∂μ.prod ν) / 2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), mul_comm]
      exact hlt.le
    have htail := oneSubExpNeg_div_le_measure_lintegral_prod_gt hξ hη hind hu hu1 hufin
    have hden : (1 : ℝ≥0∞) + max (essSup (fun s => ∫⁻ t, u (s, t) ∂ν) μ)
        (essSup (fun t => ∫⁻ s, u (s, t) ∂μ) ν) ≤ 2 :=
      (add_le_add le_rfl (max_le hs1 hs2)).trans_eq one_add_one_eq_two
    have hchain : ENNReal.oneSubExpNeg 1 / 8 ≤
        P {ω | (K : ℝ≥0∞) < ∫⁻ z, g z ∂(ξ ω).prod (η ω)} := by
      refine le_trans (ENNReal.div_le_div_right (oneSubExpNeg_mono ?_) 8)
        (htail.trans (measure_mono ?_))
      · exact ((le_max_right _ _).trans hhalf).trans (ENNReal.div_le_div_left hden _)
      · intro ω hω
        exact lt_of_le_of_lt ((le_max_left _ _).trans hhalf)
          (lt_of_lt_of_le hω (lintegral_mono hug))
    exact absurd hK (not_lt_of_ge hchain)
  change ∫⁻ z in R, g z ∂μ.prod ν < ∞
  rw [hEeq, setLIntegral_iUnion_of_directed _ hEmono.directed_le]
  exact lt_of_le_of_lt (iSup_le hbd)
    (ENNReal.mul_lt_top (by simp) (max_lt (ENNReal.natCast_lt_top _) ENNReal.one_lt_top))

/-- [kallenberg2021], Theorem 15.21 and the remark after it: the criterion for `ξ η f` when `ξ` and
`η` have different intensities `μ` and `ν`, here even on different spaces. The function
`f : S × T → [0, ∞)` is any measurable function; for `S = T` it need not be non-diagonal. The
conditions on `f₁` are with respect to `μ`, and those on `f₂` with respect to `ν`. -/
theorem ae_lintegral_prod_lt_top_iff_of_intensities {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω}
    {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P) {f : S × T → ℝ≥0}
    (hf : Measurable f) :
    let f₁ : S → ℝ≥0∞ := truncMarginalFst ν fun z ↦ (f z : ℝ≥0∞)
    let f₂ : T → ℝ≥0∞ := truncMarginalSnd μ fun z ↦ (f z : ℝ≥0∞)
    (∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔
      ((∀ᵐ s ∂μ, f₁ s < ∞) ∧ ∀ᵐ t ∂ν, f₂ t < ∞) ∧ (μ {s | 1 < f₁ s} < ∞ ∧ ν {t | 1 < f₂ t} < ∞) ∧
        ∫⁻ z in {z : S × T | max (f₁ z.1) (f₂ z.2) ≤ 1}, min (f z : ℝ≥0∞) 1 ∂μ.prod ν < ∞ := by
  intro f₁ f₂
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  constructor
  · intro h
    let g : S × T → ℝ≥0∞ := fun z => min (f z : ℝ≥0∞) 1
    have hg : Measurable g := (measurable_coe_nnreal_ennreal.comp hf).min measurable_const
    have hg1 : ∀ z, g z ≤ 1 := fun z => min_le_right _ _
    have hX : ∀ᵐ ω ∂P, ∫⁻ z, g z ∂(ξ ω).prod (η ω) < ∞ :=
      (ae_lintegral_prod_lt_top_iff_min hξ hη hf).1 h
    have hX' : ∀ᵐ ω ∂P, ∫⁻ z : T × S, g z.swap ∂(η ω).prod (ξ ω) < ∞ := by
      filter_upwards [hX, ae_sigmaFinite_of_isPoissonProcess hξ,
        ae_sigmaFinite_of_isPoissonProcess hη] with ω hω hξω hηω
      let _ : SigmaFinite (ξ ω) := hξω
      let _ : SigmaFinite (η ω) := hηω
      rwa [lintegral_prod_swap (μ := ξ ω) (ν := η ω) g]
    have hrows := rows_of_ae_lintegral_prod_lt_top hξ hη hind hg hg1 hX
    have hcols := rows_of_ae_lintegral_prod_lt_top hη hξ hind.symm (hg.comp measurable_swap)
      (fun z => hg1 z.swap) hX'
    exact ⟨⟨hrows.1, hcols.1⟩, ⟨hrows.2, hcols.2⟩,
      setLIntegral_low_lt_top_of_ae_lintegral_prod_lt_top hξ hη hind hg hg1 hX⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ae_lintegral_prod_lt_top_of_intensities_suff hξ hη hind hf ⟨h1, h2, h3, h4⟩

/-- [kallenberg2021], Theorem 15.21: for independent Poisson processes `ξ`, `η` with the same
intensity `μ` and a measurable, non-diagonal `f : S² → [0, ∞)`, the integral `ξ η f` is almost
surely finite iff `ξ² f` is, and iff the three conditions hold, with `f₁(s) = ∫ (f(s, t) ∧ 1) μ(dt)`
and `f₂(t) = ∫ (f(s, t) ∧ 1) μ(ds)`:

* (i) `f₁(x) ∨ f₂(x) < ∞` for `μ`-almost every `x`;
* (ii) `μ {x | f₁(x) ∨ f₂(x) > 1} < ∞`;
* (iii) the integral of `f ∧ 1` with respect to `μ²`, over the pairs `(s, t)` with
  `f₁(s) ∨ f₂(t) ≤ 1`, is finite. -/
theorem ae_lintegral_prod_lt_top_iff {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S} (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P) {f : S × S → ℝ≥0} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0) :
    let f₁ : S → ℝ≥0∞ := truncMarginalFst μ fun z ↦ (f z : ℝ≥0∞)
    let f₂ : S → ℝ≥0∞ := truncMarginalSnd μ fun z ↦ (f z : ℝ≥0∞)
    ((∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔ ∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (ξ ω) < ∞) ∧
      ((∀ᵐ ω ∂P, ∫⁻ z, f z ∂(ξ ω).prod (η ω) < ∞) ↔
        (∀ᵐ x ∂μ, max (f₁ x) (f₂ x) < ∞) ∧ μ {x | 1 < max (f₁ x) (f₂ x)} < ∞ ∧
          ∫⁻ z in {z : S × S | max (f₁ z.1) (f₂ z.2) ≤ 1}, min (f z : ℝ≥0∞) 1 ∂μ.prod μ < ∞) := by
  intro f₁ f₂
  refine ⟨ae_lintegral_prod_lt_top_iff_prod_self hξ hη hind
    (measurable_coe_nnreal_ennreal.comp hf) (fun x => by simp [hdiag x]), ?_⟩
  refine (ae_lintegral_prod_lt_top_iff_of_intensities hξ hη hind hf).trans ?_
  have hi : ((∀ᵐ s ∂μ, f₁ s < ∞) ∧ ∀ᵐ t ∂μ, f₂ t < ∞) ↔ ∀ᵐ x ∂μ, max (f₁ x) (f₂ x) < ∞ := by
    simp only [max_lt_iff, Filter.eventually_and]
  have hii : (μ {s | 1 < f₁ s} < ∞ ∧ μ {t | 1 < f₂ t} < ∞) ↔
      μ {x | 1 < max (f₁ x) (f₂ x)} < ∞ := by
    have hset : {x | 1 < max (f₁ x) (f₂ x)} = {s | 1 < f₁ s} ∪ {t | 1 < f₂ t} := by
      ext x
      simp [lt_max_iff]
    rw [hset, measure_union_lt_top_iff]
  exact and_congr hi (and_congr hii Iff.rfl)

end Kallenberg.Internal.PointProcesses
