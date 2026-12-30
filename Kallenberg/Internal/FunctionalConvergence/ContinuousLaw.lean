/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.ContinuousTransfer
public import Kallenberg.Internal.FunctionalConvergence.WeakPaths
public import Kallenberg.Internal.FunctionalConvergence.JumpBounds
public import Kallenberg.Internal.FunctionalConvergence.WeakTests
public import Kallenberg.Internal.FunctionalConvergence.LocallyUniformDistributionChecks
-- `import all` for the private `continuous_edistOn`, `edistOn`, `edistOn_comm`
import all Kallenberg.Internal.FunctionalConvergence.LocallyUniformDistributionChecks
-- `import all` for the private `isCompact_Iic_nnreal`
import all Kallenberg.Internal.FunctionalConvergence.ContinuousLimits
-- `import all` for the private `measurable_min_modulusOfContinuityOn` and
-- `aemeasurable_min_modulusOfContinuityOn`
import all Kallenberg.Internal.FunctionalConvergence.TimeChecks
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-! # Auxiliary results: Local uniform law with a continuous limit

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Truncated moduli of continuity -/

private lemma toReal_min_one_le_add {a b c : ℝ≥0∞} (h : a ≤ b + c) (hc : c ≠ ⊤) :
    (min a 1).toReal ≤ (min b 1).toReal + c.toReal := by
  have hmb : min b 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have h1 : min a 1 ≤ min (b + c) 1 := min_le_min h le_rfl
  have h2 : min (b + c) 1 ≤ min b 1 + c := by
    rcases le_total b 1 with hb | hb
    · rw [min_eq_left hb]
      exact min_le_left _ _
    · rw [min_eq_right hb]
      exact (min_le_right _ _).trans le_self_add
  have h3 : (min a 1).toReal ≤ (min b 1 + c).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmb, hc⟩) (h1.trans h2)
  rwa [ENNReal.toReal_add hmb hc] at h3

private lemma abs_toReal_min_one_sub_le {a b c : ℝ≥0∞} {δ : ℝ}
    (hδ : 0 ≤ δ) (hab : a ≤ b + 2 * c) (hba : b ≤ a + 2 * c)
    (hc : c ≤ ENNReal.ofReal δ) :
    |(min a 1).toReal - (min b 1).toReal| ≤ 2 * δ := by
  have hcne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc
  have h2cne : (2 : ℝ≥0∞) * c ≠ ⊤ := ENNReal.mul_ne_top (by simp) hcne
  have hc_toReal : c.toReal ≤ δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
    rwa [ENNReal.toReal_ofReal hδ] at h
  have h2c_toReal : ((2 : ℝ≥0∞) * c).toReal ≤ 2 * δ := by
    have hle : (2 : ℝ≥0∞) * c ≤ ENNReal.ofReal (2 * δ) := by
      have h2 : ENNReal.ofReal (2 * δ) = (2 : ℝ≥0∞) * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [h2]
      exact mul_le_mul_right hc 2
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at h
  have hle1 : (min a 1).toReal ≤ (min b 1).toReal + 2 * δ := by
    have h := toReal_min_one_le_add hab h2cne
    linarith
  have hle2 : (min b 1).toReal ≤ (min a 1).toReal + 2 * δ := by
    have h := toReal_min_one_le_add hba h2cne
    linarith
  rw [abs_le]
  constructor <;> linarith

section ContinuousLawAux

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
  [OpensMeasurableSpace S]

omit [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] in
private lemma continuous_truncated_modulusOn {t : ℝ≥0} {h : ℝ} :
    Continuous[CadlagMap.locallyUniformTopology ℝ≥0 S, inferInstance]
      (fun x : CadlagMap ℝ≥0 S =>
        (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal) := by
  let _ : TopologicalSpace (CadlagMap ℝ≥0 S) := CadlagMap.locallyUniformTopology ℝ≥0 S
  rw [continuous_iff_continuousAt]
  intro z
  unfold ContinuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hIic : IsCompact (Set.Iic t) := isCompact_Iic_nnreal t
  have hcont := continuous_edistOn (K := Set.Iic t) hIic z
  have hz0 : edistOn (Set.Iic t) z z = 0 := by
    simp [edistOn]
  have htend : Tendsto (fun x : CadlagMap ℝ≥0 S => edistOn (Set.Iic t) x z)
      (𝓝 z) (𝓝 0) := by
    have h := hcont.tendsto z
    rwa [hz0] at h
  have hδpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
    ENNReal.ofReal_pos.mpr (by linarith)
  filter_upwards [htend.eventually (Iio_mem_nhds hδpos)] with x hx
  have hxle : edistOn (Set.Iic t) x z ≤ ENNReal.ofReal (ε / 4) := le_of_lt hx
  have hab : modulusOfContinuityOn (Set.Iic t) x h ≤
      modulusOfContinuityOn (Set.Iic t) z h + 2 * edistOn (Set.Iic t) x z :=
    modulusOfContinuityOn_le_add (Set.Iic t) x z h
  have hba : modulusOfContinuityOn (Set.Iic t) z h ≤
      modulusOfContinuityOn (Set.Iic t) x h + 2 * edistOn (Set.Iic t) x z := by
    have h := modulusOfContinuityOn_le_add (Set.Iic t) z x h
    rw [← edistOn_comm (Set.Iic t) z x]
    exact h
  have hbound := abs_toReal_min_one_sub_le (by linarith : (0 : ℝ) ≤ ε / 4) hab hba hxle
  rw [Real.dist_eq]
  linarith

private lemma measurable_truncated_modulusOn {t : ℝ≥0} {h : ℝ} :
    Measurable (fun x : CadlagMap ℝ≥0 S =>
      (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal) :=
  ENNReal.measurable_toReal.comp (measurable_min_modulusOfContinuityOn (S := S) t h)

omit [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] in
private lemma abs_truncated_modulusOn_le_one (t : ℝ≥0) (h : ℝ) (x : CadlagMap ℝ≥0 S) :
    |(min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal| ≤ 1 := by
  have hnonneg : 0 ≤ (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal := ENNReal.toReal_nonneg
  have hle1 : (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal ≤ 1 := by
    calc (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal
        ≤ (1 : ℝ≥0∞).toReal := ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _)
      _ = 1 := ENNReal.toReal_one
  rw [abs_of_nonneg hnonneg]
  exact hle1

end ContinuousLawAux

section LocalUniformLaw

variable {Ω' S : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Z : Ω' → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Theorem 23.9 (ii): let `A` be dense in `ℝ≥0`. Then `X n → Z` in distribution
for the locally uniform topology, with `Z` almost surely continuous, iff the finite-dimensional
distributions converge for times in `A`, and `limsup_n E (w_t (X n, h) ∧ 1) → 0` as `h → 0`, for
every `t > 0`, where `w_t` is the ordinary modulus on `[0, t]`. The continuity of `Z` is a part of
the conclusion in the second implication. -/
theorem tendstoLocallyUniformlyInDistribution_and_ae_continuous_iff [CompleteSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    (TendstoLocallyUniformlyInDistribution X atTop Z P P' ∧ ∀ᵐ ω ∂P', Continuous (Z ω)) ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rintro ⟨hLU, hcontZ⟩
    have hID : TendstoInDistribution X atTop Z P P' :=
      (tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution hcontZ).2 hLU
    have hAZ : ∀ t ∈ A, ∀ᵐ ω ∂P', ContinuousAt (Z ω) t := by
      intro t _
      filter_upwards [hcontZ] with ω hω
      exact hω.continuousAt
    have hkey := (tendstoInDistribution_cadlagMap_iff hA hAZ hX hZ).1 hID
    refine ⟨hkey.1, ?_⟩
    intro t ht
    have hconvZ : Tendsto
        (fun h : ℝ => ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P')
        (𝓝[>] 0) (𝓝 0) := by
      have hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          AEMeasurable (fun ω => min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1) P' :=
        Eventually.of_forall fun h => aemeasurable_min_modulusOfContinuityOn hZ t h
      have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ∀ᵐ ω ∂P', min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ≤ 1 :=
        Eventually.of_forall fun _ => ae_of_all _ fun _ => min_le_right _ _
      have hfin : ∫⁻ _ : Ω', (1 : ℝ≥0∞) ∂P' ≠ ∞ := by simp
      have hlim : ∀ᵐ ω ∂P', Tendsto (fun h : ℝ =>
          min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1) (𝓝[>] 0) (𝓝 0) := by
        filter_upwards [hcontZ] with ω hω
        have hIic : IsCompact (Set.Iic t) := isCompact_Iic_nnreal t
        have hmod := tendsto_modulusOfContinuityOn (K := Set.Iic t) hIic hω.continuousOn
        have hmin : Tendsto (fun a : ℝ≥0∞ => min a 1) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_id.min continuous_const : Continuous fun a : ℝ≥0∞ => min a 1).tendsto 0
        exact hmin.comp hmod
      have hDCT := tendsto_lintegral_filter_of_dominated_convergence'
        (μ := P') (l := 𝓝[>] (0 : ℝ)) (F := fun h ω =>
          min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1)
        (f := fun _ => 0) (bound := fun _ => 1) hmeas hbound hfin hlim
      simpa using hDCT
    have hlimsup_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        limsup (fun n => ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) atTop
          = ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P' := by
      refine Eventually.of_forall fun h => ?_
      let f : CadlagMap ℝ≥0 S → ℝ := fun x =>
        (min (modulusOfContinuityOn (Set.Iic t) x h) 1).toReal
      have hfm : Measurable f :=
        measurable_truncated_modulusOn (S := S) (t := t) (h := h)
      have hfc : Continuous[CadlagMap.locallyUniformTopology ℝ≥0 S, inferInstance] f :=
        continuous_truncated_modulusOn (S := S) (t := t) (h := h)
      have hfb : ∃ C, ∀ x, |f x| ≤ C :=
        ⟨1, fun x => abs_truncated_modulusOn_le_one t h x⟩
      have hconv := hLU.tendsto f hfm hfc hfb
      have hintX : ∀ n, ∫ ω, f (X n ω) ∂P n =
          (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n).toReal := by
        intro n
        refine integral_toReal (aemeasurable_min_modulusOfContinuityOn (hX n) t h) ?_
        filter_upwards with ω
        exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
      have hintZ : ∫ ω, f (Z ω) ∂P' =
          (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P').toReal := by
        refine integral_toReal (aemeasurable_min_modulusOfContinuityOn hZ t h) ?_
        filter_upwards with ω
        exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
      have hconv2 : Tendsto
          (fun n => (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n).toReal)
          atTop
          (𝓝 ((∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P').toReal)) := by
        simpa only [hintX, hintZ] using hconv
      have hb_le : (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P') ≤ 1 := by
        calc (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P')
            ≤ ∫⁻ _ : Ω', (1 : ℝ≥0∞) ∂P' := lintegral_mono fun ω => min_le_right _ _
          _ = 1 := by simp
      have hb_ne : (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P') ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hb_le
      have hA_ne : ∀ n,
          (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) ≠ ⊤ := by
        intro n
        have hle : (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n) ≤ 1 := by
          calc (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n)
              ≤ ∫⁻ _ : Ω n, (1 : ℝ≥0∞) ∂P n := lintegral_mono fun ω => min_le_right _ _
            _ = 1 := by simp
        exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
      have hconv3 : Tendsto
          (fun n => ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (X n ω) h) 1 ∂P n)
          atTop
          (𝓝 (∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1 ∂P')) := by
        have h2 := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hconv2
        rw [ENNReal.ofReal_toReal hb_ne] at h2
        exact h2.congr' (Eventually.of_forall fun n => ENNReal.ofReal_toReal (hA_ne n))
      exact hconv3.limsup_eq
    refine hconvZ.congr' ?_
    filter_upwards [hlimsup_eq] with h hh
    exact hh.symm
  · rintro ⟨hFD, hmod⟩
    have hcontZ : ∀ᵐ ω ∂P', Continuous (Z ω) :=
      ContinuousTransfer.ae_continuous_of_tendstoInFiniteDimDistribution_of_tendsto_limsup_lintegral_modulusOfContinuityOn hA hX hZ hFD hmod
    have hmod_mod : ∀ t : ℝ≥0, 0 < t →
        Tendsto (fun h => limsup (fun n => ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop)
          (𝓝[>] 0) (𝓝 0) := by
      intro t ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmod t ht)
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hhpos : 0 < h := hh
      refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
      exact lintegral_mono fun ω =>
        min_le_min ((le_sup_left.trans
          (modifiedModulus_sup_le_modulusOfContinuityOn_le (X n ω) t hhpos).1)) le_rfl
    have hAZ : ∀ t ∈ A, ∀ᵐ ω ∂P', ContinuousAt (Z ω) t := by
      intro t _
      filter_upwards [hcontZ] with ω hω
      exact hω.continuousAt
    have hID : TendstoInDistribution X atTop Z P P' :=
      (tendstoInDistribution_cadlagMap_iff hA hAZ hX hZ).2 ⟨hFD, hmod_mod⟩
    have hLU : TendstoLocallyUniformlyInDistribution X atTop Z P P' :=
      (tendstoInDistribution_cadlagMap_iff_tendstoLocallyUniformlyInDistribution hcontZ).1 hID
    exact ⟨hLU, hcontZ⟩

end LocalUniformLaw

end Kallenberg.Internal.FunctionalConvergence
