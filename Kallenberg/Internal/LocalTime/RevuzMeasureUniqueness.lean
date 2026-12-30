/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PotentialRevuzDuality
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.LocalTime.RevuzMeasureSigmaFiniteness
public import Kallenberg.Internal.LocalTime.FunctionalFromPotential
public import Kallenberg.Internal.LocalTime.WeightedAdditiveFunctional
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Auxiliary results ([kallenberg2021], 29.22: the Revuz measure determines the functional)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.LocalTime

/-- The sequence `1 / (n + 1)` in `ℝ≥0` tends to `0`. -/
private lemma tendsto_one_div_succ_nnreal : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
  rw [← NNReal.tendsto_coe, NNReal.coe_zero]
  refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ Eq.symm ?_
  push_cast
  rfl

/-- The general form of [kallenberg2021], Corollary 29.22, for a symmetric translation invariant
family of laws on continuous paths and an invariant σ-finite measure `μ`: two continuous additive
functionals are almost surely equal under every starting state iff they have the same Revuz measure.
-/
theorem forall_indistinguishable_iff_revuzMeasure_eq_of_isTranslationFamily
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Kernel E (ContinuousPath E)} (hQ : IsTranslationFamily Q) {μ : Measure E} [SigmaFinite μ] [μ.IsAddRightInvariant]
    (hsym : ∀ t, (Q 0).map (fun ω ↦ -(ω.1 t)) = (Q 0).map fun ω ↦ ω.1 t)
    (hac : ∀ (x : E) (h : ℝ≥0), 0 < h → (Q x).map (fun ω ↦ ω.1 h) ≪ μ)
    {A B : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A)
    (hB : IsContinuousPathAdditiveFunctional Q B) :
    (∀ x, Indistinguishable (Q x) A B) ↔
      revuzMeasure μ Q (fun t ω ↦ ω.1 t) A = revuzMeasure μ Q (fun t ω ↦ ω.1 t) B := by
  constructor
  · exact fun h ↦ revuzMeasure_congr h
  · intro hνeq
    let ν : Measure E := revuzMeasure μ Q (fun t ω ↦ ω.1 t) A
    have hSigmaFinite : SigmaFinite ν := sigmaFinite_revuzMeasure_of_isTranslationFamily hQ μ hA
    obtain ⟨g₀, hg₀pos, hg₀meas, hg₀int⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν one_ne_zero
    let g : E → ℝ≥0 := fun y ↦ min (g₀ y) 1
    have hgpos : ∀ y, 0 < g y := fun y ↦ lt_min (hg₀pos y) one_pos
    have hgle : ∀ y, g y ≤ 1 := fun y ↦ min_le_right _ _
    have hgmeas : Measurable g := hg₀meas.min measurable_const
    have hgint : ∫⁻ y, (g y : ℝ≥0∞) ∂ν < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) (lt_trans hg₀int ENNReal.one_lt_top)
      exact ENNReal.coe_le_coe.2 (min_le_left _ _)
    obtain ⟨A', hA'caf, hA'path, hA'rev⟩ := exists_weighted hQ hA hgmeas ⟨1, hgle⟩
    obtain ⟨B', hB'caf, hB'path, hB'rev⟩ := exists_weighted hQ hB hgmeas ⟨1, hgle⟩
    have hν'eq : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A' = revuzMeasure μ Q (fun t ω ↦ ω.1 t) B' := by
      rw [hA'rev μ, hB'rev μ, hνeq]
    have hA'fin : revuzMeasure μ Q (fun t ω ↦ ω.1 t) A' Set.univ < ∞ := by
      rw [hA'rev μ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      exact hgint
    have hB'fin : revuzMeasure μ Q (fun t ω ↦ ω.1 t) B' Set.univ < ∞ := by
      rw [hB'rev μ, ← hνeq, ← hA'rev μ]
      exact hA'fin
    have hUae : ∀ᵐ x ∂μ, additivePotential Q A' 1 x = additivePotential Q B' 1 x := by
      have hlin (f : E →ᵇ ℝ≥0) :
          ∫⁻ x, (f x : ℝ≥0∞) ∂(μ.withDensity fun x ↦ additivePotential Q A' 1 x) =
            ∫⁻ x, (f x : ℝ≥0∞) ∂(μ.withDensity fun x ↦ additivePotential Q B' 1 x) := by
        rw [lintegral_withDensity_eq_lintegral_mul μ (measurable_additivePotential hA'caf 1)
            f.continuous.measurable.coe_nnreal_ennreal,
          lintegral_withDensity_eq_lintegral_mul μ (measurable_additivePotential hB'caf 1)
            f.continuous.measurable.coe_nnreal_ennreal]
        have hAb := lintegral_mul_additivePotential_eq hQ hsym hA'caf hA'fin (α := 1) one_pos f
        have hBb := lintegral_mul_additivePotential_eq hQ hsym hB'caf hB'fin (α := 1) one_pos f
        have h : ∫⁻ x, (f x : ℝ≥0∞) * additivePotential Q A' 1 x ∂μ =
            ∫⁻ x, (f x : ℝ≥0∞) * additivePotential Q B' 1 x ∂μ := by
          rw [hAb, hBb, hν'eq]
        simpa only [Pi.mul_apply, mul_comm] using h
      have hfinmeas : IsFiniteMeasure (μ.withDensity fun x ↦ additivePotential Q A' 1 x) := by
        refine ⟨? _⟩
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
          lintegral_additivePotential_eq hQ hsym hA'caf hA'fin (α := 1) one_pos]
        simpa using hA'fin
      have hdens : μ.withDensity (fun x ↦ additivePotential Q A' 1 x) =
          μ.withDensity (fun x ↦ additivePotential Q B' 1 x) :=
        ext_of_forall_lintegral_eq_of_IsFiniteMeasure hlin
      have hfi : ∫⁻ x, additivePotential Q A' 1 x ∂μ ≠ ∞ := by
        rw [lintegral_additivePotential_eq hQ hsym hA'caf hA'fin (α := 1) one_pos]
        simpa using hA'fin.ne
      exact (withDensity_eq_iff (measurable_additivePotential hA'caf 1).aemeasurable
        (measurable_additivePotential hB'caf 1).aemeasurable hfi).mp hdens
    have hUeq : ∀ x, additivePotential Q A' 1 x = additivePotential Q B' 1 x :=
      fun x ↦ additivePotential_eq_additivePotential_of_ae_eq hQ hac hA'caf hB'caf 1 hUae x
    let ζ : ContinuousPath E → WithTop ℝ≥0 := fun _ ↦ ⊤
    have hζ : IsTerminalTime (Filtration.pathRightCont (S := E) Continuous) ContinuousPath.shift ζ := by
      refine ⟨fun t ↦ ?_, fun _ _ _ ↦ rfl⟩
      have h1 : {ω : ContinuousPath E | (⊤ : WithTop ℝ≥0) ≤ t} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hω ↦ not_lt_of_ge hω (WithTop.coe_lt_top t)
      rw [h1]
      exact @MeasurableSet.empty _ (Filtration.pathRightCont (S := E) Continuous t)
    have hUfin : ∀ᵐ y ∂μ, additivePotential Q A' 1 y < ∞ :=
      ae_additivePotential_lt_top hQ hsym hA'caf hA'fin (α := 1) one_pos
    have hμae_indist : ∀ᵐ y ∂μ, ∀ᵐ ω ∂Q y, ∀ t, A' t ω = B' t ω := by
      filter_upwards [hUfin] with y hy
      exact indistinguishable_of_additivePotential_eq_of_lt_top hQ.isMarkovFamily hζ hA'caf hB'caf 1 hUeq hy
    obtain ⟨R, hRmeas, hRreg, hRA⟩ := exists_measurable_regular_version
      (fun t ↦ (hA'caf.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl)
    obtain ⟨R', hR'meas, hR'reg, hR'A⟩ := exists_measurable_regular_version
      (fun t ↦ (hB'caf.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl)
    let N : Set (ContinuousPath E) := {ω | ∃ t : ℝ≥0, R t ω ≠ R' t ω}
    have hNmeas : MeasurableSet N := by
      have hN_eq : N = ⋃ n : ℕ, {ω : ContinuousPath E |
          R (TopologicalSpace.denseSeq ℝ≥0 n) ω ≠ R' (TopologicalSpace.denseSeq ℝ≥0 n) ω} := by
        ext ω
        simp only [N, Set.mem_ofPred_eq, Set.mem_iUnion]
        constructor
        · rintro ⟨t, ht⟩
          have hopen : IsOpen {s : ℝ≥0 | R s ω ≠ R' s ω} :=
            isOpen_ne_fun (hRreg ω).2.2 (hR'reg ω).2.2
          obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open hopen ⟨t, ht⟩
          exact ⟨n, hn⟩
        · rintro ⟨n, hn⟩
          exact ⟨TopologicalSpace.denseSeq ℝ≥0 n, hn⟩
      rw [hN_eq]
      exact MeasurableSet.iUnion fun n ↦
        (measurableSet_eq_fun (hRmeas _) (hR'meas _)).compl
    have hμae_N : ∀ᵐ y ∂μ, Q y N = 0 := by
      filter_upwards [hμae_indist] with y hy
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hy, hA'caf.ae_zero y, hA'caf.ae_monotone y, hA'caf.ae_continuous y,
        hB'caf.ae_zero y, hB'caf.ae_monotone y, hB'caf.ae_continuous y] with ω hAB hA0 hAmono hAcont hB0 hBmono hBcont
      simp only [N, Set.mem_ofPred_eq, not_exists, not_not]
      intro t
      rw [hRA ω hA0 hAmono hAcont t, hR'A ω hB0 hBmono hBcont t]
      exact hAB t
    have hshift_eq (x : E) (h : ℝ≥0) (hh : 0 < h) :
        ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, A' (h + t) ω - A' h ω = B' (h + t) ω - B' h ω := by
      have hpre : MeasurableSet (ContinuousPath.shift h ⁻¹' N) :=
        (measurable_continuousPath_shift measurable_const) hNmeas
      have hξ : Measurable (N.indicator fun _ : ContinuousPath E ↦ (1 : ℝ≥0∞)) :=
        measurable_const.indicator hNmeas
      have hθN : Q x (ContinuousPath.shift h ⁻¹' N) = 0 := by
        have h1 : Q x (ContinuousPath.shift h ⁻¹' N) =
            ∫⁻ ω, (N.indicator fun _ : ContinuousPath E ↦ (1 : ℝ≥0∞)) (ω.shift h) ∂Q x := by
          rw [← lintegral_indicator_one hpre]
          rfl
        rw [h1, hQ.lintegral_shift x h hξ]
        have hae : ∀ᵐ ω ∂Q x, ∫⁻ ω', (N.indicator fun _ : ContinuousPath E ↦ (1 : ℝ≥0∞)) ω' ∂Q (ω.1 h) = 0 := by
          filter_upwards [ae_of_ae_map (measurable_continuousPath_eval h).aemeasurable ((hac x h hh).ae_le hμae_N)] with ω hω
          exact (lintegral_indicator_one hNmeas).trans hω
        exact (lintegral_congr_ae hae).trans lintegral_zero
      have hNshift : ∀ᵐ ω ∂Q x, ContinuousPath.shift h ω ∉ N :=
        measure_eq_zero_iff_ae_notMem.1 hθN
      filter_upwards [hNshift, regular_shift hA'caf x h, regular_shift hB'caf x h] with ω hωN hregA hregB
      intro t
      have hregAs := hregA (WithTop.coe_lt_top h)
      have hregBs := hregB (WithTop.coe_lt_top h)
      have hRt : ∀ t : ℝ≥0, R t (ω.shift h) = R' t (ω.shift h) := by
        intro s
        by_contra hne
        exact hωN ⟨s, hne⟩
      have hABshift : ∀ t : ℝ≥0, A' t (ω.shift h) = B' t (ω.shift h) := by
        intro s
        rw [← hRA (ω.shift h) hregAs.1.1 hregAs.1.2.1 hregAs.1.2.2 s,
          ← hR'A (ω.shift h) hregBs.1.1 hregBs.1.2.1 hregBs.1.2.2 s]
        exact hRt s
      rw [← hregAs.2 t, ← hregBs.2 t]
      exact hABshift t
    have hA'B' : ∀ x, Indistinguishable (Q x) A' B' := by
      intro x
      have hshift_all : ∀ᵐ ω ∂Q x, ∀ n : ℕ, ∀ t : ℝ≥0,
          A' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω - A' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω =
            B' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω - B' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω := by
        rw [ae_all_iff]
        intro n
        exact hshift_eq x (1 / ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
      filter_upwards [hshift_all, hA'caf.ae_zero x, hA'caf.ae_continuous x,
        hB'caf.ae_zero x, hB'caf.ae_continuous x] with ω hsh hA0 hAc hB0 hBc
      intro t
      have hlimA : Tendsto (fun n : ℕ ↦
          A' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω - A' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω) atTop (𝓝 (A' t ω)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) + t) atTop (𝓝 t) := by
          simpa using tendsto_one_div_succ_nnreal.add_const t
        have h3 : Tendsto (fun n : ℕ ↦ A' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω) atTop (𝓝 (A' t ω)) :=
          (hAc.tendsto t).comp h1
        have h4 : Tendsto (fun n : ℕ ↦ A' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω) atTop (𝓝 (A' 0 ω)) :=
          (hAc.tendsto 0).comp tendsto_one_div_succ_nnreal
        simpa [hA0] using h3.sub h4
      have hlimB : Tendsto (fun n : ℕ ↦
          B' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω - B' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω) atTop (𝓝 (B' t ω)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) + t) atTop (𝓝 t) := by
          simpa using tendsto_one_div_succ_nnreal.add_const t
        have h3 : Tendsto (fun n : ℕ ↦ B' (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω) atTop (𝓝 (B' t ω)) :=
          (hBc.tendsto t).comp h1
        have h4 : Tendsto (fun n : ℕ ↦ B' (1 / ((n + 1 : ℕ) : ℝ≥0)) ω) atTop (𝓝 (B' 0 ω)) :=
          (hBc.tendsto 0).comp tendsto_one_div_succ_nnreal
        simpa [hB0] using h3.sub h4
      exact tendsto_nhds_unique (hlimA.congr' (Eventually.of_forall fun n ↦ hsh n t)) hlimB
    intro x
    filter_upwards [hA'B' x, hA'path x, hB'path x, hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x,
      hB.ae_zero x, hB.ae_monotone x, hB.ae_continuous x] with ω hAB hpathA hpathB hA0 hAmono hAcont hB0 hBmono hBcont
    intro t
    let k : ℝ≥0 → ℝ≥0∞ := fun s ↦ (g (ω.1 s) : ℝ≥0∞)
    have hk : Measurable k := (hgmeas.comp ω.2.measurable).coe_nnreal_ennreal
    have hk0 : ∀ s, k s ≠ 0 := fun s ↦ ENNReal.coe_ne_zero.2 (hgpos (ω.1 s)).ne'
    have hktop : ∀ s, k s ≠ ∞ := fun _ ↦ ENNReal.coe_ne_top
    have hμeq : pathMeasure (fun s ↦ A s ω) = pathMeasure (fun s ↦ B s ω) := by
      have hdens : (pathMeasure fun s ↦ A s ω).withDensity k =
          (pathMeasure fun s ↦ B s ω).withDensity k := by
        change (pathMeasure fun s ↦ A s ω).withDensity (fun s ↦ (g (ω.1 s) : ℝ≥0∞)) =
          (pathMeasure fun s ↦ B s ω).withDensity (fun s ↦ (g (ω.1 s) : ℝ≥0∞))
        rw [← hpathA, ← hpathB]
        exact congrArg pathMeasure (funext hAB)
      calc
        pathMeasure (fun s ↦ A s ω) =
            ((pathMeasure fun s ↦ A s ω).withDensity k).withDensity (fun s ↦ (k s)⁻¹) :=
          (withDensity_inv_same hk (Eventually.of_forall hk0) (Eventually.of_forall hktop)).symm
        _ = ((pathMeasure fun s ↦ B s ω).withDensity k).withDensity (fun s ↦ (k s)⁻¹) := by rw [hdens]
        _ = pathMeasure (fun s ↦ B s ω) :=
          withDensity_inv_same hk (Eventually.of_forall hk0) (Eventually.of_forall hktop)
    have hpath_eq : (fun s ↦ A s ω) = fun s ↦ B s ω :=
      eq_of_pathMeasure_eq hAmono hAcont hBmono hBcont (hA0.trans hB0.symm) hμeq
    exact congrFun hpath_eq t

/-- [kallenberg2021], Corollary 29.22: two continuous additive functionals of Brownian motion in
`ℝ^d` are almost surely equal, under `P_x` for every `x`, iff they have the same Revuz measure. -/
theorem forall_indistinguishable_iff_revuzMeasure_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {A B : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A)
    (hB : IsContinuousPathAdditiveFunctional Q B) :
    (∀ x, Indistinguishable (Q x) A B) ↔
      revuzMeasure volume Q (fun t ω ↦ ω.1 t) A = revuzMeasure volume Q (fun t ω ↦ ω.1 t) B :=
  forall_indistinguishable_iff_revuzMeasure_eq_of_isTranslationFamily
    (isTranslationFamily_of_isBrownianFamily hQ) (μ := volume)
    (map_neg_eval_eq_of_isBrownianFamily hQ)
    (fun x _ hh ↦ map_eval_absolutelyContinuous_volume hQ x hh) hA hB

end Kallenberg.Internal.LocalTime
