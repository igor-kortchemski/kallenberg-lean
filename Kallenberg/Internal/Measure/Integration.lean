/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Ch1

Lemmas for the Chapter 1 statements of `Kallenberg.Measure.Supplements`. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

universe u v

namespace Kallenberg.Internal.Measure

/-- The axioms of a lambda-system give a Mathlib Dynkin system on exactly the same sets. -/
theorem dynkinSystem_of_lambdaSystem {α : Type u}
    (D : Set (Set α)) (huniv : Set.univ ∈ D)
    (hsdiff : ∀ A B, A ∈ D → B ∈ D → B ⊆ A → A \ B ∈ D)
    (hunion : ∀ A : ℕ → Set α, (∀ n, A n ∈ D) → Monotone A → (⋃ n, A n) ∈ D) :
    ∃ d : MeasurableSpace.DynkinSystem α, ∀ A, d.Has A ↔ A ∈ D := by
  have hempty : ∅ ∈ D := by
    simpa using hsdiff Set.univ Set.univ huniv huniv (by rfl)
  have hcompl : ∀ {A : Set α}, A ∈ D → Aᶜ ∈ D := by
    intro A hA
    simpa only [← Set.compl_eq_univ_sdiff] using hsdiff Set.univ A huniv hA (Set.subset_univ A)
  have hdisj_union : ∀ {A B : Set α}, A ∈ D → B ∈ D → Disjoint A B → A ∪ B ∈ D := by
    intro A B hA hB hAB
    have hBA : B ⊆ Aᶜ := by
      intro x hxB hxA
      exact Set.disjoint_left.mp hAB hxA hxB
    have h := hcompl (hsdiff Aᶜ B (hcompl hA) hB hBA)
    convert h using 1
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  refine ⟨{
    Has := fun A ↦ A ∈ D
    has_empty := hempty
    has_compl := hcompl
    has_iUnion_nat := ?_ }, fun _ ↦ Iff.rfl⟩
  intro f hfd hf
  rw [← iSup_eq_iUnion, ← iSup_partialSups_eq]
  apply hunion _ _ (partialSups_monotone f)
  intro n
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
      change partialSups f (Order.succ n) ∈ D
      rw [partialSups_succ]
      exact hdisj_union ih (hf (n + 1))
        (partialSups_disjoint_of_disjoint f hfd (Nat.lt_succ_self n))

/-- The pi-lambda theorem for a lambda-system described by explicit closure axioms. -/
theorem monotone_class_of_lambdaSystem {α : Type u}
    (C D : Set (Set α)) (hC : IsPiSystem C) (huniv : Set.univ ∈ D)
    (hsdiff : ∀ A B, A ∈ D → B ∈ D → B ⊆ A → A \ B ∈ D)
    (hunion : ∀ A : ℕ → Set α, (∀ n, A n ∈ D) → Monotone A → (⋃ n, A n) ∈ D)
    (hCD : C ⊆ D) : ∀ A, MeasurableSet[MeasurableSpace.generateFrom C] A → A ∈ D := by
  obtain ⟨d, hd⟩ := dynkinSystem_of_lambdaSystem D huniv hsdiff hunion
  intro A hA
  have hsub : MeasurableSpace.DynkinSystem.generate C ≤ d :=
    MeasurableSpace.DynkinSystem.generate_le d fun A hA ↦ (hd A).2 (hCD hA)
  have heq := MeasurableSpace.DynkinSystem.generateFrom_eq hC (s := C)
  have hgen : (MeasurableSpace.DynkinSystem.generate C).Has A := by
    rw [heq] at hA
    exact hA
  exact (hd A).1 (hsub A hgen)

end Kallenberg.Internal.Measure

namespace MeasureTheory.Measure

/-- Pointwise suprema of a sequence of measures increasing on measurable sets define a measure. -/
theorem exists_measure_eq_iSup_of_monotone_aux {α : Type u}
    [MeasurableSpace α] (μ : ℕ → Measure α)
    (hμ : ∀ s, MeasurableSet s → Monotone fun n => μ n s) :
    ∃ ν : Measure α, ∀ s, MeasurableSet s → ν s = ⨆ n, μ n s := by
  let m : ∀ s : Set α, MeasurableSet s → ℝ≥0∞ := fun s _ ↦ ⨆ n, μ n s
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hmU : ∀ ⦃f : ℕ → Set α⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Disjoint on f) →
      m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hfd
    have hfin : ∀ N : Finset ℕ, (∑ i ∈ N, ⨆ n, μ n (f i)) =
        ⨆ n, ∑ i ∈ N, μ n (f i) := by
      intro N
      induction N using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
          simp_rw [Finset.sum_cons, ih]
          apply ENNReal.iSup_add_iSup_of_monotone
          · exact hμ (f a) (hf a)
          · intro i j hij
            exact Finset.sum_le_sum fun k _ ↦ hμ (f k) (hf k) hij
    simp only [m, measure_iUnion hfd hf]
    calc
      (⨆ n, ∑' i, μ n (f i)) = ⨆ n, ⨆ N : ℕ, ∑ i ∈ Finset.range N, μ n (f i) := by
        congr 1
        funext n
        rw [ENNReal.tsum_eq_iSup_nat]
      _ = ⨆ N : ℕ, ⨆ n, ∑ i ∈ Finset.range N, μ n (f i) := iSup_comm
      _ = ⨆ N : ℕ, ∑ i ∈ Finset.range N, ⨆ n, μ n (f i) := by
        congr 1
        funext N
        exact (hfin _).symm
      _ = ∑' i, ⨆ n, μ n (f i) := ENNReal.tsum_eq_iSup_nat.symm
  exact ⟨Measure.ofMeasurable m hm0 hmU, fun s hs ↦ Measure.ofMeasurable_apply s hs⟩

end MeasureTheory.Measure

namespace MeasureTheory

/-- The sharpened quasinorm triangle inequality for exponents between zero and one. -/
theorem eLpNorm_add_le_rpow_sum_rpow_aux {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {p : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hp : 0 < p) (hp1 : p ≤ 1) :
    eLpNorm (f + g) (ENNReal.ofReal p) μ ≤
      ((eLpNorm f (ENNReal.ofReal p) μ) ^ p + (eLpNorm g (ENNReal.ofReal p) μ) ^ p) ^
        (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hnorm : ∀ h : α → ℝ, Measurable h → eLpNorm h (ENNReal.ofReal p) μ ^ p =
      ∫⁻ a, ‖h a‖ₑ ^ p ∂μ := by
    intro h hh
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hh.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal hp.le, one_div] using
      ENNReal.rpow_inv_rpow hp.ne' (∫⁻ a, ‖h a‖ₑ ^ p ∂μ)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
    (hf.add hg).aestronglyMeasurable, hnorm f hf, hnorm g hg]
  simp only [ENNReal.toReal_ofReal hp.le, one_div]
  rw [← lintegral_add_left' (by fun_prop)]
  gcongr with a
  trans (‖f a‖ₑ + ‖g a‖ₑ) ^ p
  · gcongr
    exact enorm_add_le _ _
  · exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1

namespace Measure

/-- The set formulas for additive convolution, expressed as product-measure sections. -/
theorem conv_apply_eq_lintegral_aux {G : Type u}
    [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G]
    (μ ν : Measure G) [SigmaFinite μ] [SigmaFinite ν] {B : Set G}
    (hB : MeasurableSet B) :
    μ.conv ν B = ∫⁻ s, μ ((fun x => x + s) ⁻¹' B) ∂ν ∧
      μ.conv ν B = ∫⁻ s, ν ((fun x => s + x) ⁻¹' B) ∂μ := by
  have hpre : MeasurableSet ((fun z : G × G ↦ z.1 + z.2) ⁻¹' B) := measurable_add hB
  have hleft : μ.conv ν B = ∫⁻ s, μ ((fun x => x + s) ⁻¹' B) ∂ν := by
    rw [Measure.conv, Measure.map_apply measurable_add hB, Measure.prod_apply_symm hpre]
    apply lintegral_congr
    intro s
    congr 1
  have hright : μ.conv ν B = ∫⁻ s, ν ((fun x => s + x) ⁻¹' B) ∂μ := by
    rw [Measure.conv, Measure.map_apply measurable_add hB, Measure.prod_apply hpre]
    apply lintegral_congr
    intro s
    congr 1
  exact ⟨hleft, hright⟩

/-- Densities with respect to an s-finite left-invariant measure convolve by either section
integral. -/
theorem conv_withDensity_eq_withDensity_lintegral_of_sFinite_aux
    {G : Type u} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ ν lam : Measure G) [SigmaFinite μ] [SigmaFinite ν] [IsAddLeftInvariant lam] [SFinite lam]
    (f g : G → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = lam.withDensity f) (hν : ν = lam.withDensity g) :
    μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f (s - t) * g t ∂lam) ∧
      μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f t * g (s - t) ∂lam) := by
  subst μ
  subst ν
  constructor
  · rw [Measure.conv_comm]
    rw [conv_withDensity_eq_lconvolution hg hf]
    congr 1
    funext s
    rw [lconvolution_def]
    congr 1
    funext t
    rw [show -t + s = s - t by abel, mul_comm]
  · rw [conv_withDensity_eq_lconvolution hf hg]
    congr 1
    funext s
    rw [lconvolution_def]
    congr 1
    funext t
    rw [show -t + s = s - t by abel]

end Measure
end MeasureTheory

namespace MeasureTheory

set_option linter.unusedVariables false in
/-- Fatou's lemma for real-valued functions, with eventual integrability and a uniform
upper bound on the extended integrals. -/
theorem integral_le_liminf_of_tendsto_ae_of_nonneg {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ} {f : α → ℝ}
    (hF_meas : ∀ n, Measurable (F n)) (hf_meas : Measurable f)
    (hF_nonneg : ∀ n, 0 ≤ᵐ[μ] F n) (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hF_int : ∀ᶠ n in atTop, Integrable (F n) μ) (hf_int : Integrable f μ)
    (hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hbound : ∃ b : ℝ≥0∞, b ≠ ∞ ∧ ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (F n x) ∂μ ≤ b) :
    (∫ x, f x ∂μ) ≤ liminf (fun n => ∫ x, F n x ∂μ) atTop := by
  obtain ⟨b, hb, hFb⟩ := hbound
  have hFatou : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤
      liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop := by
    calc
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) =
          ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hF_lim] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le fun n => (hF_meas n).ennreal_ofReal
  have hb' : liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂μ) atTop ≠ ∞ := by
    apply ne_top_of_le_ne_top hb
    exact liminf_le_of_frequently_le' (hFb.frequently)
  have hreal := ENNReal.toReal_mono hb' hFatou
  rw [← ENNReal.liminf_toReal_eq hb hFb] at hreal
  have hf_real : (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal = ∫ x, f x ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nonneg)
  rw [hf_real] at hreal
  have hF_real : (fun n => (∫⁻ x, ENNReal.ofReal (F n x) ∂μ).toReal) =ᶠ[atTop]
      (fun n => ∫ x, F n x ∂μ) := by
    filter_upwards [hF_int] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn (hF_nonneg n)]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (hF_nonneg n))
  rwa [liminf_congr hF_real] at hreal

/-- Extended dominated convergence with varying nonnegative real dominators. -/
theorem tendsto_integral_of_dominated_convergence_varying_aux
    {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {g : α → ℝ} {fn gn : ℕ → α → ℝ}
    (hf : Measurable f) (hfn : ∀ n, Measurable (fn n))
    (hg : Measurable g) (hgn : ∀ n, Measurable (gn n))
    (hgn_nonneg : ∀ n, 0 ≤ᵐ[μ] gn n) (hg_nonneg : 0 ≤ᵐ[μ] g)
    (hbound : ∀ n, ∀ᵐ x ∂μ, |fn n x| ≤ gn n x)
    (hfn_lim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (hgn_lim : ∀ᵐ x ∂μ, Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (gn n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)))
    (hg_int : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) < ∞) :
    Tendsto (fun n => ∫ x, fn n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hg_integrable : Integrable g μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable hg_nonneg).1 hg_int.ne
  have hgf : ∀ᵐ x ∂μ, |f x| ≤ g x := by
    filter_upwards [hfn_lim, hgn_lim, ae_all_iff.2 hbound] with x hfx hgx hx
    exact le_of_tendsto_of_tendsto ((continuous_abs.tendsto _).comp hfx) hgx
      (Eventually.of_forall hx)
  have hf_integrable : Integrable f μ := by
    apply Integrable.mono' hg_integrable hf.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hgf
  have hgn_fin : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (gn n x) ∂μ) < ∞ :=
    hint.eventually (Iio_mem_nhds hg_int)
  have hgn_integrable : ∀ᶠ n in atTop, Integrable (gn n) μ := by
    filter_upwards [hgn_fin] with n hn
    exact (lintegral_ofReal_ne_top_iff_integrable (hgn n).aestronglyMeasurable
      (hgn_nonneg n)).1 hn.ne
  have hfn_integrable : ∀ᶠ n in atTop, Integrable (fn n) μ := by
    filter_upwards [hgn_integrable] with n hn
    apply Integrable.mono' hn (hfn n).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hbound n
  have hIG_real : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (gn n x) ∂μ).toReal =
      ∫ x, gn n x ∂μ := by
    filter_upwards [hgn_integrable] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn (hgn_nonneg n)]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae (hgn_nonneg n))
  have hg_real : (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal = ∫ x, g x ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_integrable hg_nonneg]
    exact ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nonneg)
  have hIG : Tendsto (fun n => ∫ x, gn n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    have h := (ENNReal.tendsto_toReal hg_int.ne).comp hint
    rw [hg_real] at h
    exact h.congr' hIG_real
  have hIF_upper : atTop.IsBoundedUnder (· ≤ ·) (fun n => ∫ x, fn n x ∂μ) := by
    apply hIG.isBoundedUnder_le.mono_le
    filter_upwards [hfn_integrable, hgn_integrable] with n hfnn hgnn
    calc
      (∫ x, fn n x ∂μ) ≤ |∫ x, fn n x ∂μ| := le_abs_self _
      _ ≤ ∫ x, |fn n x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, gn n x ∂μ := integral_mono_ae hfnn.abs hgnn (hbound n)
  have hIF_lower : atTop.IsBoundedUnder (· ≥ ·) (fun n => ∫ x, fn n x ∂μ) := by
    apply hIG.neg.isBoundedUnder_ge.mono_ge
    filter_upwards [hfn_integrable, hgn_integrable] with n hfnn hgnn
    calc
      -(∫ x, gn n x ∂μ) ≤ -(∫ x, |fn n x| ∂μ) := by
        exact neg_le_neg (integral_mono_ae hfnn.abs hgnn (hbound n))
      _ ≤ -|∫ x, fn n x ∂μ| := by
        exact neg_le_neg abs_integral_le_integral_abs
      _ ≤ ∫ x, fn n x ∂μ := neg_abs_le _
  have hliminf_add : liminf ((fun n => ∫ x, gn n x ∂μ) + (fun n => ∫ x, fn n x ∂μ)) atTop =
      (∫ x, g x ∂μ) + liminf (fun n => ∫ x, fn n x ∂μ) atTop := by
    apply le_antisymm
    · simpa only [Pi.add_apply, hIG.limsup_eq] using
        (liminf_add_le (u := fun n => ∫ x, gn n x ∂μ)
          (v := fun n => ∫ x, fn n x ∂μ) hIG.isBoundedUnder_ge hIG.isBoundedUnder_le
          hIF_lower hIF_upper.isCoboundedUnder_ge)
    · rw [← hIG.liminf_eq]
      exact le_liminf_add hIG.isBoundedUnder_ge hIG.isBoundedUnder_le
        hIF_lower hIF_upper.isCoboundedUnder_ge
  have hIFneg_lower : atTop.IsBoundedUnder (· ≥ ·) (fun n => -∫ x, fn n x ∂μ) := by
    obtain ⟨b, hb⟩ := hIF_upper.eventually_le
    exact ⟨-b, hb.mono fun n hn => neg_le_neg hn⟩
  have hIFneg_upper : atTop.IsBoundedUnder (· ≤ ·) (fun n => -∫ x, fn n x ∂μ) := by
    obtain ⟨b, hb⟩ := hIF_lower.eventually_ge
    exact ⟨-b, hb.mono fun n hn => neg_le_neg hn⟩
  have hliminf_add_neg : liminf ((fun n => ∫ x, gn n x ∂μ) + (fun n => -∫ x, fn n x ∂μ)) atTop =
      (∫ x, g x ∂μ) + liminf (fun n => -∫ x, fn n x ∂μ) atTop := by
    apply le_antisymm
    · simpa only [Pi.add_apply, hIG.limsup_eq] using
        (liminf_add_le (u := fun n => ∫ x, gn n x ∂μ)
          (v := fun n => -∫ x, fn n x ∂μ) hIG.isBoundedUnder_ge hIG.isBoundedUnder_le
          hIFneg_lower hIFneg_upper.isCoboundedUnder_ge)
    · rw [← hIG.liminf_eq]
      exact le_liminf_add hIG.isBoundedUnder_ge hIG.isBoundedUnder_le
        hIFneg_lower hIFneg_upper.isCoboundedUnder_ge
  have hplus : (∫ x, (g + f) x ∂μ) ≤
      liminf (fun n => ∫ x, (gn n + fn n) x ∂μ) atTop := by
    apply integral_le_liminf_of_tendsto_ae_of_nonneg
      (fun n => (hgn n).add (hfn n)) (hg.add hf)
    · intro n
      filter_upwards [hgn_nonneg n, hbound n] with x hx hbx
      change 0 ≤ gn n x + fn n x
      linarith [neg_le_of_abs_le hbx]
    · filter_upwards [hg_nonneg, hgf] with x hx hfx
      change 0 ≤ g x + f x
      linarith [neg_le_of_abs_le hfx]
    · exact hgn_integrable.and hfn_integrable |>.mono fun n hn => hn.1.add hn.2
    · exact hg_integrable.add hf_integrable
    · filter_upwards [hgn_lim, hfn_lim] with x hgx hfx
      exact hgx.add hfx
    · let b : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + 1
      have hb_top : b ≠ ∞ := by simp [b, hg_int.ne]
      have hb : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (gn n x) ∂μ) ≤ b := by
        filter_upwards [(tendsto_order.1 hint).2 b (ENNReal.lt_add_right hg_int.ne one_ne_zero)] with n hn
        exact hn.le
      refine ⟨2 * b, by finiteness, ?_⟩
      filter_upwards [hb] with n hnb
      calc
        (∫⁻ x, ENNReal.ofReal ((gn n + fn n) x) ∂μ) ≤
            ∫⁻ x, ENNReal.ofReal (2 * gn n x) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hgn_nonneg n, hbound n] with x hx hbx
          apply ENNReal.ofReal_le_ofReal
          simp only [Pi.add_apply]
          linarith [le_of_abs_le hbx]
        _ = 2 * ∫⁻ x, ENNReal.ofReal (gn n x) ∂μ := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
          rw [lintegral_const_mul' _ _ (by finiteness)]
          norm_num
        _ ≤ 2 * b := by gcongr
  have hminus : (∫ x, (g - f) x ∂μ) ≤
      liminf (fun n => ∫ x, (gn n - fn n) x ∂μ) atTop := by
    apply integral_le_liminf_of_tendsto_ae_of_nonneg
      (fun n => (hgn n).sub (hfn n)) (hg.sub hf)
    · intro n
      filter_upwards [hgn_nonneg n, hbound n] with x hx hbx
      exact sub_nonneg.mpr (le_of_abs_le (abs_neg (fn n x) ▸ hbx))
    · filter_upwards [hg_nonneg, hgf] with x hx hfx
      exact sub_nonneg.mpr (le_of_abs_le (abs_neg (f x) ▸ hfx))
    · exact hgn_integrable.and hfn_integrable |>.mono fun n hn => hn.1.sub hn.2
    · exact hg_integrable.sub hf_integrable
    · filter_upwards [hgn_lim, hfn_lim] with x hgx hfx
      exact hgx.sub hfx
    · let b : ℝ≥0∞ := (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + 1
      have hb_top : b ≠ ∞ := by simp [b, hg_int.ne]
      have hb : ∀ᶠ n in atTop, (∫⁻ x, ENNReal.ofReal (gn n x) ∂μ) ≤ b := by
        filter_upwards [(tendsto_order.1 hint).2 b (ENNReal.lt_add_right hg_int.ne one_ne_zero)] with n hn
        exact hn.le
      refine ⟨2 * b, by finiteness, ?_⟩
      filter_upwards [hb] with n hnb
      calc
        (∫⁻ x, ENNReal.ofReal ((gn n - fn n) x) ∂μ) ≤
            ∫⁻ x, ENNReal.ofReal (2 * gn n x) ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hgn_nonneg n, hbound n] with x hx hbx
          apply ENNReal.ofReal_le_ofReal
          simp only [Pi.sub_apply]
          linarith [neg_le_of_abs_le hbx]
        _ = 2 * ∫⁻ x, ENNReal.ofReal (gn n x) ∂μ := by
          simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2)]
          rw [lintegral_const_mul' _ _ (by finiteness)]
          norm_num
        _ ≤ 2 * b := by gcongr
  have hplus_eq : (fun n => ∫ x, (gn n + fn n) x ∂μ) =ᶠ[atTop]
      (fun n => (∫ x, gn n x ∂μ) + ∫ x, fn n x ∂μ) := by
    filter_upwards [hgn_integrable, hfn_integrable] with n hgnn hfnn
    exact integral_add hgnn hfnn
  have hminus_eq : (fun n => ∫ x, (gn n - fn n) x ∂μ) =ᶠ[atTop]
      (fun n => (∫ x, gn n x ∂μ) - ∫ x, fn n x ∂μ) := by
    filter_upwards [hgn_integrable, hfn_integrable] with n hgnn hfnn
    exact integral_sub hgnn hfnn
  rw [liminf_congr hplus_eq] at hplus
  rw [liminf_congr hminus_eq] at hminus
  have hplus_head : (∫ x, (g + f) x ∂μ) = (∫ x, g x ∂μ) + ∫ x, f x ∂μ :=
    integral_add hg_integrable hf_integrable
  have hminus_head : (∫ x, (g - f) x ∂μ) = (∫ x, g x ∂μ) - ∫ x, f x ∂μ :=
    integral_sub hg_integrable hf_integrable
  have hliminf_add' : liminf (fun n => (∫ x, gn n x ∂μ) + ∫ x, fn n x ∂μ) atTop =
      (∫ x, g x ∂μ) + liminf (fun n => ∫ x, fn n x ∂μ) atTop := hliminf_add
  have hliminf_add_neg' : liminf (fun n => (∫ x, gn n x ∂μ) - ∫ x, fn n x ∂μ) atTop =
      (∫ x, g x ∂μ) + liminf (fun n => -∫ x, fn n x ∂μ) atTop := hliminf_add_neg
  rw [hplus_head, hliminf_add'] at hplus
  rw [hminus_head, hliminf_add_neg'] at hminus
  have hinf : (∫ x, f x ∂μ) ≤ liminf (fun n => ∫ x, fn n x ∂μ) atTop := by
    exact (add_le_add_iff_left (∫ x, g x ∂μ)).1 hplus
  have hneg_inf : -(∫ x, f x ∂μ) ≤ liminf (fun n => -∫ x, fn n x ∂μ) atTop := by
    apply (add_le_add_iff_left (∫ x, g x ∂μ)).1
    convert hminus using 1
  have hneg_eq : liminf (fun n => -∫ x, fn n x ∂μ) atTop =
      -limsup (fun n => ∫ x, fn n x ∂μ) atTop := by
    simpa using liminf_const_sub atTop (fun n => ∫ x, fn n x ∂μ) 0
      hIF_upper hIF_lower.isCoboundedUnder_le
  rw [hneg_eq, neg_le_neg_iff] at hneg_inf
  exact tendsto_of_le_liminf_of_limsup_le hinf hneg_inf hIF_upper hIF_lower

end MeasureTheory

namespace MeasureTheory

/-- A power bound for a nonnegative quantity dominated by a sum, uniform for all positive
exponents. -/
theorem rpow_le_factor_add_rpow {a b c : ℝ≥0} {q : ℝ} (hq : 0 < q) (habc : a ≤ b + c) :
    a ^ q ≤ 2 ^ (max (q - 1) 0) * (b ^ q + c ^ q) := by
  by_cases hq1 : q ≤ 1
  · simp only [max_eq_right (sub_nonpos.mpr hq1), NNReal.rpow_zero, one_mul]
    exact (NNReal.rpow_le_rpow habc hq.le).trans (NNReal.rpow_add_le_add_rpow b c hq.le hq1)
  · have h1q : 1 ≤ q := (not_le.mp hq1).le
    rw [max_eq_left (sub_nonneg.mpr h1q)]
    exact (NNReal.rpow_le_rpow habc hq.le).trans (NNReal.rpow_add_le_mul_rpow_add_rpow b c h1q)

/-- The extended integral of a real norm power is the corresponding power of the `Lᵖ`
quasinorm. -/
theorem lintegral_ofReal_norm_rpow_eq_eLpNorm_rpow {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {h : α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hh : AEStronglyMeasurable h μ) :
    (∫⁻ x, ENNReal.ofReal ((‖h x‖₊ : ℝ) ^ p.toReal) ∂μ) = eLpNorm h p μ ^ p.toReal := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' hp_top hh]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) ENNReal.toReal_nonneg,
    ← enorm_eq_nnnorm, ENNReal.ofReal_coe_nnreal]
  simpa only [one_div] using
    (ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp.ne' hp_top).ne'
      (∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂μ)).symm

end MeasureTheory

namespace MeasureTheory

set_option linter.unusedVariables false in
/-- Extended integration commutes with a nonnegative constant and a sum of real powers. -/
theorem lintegral_ofReal_const_mul_add_rpow {α : Type u} [MeasurableSpace α]
    {μ : Measure α} (c : ℝ≥0) {u v : α → ℝ≥0} (hu : Measurable u) (hv : Measurable v) (q : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((c : ℝ) * ((u x : ℝ) ^ q + (v x : ℝ) ^ q)) ∂μ) =
      (c : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal ((u x : ℝ) ^ q) ∂μ) +
        ∫⁻ x, ENNReal.ofReal ((v x : ℝ) ^ q) ∂μ) := by
  simp only [ENNReal.ofReal_mul (NNReal.coe_nonneg c),
    ENNReal.ofReal_add (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _), ENNReal.ofReal_coe_nnreal]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left' (by fun_prop)]

/-- For a positive exponent, convergence of powered extended nonnegative reals is equivalent to
convergence of their bases. -/
theorem tendsto_rpow_iff_tendsto {ι : Type*} {l : Filter ι} {u : ι → ℝ≥0∞}
    {a : ℝ≥0∞} {q : ℝ} (hq : 0 < q) :
    Tendsto (fun i => u i ^ q) l (𝓝 (a ^ q)) ↔ Tendsto u l (𝓝 a) := by
  constructor
  · intro h
    have h' := ((ENNReal.continuous_rpow_const (y := q⁻¹)).tendsto (a ^ q)).comp h
    change Tendsto (fun i => (u i ^ q) ^ q⁻¹) l (𝓝 ((a ^ q) ^ q⁻¹)) at h'
    simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one] using h'
  · intro h
    exact (ENNReal.continuous_rpow_const.tendsto a).comp h

/-- The real integral of a norm power is the real part of the corresponding powered `Lᵖ`
quasinorm. -/
theorem integral_norm_rpow_eq_toReal_eLpNorm_rpow {α : Type u} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {p : ℝ≥0∞} (hp : 0 < p) (hp_top : p ≠ ∞)
    (hh : MemLp h p μ) :
    (∫ x, ‖h x‖ ^ p.toReal ∂μ) = (eLpNorm h p μ ^ p.toReal).toReal := by
  have hi := hh.integrable_norm_rpow hp.ne' hp_top
  rw [← lintegral_ofReal_norm_rpow_eq_eLpNorm_rpow hp hp_top hh.aestronglyMeasurable]
  simp only [coe_nnnorm]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  exact (ENNReal.toReal_ofReal (integral_nonneg_of_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _))).symm

/-- The extended integral of the real norm power of a real-valued function is the corresponding
power of its `Lᵖ` quasinorm. -/
theorem lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {h : α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hh : AEStronglyMeasurable h μ) :
    (∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p.toReal) ∂μ) = eLpNorm h p μ ^ p.toReal := by
  simpa only [coe_nnnorm] using lintegral_ofReal_norm_rpow_eq_eLpNorm_rpow hp hp_top hh

/-- Extended integration of a constant times a sum of real norm powers, expressed without
NNReal-valued auxiliary functions. -/
theorem lintegral_ofReal_const_mul_add_norm_rpow {α : Type u} [MeasurableSpace α]
    {μ : Measure α} (c : ℝ≥0) {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v) (q : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((c : ℝ) * (‖u x‖ ^ q + ‖v x‖ ^ q)) ∂μ) =
      (c : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (‖u x‖ ^ q) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (‖v x‖ ^ q) ∂μ) := by
  simpa only [coe_nnnorm] using
    (lintegral_ofReal_const_mul_add_rpow c (u := fun x => ‖u x‖₊) (v := fun x => ‖v x‖₊)
      hu.nnnorm hv.nnnorm q)

/-- Lemma 1.34 for measurable representatives. The power-dominator argument applies uniformly
to all finite positive exponents. -/
theorem tendsto_eLpNorm_sub_iff_tendsto_eLpNorm_measurable_aux {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hfm : Measurable f) (hfnm : ∀ n, Measurable (fn n))
    (hf : MemLp f p μ) (hfn : ∀ n, MemLp (fn n) p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (fn n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  let C : ℝ≥0 := 2 ^ max (p.toReal - 1) 0
  have hCpow {a b c : ℝ≥0} (habc : a ≤ b + c) :
      a ^ p.toReal ≤ C * (b ^ p.toReal + c ^ p.toReal) :=
    rpow_le_factor_add_rpow hq habc
  have hfn_top (n : ℕ) : eLpNorm (fn n) p μ ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq.le (hfn n).eLpNorm_ne_top
  have hf_top : eLpNorm f p μ ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq.le hf.eLpNorm_ne_top
  constructor
  · intro hdiff
    apply (tendsto_rpow_iff_tendsto hq).1
    have hdiffpow : Tendsto (fun n => eLpNorm (fn n - f) p μ ^ p.toReal) atTop (𝓝 0) := by
      have h := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto 0).comp hdiff
      change Tendsto (fun n => eLpNorm (fn n - f) p μ ^ p.toReal) atTop
        (𝓝 ((0 : ℝ≥0∞) ^ p.toReal)) at h
      simpa [ENNReal.zero_rpow_of_pos hq] using h
    have hI : Tendsto (fun n => ∫ x, ‖fn n x‖ ^ p.toReal ∂μ) atTop
        (𝓝 (∫ x, ‖f x‖ ^ p.toReal ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence_varying_aux
        (g := fun x => (C : ℝ) * ((0 : ℝ) ^ p.toReal + ‖f x‖ ^ p.toReal))
        (gn := fun n x => (C : ℝ) *
          (‖(fn n - f) x‖ ^ p.toReal + ‖f x‖ ^ p.toReal))
      · fun_prop
      · intro n
        fun_prop
      · fun_prop
      · intro n
        fun_prop
      · intro n
        exact Eventually.of_forall fun x => by positivity
      · exact Eventually.of_forall fun x => by positivity
      · intro n
        exact Eventually.of_forall fun x => by
          have hbnn : ‖fn n x‖₊ ≤ ‖(fn n - f) x‖₊ + ‖f x‖₊ := by
            rw [← NNReal.coe_le_coe]
            simpa only [coe_nnnorm, NNReal.coe_add, Pi.sub_apply] using
              (calc
                ‖fn n x‖ = ‖(fn n - f) x + f x‖ := by congr 1; simp
                _ ≤ ‖(fn n - f) x‖ + ‖f x‖ := norm_add_le _ _)
          have hb := NNReal.coe_le_coe.2 (hCpow hbnn)
          simpa only [NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_add, coe_nnnorm,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hb
      · filter_upwards [hlim] with x hx
        exact hx.norm.rpow_const (Or.inr hq.le)
      · filter_upwards [hlim] with x hx
        have hdx : Tendsto (fun n => ‖(fn n - f) x‖) atTop (𝓝 0) := by
          simpa using (hx.sub_const (f x)).norm
        exact ((hdx.rpow_const (Or.inr hq.le)).add_const _).const_mul _
      · have hdom := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
          (hdiffpow.add (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => eLpNorm f p μ ^ p.toReal) atTop
              (𝓝 (eLpNorm f p μ ^ p.toReal)))) (Or.inr ENNReal.coe_ne_top)
        have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((C : ℝ) *
            (‖(fn n - f) x‖ ^ p.toReal + ‖f x‖ ^ p.toReal)) ∂μ) =
            (C : ℝ≥0∞) * (eLpNorm (fn n - f) p μ ^ p.toReal +
              eLpNorm f p μ ^ p.toReal) := by
          rw [lintegral_ofReal_const_mul_add_norm_rpow C ((hfnm n).sub hfm) hfm p.toReal]
          rw [lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top
              ((hfn n).sub hf).aestronglyMeasurable,
            lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top hf.aestronglyMeasurable]
        have heq0 : (∫⁻ x, ENNReal.ofReal ((C : ℝ) *
            ((0 : ℝ) ^ p.toReal + ‖f x‖ ^ p.toReal)) ∂μ) =
            (C : ℝ≥0∞) * (0 + eLpNorm f p μ ^ p.toReal) := by
          have h := lintegral_ofReal_const_mul_add_norm_rpow C (μ := μ)
            (u := fun _ : α => (0 : ℝ)) (v := f) measurable_const hfm p.toReal
          simp only [norm_zero, Real.zero_rpow hq.ne', zero_add,
          ENNReal.ofReal_zero, lintegral_zero] at h ⊢
          rw [h, lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top
            hf.aestronglyMeasurable]
        rw [heq0]
        simpa only [heq] using hdom
      · have h := lintegral_ofReal_const_mul_add_norm_rpow C (μ := μ)
          (u := fun _ : α => (0 : ℝ)) (v := f) measurable_const hfm p.toReal
        simp only [norm_zero, Real.zero_rpow hq.ne', zero_add,
          ENNReal.ofReal_zero, lintegral_zero] at h ⊢
        rw [h, lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top
          hf.aestronglyMeasurable]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top hf_top.lt_top
    apply (ENNReal.tendsto_toReal_iff hfn_top hf_top).1
    simpa only [integral_norm_rpow_eq_toReal_eLpNorm_rpow hp hp_top (hfn _),
      integral_norm_rpow_eq_toReal_eLpNorm_rpow hp hp_top hf] using hI
  · intro hnorm
    apply (tendsto_rpow_iff_tendsto (a := (0 : ℝ≥0∞)) hq).1
    simp only [ENNReal.zero_rpow_of_pos hq]
    have hnormpow : Tendsto (fun n => eLpNorm (fn n) p μ ^ p.toReal) atTop
        (𝓝 (eLpNorm f p μ ^ p.toReal)) := (tendsto_rpow_iff_tendsto hq).2 hnorm
    have hI0 : Tendsto (fun n => ∫ x, ‖(fn n - f) x‖ ^ p.toReal ∂μ) atTop
        (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence_varying_aux
        (f := fun _ : α => (0 : ℝ))
        (g := fun x => (C : ℝ) * (‖f x‖ ^ p.toReal + ‖f x‖ ^ p.toReal))
        (gn := fun n x => (C : ℝ) * (‖fn n x‖ ^ p.toReal + ‖f x‖ ^ p.toReal))
      · fun_prop
      · intro n
        fun_prop
      · fun_prop
      · intro n
        fun_prop
      · intro n
        exact Eventually.of_forall fun x => by positivity
      · exact Eventually.of_forall fun x => by positivity
      · intro n
        exact Eventually.of_forall fun x => by
          have hbnn : ‖(fn n - f) x‖₊ ≤ ‖fn n x‖₊ + ‖f x‖₊ := by
            rw [← NNReal.coe_le_coe]
            simpa only [coe_nnnorm, NNReal.coe_add, Pi.sub_apply] using norm_sub_le (fn n x) (f x)
          have hb := NNReal.coe_le_coe.2 (hCpow hbnn)
          simpa only [NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_add, coe_nnnorm,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hb
      · filter_upwards [hlim] with x hx
        simpa [Real.zero_rpow hq.ne'] using ((hx.sub_const (f x)).norm.rpow_const (Or.inr hq.le))
      · filter_upwards [hlim] with x hx
        exact ((hx.norm.rpow_const (Or.inr hq.le)).add_const _).const_mul _
      · have hdom := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
          (hnormpow.add (tendsto_const_nhds :
            Tendsto (fun _ : ℕ => eLpNorm f p μ ^ p.toReal) atTop
              (𝓝 (eLpNorm f p μ ^ p.toReal)))) (Or.inr ENNReal.coe_ne_top)
        have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal ((C : ℝ) *
            (‖fn n x‖ ^ p.toReal + ‖f x‖ ^ p.toReal)) ∂μ) =
            (C : ℝ≥0∞) * (eLpNorm (fn n) p μ ^ p.toReal + eLpNorm f p μ ^ p.toReal) := by
          rw [lintegral_ofReal_const_mul_add_norm_rpow C (hfnm n) hfm p.toReal]
          rw [lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top
              (hfn n).aestronglyMeasurable,
            lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top hf.aestronglyMeasurable]
        have heq0 : (∫⁻ x, ENNReal.ofReal ((C : ℝ) *
            (‖f x‖ ^ p.toReal + ‖f x‖ ^ p.toReal)) ∂μ) =
            (C : ℝ≥0∞) * (eLpNorm f p μ ^ p.toReal + eLpNorm f p μ ^ p.toReal) := by
          rw [lintegral_ofReal_const_mul_add_norm_rpow C hfm hfm p.toReal]
          rw [lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top hf.aestronglyMeasurable]
        rw [heq0]
        simpa only [heq] using hdom
      · rw [lintegral_ofReal_const_mul_add_norm_rpow C hfm hfm p.toReal]
        rw [lintegral_ofReal_realNorm_rpow_eq_eLpNorm_rpow hp hp_top hf.aestronglyMeasurable]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hf_top.lt_top, hf_top.lt_top⟩)
    have hI : Tendsto (fun n => ∫ x, ‖(fn n - f) x‖ ^ p.toReal ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using hI0
    have hI' : Tendsto (fun n => (eLpNorm (fn n - f) p μ ^ p.toReal).toReal) atTop (𝓝 0) := by
      simpa only [integral_norm_rpow_eq_toReal_eLpNorm_rpow hp hp_top ((hfn _).sub hf),
        ENNReal.toReal_zero] using hI
    exact (ENNReal.tendsto_toReal_zero_iff (fun n =>
      ENNReal.rpow_ne_top_of_nonneg hq.le ((hfn n).sub hf).eLpNorm_ne_top)).1 hI'

/-- [kallenberg2021], Lemma 1.34. Under a.e. convergence in `Lᵖ`, quasinorm
convergence of the differences is equivalent to convergence of the norms. -/
theorem tendsto_eLpNorm_sub_iff_tendsto_eLpNorm_aux {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp_top : p ≠ ∞) (hf : MemLp f p μ) (hfn : ∀ n, MemLp (fn n) p μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) ↔
      Tendsto (fun n => eLpNorm (fn n) p μ) atTop (𝓝 (eLpNorm f p μ)) := by
  let F := hf.aestronglyMeasurable.mk f
  let Fn := fun n => (hfn n).aestronglyMeasurable.mk (fn n)
  have hFae : f =ᵐ[μ] F := hf.aestronglyMeasurable.ae_eq_mk
  have hFnae (n : ℕ) : fn n =ᵐ[μ] Fn n := (hfn n).aestronglyMeasurable.ae_eq_mk
  have hF : MemLp F p μ := (memLp_congr_ae hFae).1 hf
  have hFn (n : ℕ) : MemLp (Fn n) p μ := (memLp_congr_ae (hFnae n)).1 (hfn n)
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)) := by
    filter_upwards [hlim, hFae, ae_all_iff.2 hFnae] with x hx hFx hFnx
    have heq : (fun n => Fn n x) =ᶠ[atTop] fun n => fn n x :=
      Eventually.of_forall fun n => (hFnx n).symm
    have hx' : Tendsto (fun n => Fn n x) atTop (𝓝 (f x)) := hx.congr' heq.symm
    rwa [← hFx]
  have h := tendsto_eLpNorm_sub_iff_tendsto_eLpNorm_measurable_aux hp hp_top
    hf.aestronglyMeasurable.measurable_mk
    (fun n => (hfn n).aestronglyMeasurable.measurable_mk) hF hFn hlim'
  have hdiff_eq (n : ℕ) : eLpNorm (Fn n - F) p μ = eLpNorm (fn n - f) p μ :=
    eLpNorm_congr_ae ((hFnae n).symm.sub hFae.symm)
  have hnorm_eq (n : ℕ) : eLpNorm (Fn n) p μ = eLpNorm (fn n) p μ :=
    eLpNorm_congr_ae (hFnae n).symm
  have hFNorm : eLpNorm F p μ = eLpNorm f p μ := eLpNorm_congr_ae hFae.symm
  simpa only [Fn, F, hdiff_eq, hnorm_eq, hFNorm] using h

/-- For `0 < p < 1`, an `Lᵖ`-Cauchy sequence has a geometrically controlled subsequence which
converges pointwise almost everywhere. -/
theorem exists_strictMono_ae_tendsto_of_cauchy_eLpNorm_lt_one {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp1 : p < 1) (hf : ∀ n, AEStronglyMeasurable (fn n) μ)
    (hcauchy : Tendsto (fun mn : ℕ × ℕ => eLpNorm (fn mn.1 - fn mn.2) p μ)
      atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ N n m : ℕ, N ≤ n → N ≤ m →
        eLpNorm (fn (ns n) - fn (ns m)) p μ < (2⁻¹ : ℝ≥0∞) ^ N) ∧
      ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n => fn (ns n) x) atTop (𝓝 l) := by
  have hp_top : p ≠ ∞ := ne_top_of_lt (hp1.trans_le le_top)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hq1 : p.toReal < 1 := (ENNReal.toReal_lt_toReal hp_top ENNReal.one_ne_top).2 hp1
  have hN (N : ℕ) : ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M,
      eLpNorm (fn m - fn n) p μ < (2⁻¹ : ℝ≥0∞) ^ N := by
    have hB0 : (2⁻¹ : ℝ≥0∞) ≠ 0 := by simp
    have hB : (0 : ℝ≥0∞) < (2⁻¹ : ℝ≥0∞) ^ N :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ hB0)
    obtain ⟨⟨a, b⟩, h⟩ := eventually_atTop.1
      (hcauchy.eventually (Iio_mem_nhds hB))
    exact ⟨max a b, fun m hm n hn => h (m, n)
      ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩⟩
  choose N hN using hN
  let ns : ℕ → ℕ := Nat.rec (N 0) (fun k ih => max (N (k + 1)) (max (N k) (ih + 1)))
  have hnsN (k : ℕ) : N k ≤ ns k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_max_left _ _
  have hns : StrictMono ns := strictMono_nat_of_lt_succ fun k => by
    apply lt_of_lt_of_le (Nat.lt_succ_self (ns k))
    exact le_max_of_le_right (le_max_right _ _)
  have hstep (k : ℕ) : eLpNorm (fn (ns (k + 1)) - fn (ns k)) p μ <
      (2⁻¹ : ℝ≥0∞) ^ k := by
    apply hN k (ns (k + 1)) _ (ns k) (hnsN k)
    exact le_max_of_le_right (le_max_left _ _)
  have hpow_eq (n m : ℕ) : eLpNorm (fn n - fn m) p μ ^ p.toReal =
      ∫⁻ x, ‖(fn n - fn m) x‖ₑ ^ p.toReal ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp.ne' hp_top ((hf n).sub (hf m))]
    simpa only [one_div] using ENNReal.rpow_inv_rpow hq.ne'
      (∫⁻ x, ‖(fn n - fn m) x‖ₑ ^ p.toReal ∂μ)
  have hBpow : ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal < ∞ := by
    have hgeo := (tsum_geometric_lt_top (r := (2⁻¹ : ℝ≥0∞) ^ p.toReal)).2
      (ENNReal.rpow_lt_one (by norm_num) hq)
    have heq (k : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal =
        ((2⁻¹ : ℝ≥0∞) ^ p.toReal) ^ k := by
      calc
        ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal = (2⁻¹ : ℝ≥0∞) ^ ((k : ℝ) * p.toReal) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        _ = ((2⁻¹ : ℝ≥0∞) ^ p.toReal) ^ k := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]
    simpa only [heq] using hgeo
  have hInt : (∫⁻ x, ∑' k : ℕ, ‖(fn (ns (k + 1)) - fn (ns k)) x‖ₑ ^ p.toReal ∂μ) ≤
      ∑' k : ℕ, ((2⁻¹ : ℝ≥0∞) ^ k) ^ p.toReal := by
    rw [lintegral_tsum (fun k => ((hf (ns (k + 1))).sub (hf (ns k))).enorm.pow_const _)]
    apply ENNReal.tsum_le_tsum fun k => ?_
    rw [← hpow_eq]
    exact ENNReal.rpow_le_rpow (hstep k).le hq.le
  have hfin : ∀ᵐ x ∂μ, ∑' k : ℕ, ‖(fn (ns (k + 1)) - fn (ns k)) x‖ₑ ^ p.toReal < ∞ :=
    ae_lt_top' (AEMeasurable.tsum fun k =>
      ((hf (ns (k + 1))).sub (hf (ns k))).enorm.pow_const _)
      (hInt.trans_lt hBpow).ne
  have hsum : ∀ᵐ x ∂μ, Summable fun k : ℕ => fn (ns (k + 1)) x - fn (ns k) x := by
    filter_upwards [hfin] with x hx
    have hpows : Summable fun k : ℕ =>
        (‖(fn (ns (k + 1)) - fn (ns k)) x‖ₑ ^ p.toReal).toReal :=
      ENNReal.summable_toReal hx.ne
    apply Summable.of_norm_bounded_eventually_nat hpows
    filter_upwards [hpows.tendsto_atTop_zero.eventually (Iio_mem_nhds zero_lt_one)] with k hk
    have hkpow : ‖(fn (ns (k + 1)) - fn (ns k)) x‖ ^ p.toReal < 1 := by
      rw [← toReal_enorm, ENNReal.toReal_rpow]
      simpa only [Pi.sub_apply] using hk
    have hk1 : ‖(fn (ns (k + 1)) - fn (ns k)) x‖ ≤ 1 := by
      by_contra! h
      exact (not_le_of_gt (Real.one_lt_rpow h hq)) hkpow.le
    calc
      ‖fn (ns (k + 1)) x - fn (ns k) x‖ ≤
          ‖fn (ns (k + 1)) x - fn (ns k) x‖ ^ p.toReal :=
        Real.self_le_rpow_of_le_one (norm_nonneg _) hk1 hq1.le
      _ = (‖(fn (ns (k + 1)) - fn (ns k)) x‖ₑ ^ p.toReal).toReal := by
        rw [← toReal_enorm, ENNReal.toReal_rpow]
        simp only [Pi.sub_apply]
  refine ⟨ns, hns, ?_, ?_⟩
  · intro N n m hn hm
    exact hN N (ns n) ((hnsN N).trans (hns.monotone hn))
      (ns m) ((hnsN N).trans (hns.monotone hm))
  · filter_upwards [hsum] with x hx
    have hx_sum := hx.hasSum.tendsto_sum_nat
    rw [funext fun n => Finset.sum_range_sub (fun m => fn (ns m) x) n] at hx_sum
    exact ⟨∑' k, (fn (ns (k + 1)) x - fn (ns k) x) + fn (ns 0) x,
      by simpa using hx_sum.add_const (fn (ns 0) x)⟩

/-- [kallenberg2021], Lemma 1.33 for measurable real-valued functions. -/
theorem exists_memLp_tendsto_of_cauchy_eLpNorm_measurable_aux {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp1 : p < 1) (hfnm : ∀ n, Measurable (fn n))
    (hfn : ∀ n, MemLp (fn n) p μ)
    (hcauchy : Tendsto (fun mn : ℕ × ℕ => eLpNorm (fn mn.1 - fn mn.2) p μ)
      atTop (𝓝 0)) :
    ∃ f : α → ℝ, Measurable f ∧ MemLp f p μ ∧
      Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) := by
  have hp_top : p ≠ ∞ := ne_top_of_lt (hp1.trans_le le_top)
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
  have hq1 : p.toReal < 1 := (ENNReal.toReal_lt_toReal hp_top ENNReal.one_ne_top).2 hp1
  obtain ⟨ns, hns, htail, hlim⟩ := exists_strictMono_ae_tendsto_of_cauchy_eLpNorm_lt_one hp hp1
    (fun n => (hfnm n).aestronglyMeasurable) hcauchy
  obtain ⟨f, hfm, hlimf⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (hfnm (ns n)).aestronglyMeasurable) hlim
  have hB : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ i ≠ ∞ := by simp
  have hsub : Tendsto (fun n => eLpNorm (fn (ns n) - f) p μ) atTop (𝓝 0) :=
    Lp.cauchy_tendsto_of_tendsto (fun n => (hfnm (ns n)).aestronglyMeasurable) f hB htail hlimf
  have hfLp : MemLp f p μ := by
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hsub 1 zero_lt_one
    have hNfin : eLpNorm (fn (ns N) - f) p μ ≠ ∞ :=
      ((hN N le_rfl).trans_lt ENNReal.one_lt_top).ne
    have htri := eLpNorm_add_le_rpow_sum_rpow_aux (μ := μ) (f := fn (ns N)) (g := f - fn (ns N))
      (hfnm (ns N)) (hfm.measurable.sub (hfnm (ns N))) hq hq1.le
    rw [ENNReal.ofReal_toReal hp_top] at htri
    calc
      eLpNorm f p μ = eLpNorm (fn (ns N) + (f - fn (ns N))) p μ := by congr 2; abel
      _ ≤ ((eLpNorm (fn (ns N)) p μ ^ p.toReal +
          eLpNorm (f - fn (ns N)) p μ ^ p.toReal) ^ (1 / p.toReal)) := htri
      _ < ∞ := by
        apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
        apply (ENNReal.add_lt_top.2 ⟨_, _⟩).ne
        · exact (ENNReal.rpow_ne_top_of_nonneg hq.le (hfn (ns N)).eLpNorm_ne_top).lt_top
        · rw [eLpNorm_sub_comm]
          exact (ENNReal.rpow_ne_top_of_nonneg hq.le hNfin).lt_top
  refine ⟨f, hfm.measurable, hfLp, ?_⟩
  apply (tendsto_rpow_iff_tendsto (a := (0 : ℝ≥0∞)) hq).1
  simp only [ENNReal.zero_rpow_of_pos hq]
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨0, fun n _ => by simp [hε_top]⟩
  · let δ : ℝ≥0∞ := (ε / 2) ^ (1 / p.toReal)
    have hδ : 0 < δ := ENNReal.rpow_pos_of_nonneg
      (ENNReal.div_pos_iff.mpr ⟨hε.ne', by finiteness⟩) (by positivity)
    have hδpow : δ ^ p.toReal = ε / 2 := by
      dsimp [δ]
      rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hsub.eventually (Iio_mem_nhds hδ))
    obtain ⟨⟨a, b⟩, hc⟩ := eventually_atTop.1 (hcauchy.eventually (Iio_mem_nhds hδ))
    let M := max a b
    let K := max M N
    have hMK : M ≤ ns K := (le_max_left _ _).trans (hns.le_apply)
    have hNK : N ≤ K := le_max_right _ _
    refine ⟨M, fun n hn => ?_⟩
    have hA : eLpNorm (fn n - fn (ns K)) p μ < δ :=
      hc (n, ns K) ⟨le_trans (le_max_left _ _) hn,
        (le_max_right a b).trans hMK⟩
    have hB' : eLpNorm (fn (ns K) - f) p μ < δ := hN K hNK
    have htri := eLpNorm_add_le_rpow_sum_rpow_aux (μ := μ)
      (f := fn n - fn (ns K)) (g := fn (ns K) - f)
      ((hfnm n).sub (hfnm (ns K))) ((hfnm (ns K)).sub hfm.measurable) hq hq1.le
    rw [ENNReal.ofReal_toReal hp_top] at htri
    have hdecomp : eLpNorm (fn n - f) p μ ≤
        ((eLpNorm (fn n - fn (ns K)) p μ ^ p.toReal +
          eLpNorm (fn (ns K) - f) p μ ^ p.toReal) ^ (1 / p.toReal)) := by
      convert htri using 2
      abel
    have hpow : eLpNorm (fn n - f) p μ ^ p.toReal ≤
        eLpNorm (fn n - fn (ns K)) p μ ^ p.toReal +
          eLpNorm (fn (ns K) - f) p μ ^ p.toReal := by
      calc
        _ ≤ ((eLpNorm (fn n - fn (ns K)) p μ ^ p.toReal +
            eLpNorm (fn (ns K) - f) p μ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal :=
          ENNReal.rpow_le_rpow hdecomp hq.le
        _ = _ := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    exact (hpow.trans_lt (ENNReal.add_lt_add (ENNReal.rpow_lt_rpow hA hq)
      (ENNReal.rpow_lt_rpow hB' hq))).le.trans_eq (by rw [hδpow, ENNReal.add_halves])

/-- [kallenberg2021], Lemma 1.33, case `0 < p < 1`. Every function-level Cauchy
sequence for the `Lᵖ` quasinorm has an `Lᵖ` limit in the same quasinorm. -/
theorem exists_memLp_tendsto_of_cauchy_eLpNorm_aux {α : Type u}
    [MeasurableSpace α] {μ : Measure α} {fn : ℕ → α → ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hp1 : p < 1) (hfn : ∀ n, MemLp (fn n) p μ)
    (hcauchy : Tendsto (fun mn : ℕ × ℕ => eLpNorm (fn mn.1 - fn mn.2) p μ)
      atTop (𝓝 0)) :
    ∃ f : α → ℝ, MemLp f p μ ∧ Tendsto (fun n => eLpNorm (fn n - f) p μ) atTop (𝓝 0) := by
  let Fn := fun n => (hfn n).aestronglyMeasurable.mk (fn n)
  have hFnae (n : ℕ) : fn n =ᵐ[μ] Fn n := (hfn n).aestronglyMeasurable.ae_eq_mk
  have hFn (n : ℕ) : MemLp (Fn n) p μ := (memLp_congr_ae (hFnae n)).1 (hfn n)
  have hc : Tendsto (fun mn : ℕ × ℕ => eLpNorm (Fn mn.1 - Fn mn.2) p μ)
      atTop (𝓝 0) := by
    apply hcauchy.congr'
    exact Eventually.of_forall fun mn => eLpNorm_congr_ae ((hFnae mn.1).sub (hFnae mn.2))
  obtain ⟨f, hfm, hf, ht⟩ := exists_memLp_tendsto_of_cauchy_eLpNorm_measurable_aux hp hp1
    (fun n => (hfn n).aestronglyMeasurable.measurable_mk) hFn hc
  refine ⟨f, hf, ?_⟩
  apply ht.congr'
  exact Eventually.of_forall fun n => eLpNorm_congr_ae ((hFnae n).symm.sub EventuallyEq.rfl)

-- r1 helpers
section R1Helpers

/-- Truncated step of Minkowski's integral inequality ([kallenberg2021], Corollary 1.32), for
`1 < p`: if `H` is bounded by `t ↦ ∫⁻ s, g s t ∂μ` and `∫⁻ H ^ p` is finite, then the `Lᵖ`
seminorm of `H` is bounded by the integral over `s` of the `Lᵖ` seminorms of `g s`. -/
theorem lintegral_rpow_le_of_le_lintegral {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {μ : Measure S} {ν : Measure T} [SFinite μ] [SFinite ν]
    {g : S → T → ℝ≥0∞} (hg : Measurable (uncurry g)) {p : ℝ} (hp : 1 < p)
    {H : T → ℝ≥0∞} (hH : Measurable H) (hHF : ∀ t, H t ≤ ∫⁻ s, g s t ∂μ)
    (hfin : ∫⁻ t, H t ^ p ∂ν ≠ ∞) :
    (∫⁻ t, H t ^ p ∂ν) ^ (1 / p) ≤ ∫⁻ s, (∫⁻ t, g s t ^ p ∂ν) ^ (1 / p) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨q, hpq⟩ : ∃ q : ℝ, q.HolderConjugate p :=
    ⟨_, (Real.HolderConjugate.conjExponent hp).symm⟩
  have hq_mul : (p - 1) * q = p := hpq.symm.sub_one_mul_conj
  have hq1 : 0 ≤ 1 / q := (one_div_pos.2 hpq.pos).le
  set I := ∫⁻ t, H t ^ p ∂ν with hI_def
  set R := ∫⁻ s, (∫⁻ t, g s t ^ p ∂ν) ^ (1 / p) ∂μ with hR_def
  have hgs : ∀ s, Measurable (g s) := fun s => hg.comp measurable_prodMk_left
  have hgt : ∀ t, Measurable (fun s => g s t) := fun t => hg.comp measurable_prodMk_right
  have hprod : AEMeasurable (uncurry fun s t => H t ^ (p - 1) * g s t) (μ.prod ν) := by
    show AEMeasurable (fun x : S × T => H x.2 ^ (p - 1) * g x.1 x.2) (μ.prod ν)
    exact (((hH.pow_const (p - 1)).comp measurable_snd).mul hg).aemeasurable
  have key : I ≤ I ^ (1 / q) * R := by
    calc I = ∫⁻ t, H t ^ (p - 1) * H t ∂ν := by
          refine lintegral_congr fun t => ?_
          have : H t ^ p = H t ^ ((p - 1) + 1) := by congr 1; ring
          rw [this, ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]
      _ ≤ ∫⁻ t, H t ^ (p - 1) * ∫⁻ s, g s t ∂μ ∂ν :=
          lintegral_mono fun t => by gcongr; exact hHF t
      _ = ∫⁻ t, ∫⁻ s, H t ^ (p - 1) * g s t ∂μ ∂ν := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul _ (hgt t)]
      _ = ∫⁻ s, ∫⁻ t, H t ^ (p - 1) * g s t ∂ν ∂μ := (lintegral_lintegral_swap hprod).symm
      _ ≤ ∫⁻ s, I ^ (1 / q) * (∫⁻ t, g s t ^ p ∂ν) ^ (1 / p) ∂μ := by
          refine lintegral_mono fun s => ?_
          have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
            (hH.pow_const (p - 1)).aemeasurable (hgs s).aemeasurable
          have hpow : ∀ t, (H t ^ (p - 1)) ^ q = H t ^ p := fun t => by
            rw [← ENNReal.rpow_mul, hq_mul]
          simp only [Pi.mul_apply, hpow] at h
          exact h
      _ = I ^ (1 / q) * R :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq1 hfin)
  by_cases hI0 : I = 0
  · rw [hI0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
    exact zero_le
  · have hsplit : I ^ (1 / q) * I ^ (1 / p) = I := by
      rw [← ENNReal.rpow_add _ _ hI0 hfin, one_div, one_div, hpq.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have hq0 : I ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hI0) hfin).ne'
    have hqt : I ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq1 hfin
    have h2 : I ^ (1 / q) * I ^ (1 / p) ≤ I ^ (1 / q) * R := hsplit.trans_le key
    exact (ENNReal.mul_le_mul_iff_right hq0 hqt).1 h2

/-- Minkowski's integral inequality for nonnegative functions ([kallenberg2021],
Corollary 1.32, in `ℝ≥0∞` form): for `1 ≤ p < ∞`, the `Lᵖ(ν)` seminorm of `t ↦ ∫⁻ s, g s t ∂μ`
is at most the `μ`-integral of the `Lᵖ(ν)` seminorms of the sections `g s`. -/
theorem lintegral_rpow_lintegral_le {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {μ : Measure S} {ν : Measure T} [SFinite μ] [SigmaFinite ν]
    {g : S → T → ℝ≥0∞} (hg : Measurable (uncurry g)) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ t, (∫⁻ s, g s t ∂μ) ^ p ∂ν) ^ (1 / p) ≤
      ∫⁻ s, (∫⁻ t, g s t ^ p ∂ν) ^ (1 / p) ∂μ := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap hg.aemeasurable).symm.le
  have hp0 : 0 < p := zero_lt_one.trans hp1
  set F : T → ℝ≥0∞ := fun t => ∫⁻ s, g s t ∂μ with hF_def
  have hF : Measurable F := hg.lintegral_prod_left
  set H : ℕ → T → ℝ≥0∞ :=
    fun n => (spanningSets ν n).indicator (fun t => min (F t) (n : ℝ≥0∞)) with hH_def
  have hHm : ∀ n, Measurable (H n) := fun n =>
    (hF.min measurable_const).indicator (measurableSet_spanningSets ν n)
  have hHmono : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t, H m t ≤ H n t := by
    intro m n hmn t
    calc H m t ≤ (spanningSets ν m).indicator (fun t => min (F t) (n : ℝ≥0∞)) t :=
          Set.indicator_le_indicator (min_le_min_left _ (by exact_mod_cast hmn))
      _ ≤ H n t :=
          Set.indicator_le_indicator_of_subset (spanningSets_mono hmn) (fun _ => zero_le) t
  have hHF : ∀ n t, H n t ≤ F t := by
    intro n t
    simp only [hH_def, Set.indicator]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hHsup : ∀ t, ⨆ n, H n t = F t := by
    intro t
    refine le_antisymm (iSup_le fun n => hHF n t) ?_
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (hc.trans_le le_top).ne
    set N := max k (spanningSetsIndex ν t)
    have hmem : t ∈ spanningSets ν N :=
      spanningSets_mono (le_max_right _ _) (mem_spanningSetsIndex ν t)
    have hkN : (k : ℝ≥0∞) ≤ N := by exact_mod_cast le_max_left _ _
    have : c < H N t := by
      simp only [hH_def, Set.indicator_of_mem hmem]
      exact lt_min hc (hk.trans_le hkN)
    exact this.trans_le (le_iSup (fun n => H n t) N)
  have hfin : ∀ n, ∫⁻ t, H n t ^ p ∂ν ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top (b := ∫⁻ t, (spanningSets ν n).indicator
      (fun _ => (n : ℝ≥0∞) ^ p) t ∂ν) ?_ (lintegral_mono fun t => ?_)
    · rw [lintegral_indicator_const (measurableSet_spanningSets ν n)]
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
        (measure_spanningSets_lt_top ν n).ne
    · by_cases ht : t ∈ spanningSets ν n
      · simp only [hH_def, Set.indicator_of_mem ht]
        exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
      · simp only [hH_def, Set.indicator_of_notMem ht, ENNReal.zero_rpow_of_pos hp0]
        exact le_rfl
  have hI : ∫⁻ t, F t ^ p ∂ν = ⨆ n, ∫⁻ t, H n t ^ p ∂ν := by
    rw [← lintegral_iSup (fun n => (hHm n).pow_const p)
      (fun m n hmn t => ENNReal.rpow_le_rpow (hHmono hmn t) hp0.le)]
    refine lintegral_congr fun t => ?_
    have h := (ENNReal.orderIsoRpow p hp0).map_iSup (fun n => H n t)
    simp only [ENNReal.orderIsoRpow_apply, hHsup t] at h
    exact h
  show (∫⁻ t, F t ^ p ∂ν) ^ (1 / p) ≤ _
  rw [hI]
  have h := (ENNReal.orderIsoRpow (1 / p) (one_div_pos.2 hp0)).map_iSup
    (fun n => ∫⁻ t, H n t ^ p ∂ν)
  simp only [ENNReal.orderIsoRpow_apply] at h
  rw [h]
  exact iSup_le fun n => lintegral_rpow_le_of_le_lintegral hg hp1 (hHm n) (hHF n) (hfin n)

end R1Helpers
