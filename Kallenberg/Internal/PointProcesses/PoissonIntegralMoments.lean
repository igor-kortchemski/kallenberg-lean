/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments

/-! # Auxiliary results ([kallenberg2021], 15.22)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DoublePoissonIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-- [kallenberg2021], Lemma 15.22 (iii), first identity: `E (ξ f)² = μ f² + (μ f)²` in `[0, ∞]`, for
a measurable `f : S → [0, ∞]`. -/
theorem lintegral_sq_poisson {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ s, f s ∂ξ ω) ^ 2 ∂P = ∫⁻ s, f s ^ 2 ∂μ + (∫⁻ s, f s ∂μ) ^ 2 := by
  have : SigmaFinite μ := hξ.sigmaFinite
  let A : ℕ → Set S := fun n => spanningSets μ n
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n => measurableSet_spanningSets μ n
  let φ : ℕ → SimpleFunc S ℝ≥0∞ := fun n => (SimpleFunc.eapprox f n).restrict (A n)
  have hφ_apply : ∀ n s, φ n s = (A n).indicator (fun x => (SimpleFunc.eapprox f n) x) s := by
    intro n s
    exact SimpleFunc.restrict_apply (SimpleFunc.eapprox f n) (hAmeas n) s
  have hφtop : ∀ n, ∀ y ∈ (φ n).range, y ≠ ∞ := by
    intro n y hy hyne
    have hr := (SimpleFunc.mem_restrict_range (f := SimpleFunc.eapprox f n) (s := A n)
      (hAmeas n)).mp hy
    rcases hr with ⟨h0, _⟩ | ⟨x, _, hx⟩
    · exact ENNReal.zero_ne_top (h0.symm.trans hyne)
    · exact ne_of_lt (SimpleFunc.eapprox_lt_top f n x) (hx.trans hyne)
  have hφfin : ∀ n, ∀ y ∈ (φ n).range, y ≠ 0 → μ ((φ n) ⁻¹' {y}) < ∞ := by
    intro n y _ hyne
    rw [show φ n = (SimpleFunc.eapprox f n).restrict (A n) from rfl,
      SimpleFunc.restrict_preimage_singleton (SimpleFunc.eapprox f n) (hAmeas n) hyne]
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) (measure_spanningSets_lt_top μ n)
  have hφ_le_f : ∀ n s, φ n s ≤ f s := by
    intro n s
    rw [hφ_apply]
    by_cases hs : s ∈ A n
    · rw [Set.indicator_of_mem hs, ← SimpleFunc.iSup_eapprox_apply hf s]
      exact le_iSup (fun k => (SimpleFunc.eapprox f k) s) n
    · rw [Set.indicator_of_notMem hs]
      exact bot_le
  have hφ_mono : Monotone φ := by
    intro m n hmn s
    rw [hφ_apply, hφ_apply]
    by_cases hs : s ∈ A m
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (monotone_spanningSets μ hmn hs)]
      exact SimpleFunc.monotone_eapprox f hmn s
    · rw [Set.indicator_of_notMem hs]
      exact bot_le
  have hφ_sup : ∀ s, ⨆ n, φ n s = f s := by
    intro s
    refine le_antisymm (iSup_le fun n => hφ_le_f n s) ?_
    have hs : s ∈ ⋃ n, A n := by
      rw [show (⋃ n, A n) = Set.univ from iUnion_spanningSets μ]
      trivial
    obtain ⟨n0, hn0⟩ := Set.mem_iUnion.mp hs
    have hφn0 : φ n0 s = (SimpleFunc.eapprox f n0) s := by
      rw [hφ_apply, Set.indicator_of_mem hn0]
    rw [← SimpleFunc.iSup_eapprox_apply hf s]
    refine iSup_le fun n => ?_
    rcases le_total n n0 with h | h
    · calc (SimpleFunc.eapprox f n) s ≤ (SimpleFunc.eapprox f n0) s := SimpleFunc.monotone_eapprox f h s
        _ = φ n0 s := hφn0.symm
        _ ≤ ⨆ k, φ k s := le_iSup (fun k => φ k s) n0
    · have hφn : φ n s = (SimpleFunc.eapprox f n) s := by
        rw [hφ_apply, Set.indicator_of_mem (monotone_spanningSets μ h hn0)]
      rw [← hφn]
      exact le_iSup (fun k => φ k s) n
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω => (∫⁻ s, φ n s ∂ξ ω) ^ 2
  have hFmeas : ∀ n, Measurable (F n) := fun n => by
    have h := ((Measure.measurable_lintegral (φ n).measurable).comp hξ.measurable).mul
      ((Measure.measurable_lintegral (φ n).measurable).comp hξ.measurable)
    rw [show F n = ((fun μ => ∫⁻ s, φ n s ∂μ) ∘ ξ) * ((fun μ => ∫⁻ s, φ n s ∂μ) ∘ ξ) by
      funext ω
      exact sq (∫⁻ s, φ n s ∂ξ ω)]
    exact h
  have hFmono : Monotone F := fun m n hmn ω =>
    ENNReal.pow_le_pow_left (lintegral_mono (hφ_mono hmn)) (n := 2)
  have hFsup : ∀ ω, ⨆ n, F n ω = (∫⁻ s, f s ∂ξ ω) ^ 2 := by
    intro ω
    change ⨆ n, (∫⁻ s, φ n s ∂ξ ω) ^ 2 = (∫⁻ s, f s ∂ξ ω) ^ 2
    have ha : ⨆ n, ∫⁻ s, φ n s ∂ξ ω = ∫⁻ s, f s ∂ξ ω := by
      rw [← lintegral_iSup (fun n => (φ n).measurable) (fun m n hmn s => hφ_mono hmn s)]
      congr 1
      funext s
      exact hφ_sup s
    rw [← ha, ENNReal.iSup_pow]
  have hA_mono : Monotone (fun n => ∫⁻ s, (φ n s) ^ 2 ∂μ) := fun m n hmn =>
    lintegral_mono (fun s => ENNReal.pow_le_pow_left (hφ_mono hmn s) (n := 2))
  have hB_mono : Monotone (fun n => (∫⁻ s, φ n s ∂μ) ^ 2) := fun m n hmn =>
    ENNReal.pow_le_pow_left (lintegral_mono (hφ_mono hmn)) (n := 2)
  have hR1 : ⨆ n, ∫⁻ s, (φ n s) ^ 2 ∂μ = ∫⁻ s, (f s) ^ 2 ∂μ := by
    rw [← lintegral_iSup (f := fun n s => (φ n s) ^ 2)
      (fun n => by
        rw [show (fun s => (φ n s) ^ 2) = (fun s => (φ n s) * (φ n s)) by funext s; exact sq _]
        exact (φ n).measurable.mul (φ n).measurable)
      (fun m n hmn s => ENNReal.pow_le_pow_left (hφ_mono hmn s) (n := 2))]
    congr 1
    funext s
    rw [← hφ_sup s, ENNReal.iSup_pow]
  have hR2 : ⨆ n, (∫⁻ s, φ n s ∂μ) ^ 2 = (∫⁻ s, f s ∂μ) ^ 2 := by
    have hb : ⨆ n, ∫⁻ s, φ n s ∂μ = ∫⁻ s, f s ∂μ := by
      rw [← lintegral_iSup (fun n => (φ n).measurable) (fun m n hmn s => hφ_mono hmn s)]
      congr 1
      funext s
      exact hφ_sup s
    rw [← hb, ENNReal.iSup_pow]
  calc ∫⁻ ω, (∫⁻ s, f s ∂ξ ω) ^ 2 ∂P
      = ∫⁻ ω, ⨆ n, F n ω ∂P := by
        congr with ω
        exact (hFsup ω).symm
    _ = ⨆ n, ∫⁻ ω, F n ω ∂P := lintegral_iSup hFmeas hFmono
    _ = ⨆ n, (∫⁻ s, (φ n s) ^ 2 ∂μ + (∫⁻ s, φ n s ∂μ) ^ 2) := by
        congr with n
        exact lintegral_sq_simple_poisson hξ (φ n) (hφtop n) (hφfin n)
    _ = (⨆ n, ∫⁻ s, (φ n s) ^ 2 ∂μ) + ⨆ n, (∫⁻ s, φ n s ∂μ) ^ 2 :=
        (ENNReal.iSup_add_iSup_of_monotone hA_mono hB_mono).symm
    _ = ∫⁻ s, (f s) ^ 2 ∂μ + (∫⁻ s, f s ∂μ) ^ 2 := by rw [hR1, hR2]

/-- Check of 15.22 (iii): the independence of `ξ` and `η` cannot be dropped in the second identity.
For `μ = δ_s` and `f = 1`, the right side is `1`, but `E ξ² f = 2`. -/
theorem lintegral_lintegral_prod_self_dirac {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {ξ : Ω → Measure S} {P : Measure Ω} {s : S} (hξ : IsPoissonProcess ξ (Measure.dirac s) P) :
    ∫⁻ _, 1 ∂(Measure.dirac s).prod (Measure.dirac s) = 1 ∧
      ∫⁻ ω, ∫⁻ _, 1 ∂(ξ ω).prod (ξ ω) ∂P = 2 := by
  constructor
  · rw [Measure.dirac_prod_dirac]
    simp
  · have hae := ae_sigmaFinite_of_isPoissonProcess hξ
    have hcongr : ∫⁻ ω, ∫⁻ _, 1 ∂(ξ ω).prod (ξ ω) ∂P =
        ∫⁻ ω, (ξ ω Set.univ) ^ 2 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω hω
      have : SigmaFinite (ξ ω) := hω
      have hprod : (ξ ω).prod (ξ ω) (Set.univ : Set (S × S)) = (ξ ω Set.univ) * (ξ ω Set.univ) := by
        rw [show (Set.univ : Set (S × S)) = (Set.univ : Set S) ×ˢ (Set.univ : Set S) from
          Set.univ_prod_univ.symm]
        exact Measure.prod_prod _ _
      rw [show (∫⁻ _, 1 ∂(ξ ω).prod (ξ ω)) = (ξ ω).prod (ξ ω) Set.univ from by
        rw [lintegral_const]; simp, hprod, sq]
    rw [hcongr]
    have hconst : (fun ω => (ξ ω Set.univ) ^ 2) =
        fun ω => (∫⁻ s : S, (1 : ℝ≥0∞) ∂ξ ω) ^ 2 := by
      funext ω
      rw [lintegral_const]
      simp
    rw [hconst, lintegral_sq_poisson hξ (f := fun _ : S => (1 : ℝ≥0∞)) measurable_const]
    norm_num

private lemma lintegral_ofMeasure_ofMeasurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} (κω : Ω → Measure α) (κ : Measure α)
    (hκ : ∀ s, MeasurableSet s → κ s = ∫⁻ ω, κω ω s ∂P)
    (hmeas : ∀ s, MeasurableSet s → AEMeasurable (fun ω => κω ω s) P) :
    ∀ f : α → ℝ≥0∞, Measurable f →
      ∫⁻ z, f z ∂κ = ∫⁻ ω, ∫⁻ z, f z ∂κω ω ∂P := by
  intro f hf
  symm
  rw [lintegral_eq_iSup_eapprox_lintegral hf]
  have hpoint : ∀ ω, ∫⁻ z, f z ∂κω ω = ⨆ n, (SimpleFunc.eapprox f n).lintegral (κω ω) := by
    intro ω
    rw [lintegral_eq_iSup_eapprox_lintegral hf]
  simp_rw [hpoint]
  have hstep : ∀ n, ∫⁻ ω, (SimpleFunc.eapprox f n).lintegral (κω ω) ∂P =
      (SimpleFunc.eapprox f n).lintegral κ := by
    intro n
    set φ := SimpleFunc.eapprox f n
    have hterm_meas : ∀ y ∈ φ.range,
        AEMeasurable (fun ω => y * κω ω (φ ⁻¹' {y})) P :=
      fun y _ => (hmeas _ (φ.measurableSet_preimage {y})).const_mul y
    have hlin : ∀ ω, ∫⁻ z, φ z ∂κω ω = ∑ y ∈ φ.range, y * κω ω (φ ⁻¹' {y}) := by
      intro ω
      rw [SimpleFunc.lintegral_eq_lintegral]
      rfl
    have hω : (fun ω => φ.lintegral (κω ω)) =
        fun ω => ∑ y ∈ φ.range, y * κω ω (φ ⁻¹' {y}) := by
      funext ω
      exact (SimpleFunc.lintegral_eq_lintegral φ (κω ω)).symm.trans (hlin ω)
    rw [hω]
    rw [lintegral_finsetSum' φ.range hterm_meas]
    unfold SimpleFunc.lintegral
    apply Finset.sum_congr rfl
    intro y hy
    have hyne : y ≠ ∞ := by
      obtain ⟨a, ha⟩ := SimpleFunc.mem_range.mp hy
      rw [← ha]
      exact ne_of_lt (SimpleFunc.eapprox_lt_top f n a)
    rw [lintegral_const_mul' y _ hyne, hκ _ (φ.measurableSet_preimage {y})]
  have hmono : ∀ᵐ ω ∂P, Monotone (fun n => (SimpleFunc.eapprox f n).lintegral (κω ω)) :=
    Filter.Eventually.of_forall (fun ω m n hmn =>
      SimpleFunc.lintegral_mono (SimpleFunc.monotone_eapprox f hmn) le_rfl)
  have hAEMeas : ∀ n, AEMeasurable (fun ω => (SimpleFunc.eapprox f n).lintegral (κω ω)) P := by
    intro n
    unfold SimpleFunc.lintegral
    exact Finset.aemeasurable_fun_sum _ (fun y _ =>
      (hmeas _ ((SimpleFunc.eapprox f n).measurableSet_preimage {y})).const_mul y)
  rw [lintegral_iSup' hAEMeas hmono]
  apply iSup_congr
  intro n
  exact hstep n

/-- [kallenberg2021], Lemma 15.22 (iii), second identity: `E ξ η f = μ² f` in `[0, ∞]`, for
**independent** Poisson processes `ξ`, `η`, as in Theorem 15.21. The intensities `μ` and `ν` may
differ; the identity of the book is the case `S = T`, `μ = ν`. -/
theorem lintegral_lintegral_prod_poisson {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S}
    {ν : Measure T} (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ z, f z ∂(ξ ω).prod (η ω) ∂P = ∫⁻ z, f z ∂μ.prod ν := by
  classical
  have : SigmaFinite μ := hξ.sigmaFinite
  have : SigmaFinite ν := hη.sigmaFinite
  let A : ℕ → Set S := fun n => spanningSets μ n
  let B : ℕ → Set T := fun n => spanningSets ν n
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n => measurableSet_spanningSets μ n
  have hBmeas : ∀ n, MeasurableSet (B n) := fun n => measurableSet_spanningSets ν n
  have hAfine : ∀ᵐ ω ∂P, ∀ n, ξ ω (A n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact ae_apply_lt_top_of_isPoissonProcess hξ (hAmeas n) (measure_spanningSets_lt_top μ n).ne
  have hBfine : ∀ᵐ ω ∂P, ∀ n, η ω (B n) < ∞ := by
    rw [ae_all_iff]
    intro n
    exact ae_apply_lt_top_of_isPoissonProcess hη (hBmeas n) (measure_spanningSets_lt_top ν n).ne
  let G : Set Ω := (⋂ n, {ω | ξ ω (A n) < ∞}) ∩ (⋂ n, {ω | η ω (B n) < ∞})
  have hG_meas : MeasurableSet G := by
    refine MeasurableSet.inter (MeasurableSet.iInter fun n => ?_) (MeasurableSet.iInter fun n => ?_)
    · exact measurableSet_lt ((Measure.measurable_coe (hAmeas n)).comp hξ.measurable) measurable_const
    · exact measurableSet_lt ((Measure.measurable_coe (hBmeas n)).comp hη.measurable) measurable_const
  have hG_mem : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [hAfine, hBfine] with ω h1 h2
    exact ⟨Set.mem_iInter.mpr h1, Set.mem_iInter.mpr h2⟩
  have hG1 : ∀ ω ∈ G, ∀ n, ξ ω (A n) < ∞ := fun ω hω n => Set.mem_iInter.mp hω.1 n
  have hG2 : ∀ ω ∈ G, ∀ n, η ω (B n) < ∞ := fun ω hω n => Set.mem_iInter.mp hω.2 n
  have hη_sf : ∀ ω ∈ G, SigmaFinite (η ω) := fun ω hω =>
    ⟨⟨⟨B, fun _ => Set.mem_univ _, fun n => hG2 ω hω n, iUnion_spanningSets ν⟩⟩⟩
  have hrect_meas : ∀ m n (U : Set S) (V : Set T), MeasurableSet U → MeasurableSet V →
      AEMeasurable (fun ω => ((ξ ω).prod (η ω)) ((U ×ˢ V) ∩ (A m ×ˢ B n))) P := by
    intro m n U V hU hV
    let g : Ω → ℝ≥0∞ := fun ω => if ω ∈ G then ξ ω (U ∩ A m) * η ω (V ∩ B n) else 0
    have hg_meas : Measurable g := by
      change Measurable (fun ω => if ω ∈ G then ξ ω (U ∩ A m) * η ω (V ∩ B n) else 0)
      exact Measurable.ite hG_meas
        (((Measure.measurable_coe (hU.inter (hAmeas m))).comp hξ.measurable).mul
          ((Measure.measurable_coe (hV.inter (hBmeas n))).comp hη.measurable)) measurable_const
    have heq : (fun ω => ((ξ ω).prod (η ω)) ((U ×ˢ V) ∩ (A m ×ˢ B n))) =ᵐ[P] g := by
      filter_upwards [hG_mem] with ω hω
      have : SigmaFinite (η ω) := hη_sf ω hω
      dsimp [g]
      split_ifs
      · have hset : (U ×ˢ V) ∩ (A m ×ˢ B n) = (U ∩ A m) ×ˢ (V ∩ B n) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_prod]
          tauto
        rw [hset, Measure.prod_prod]
    exact hg_meas.aemeasurable.congr heq.symm
  have hmeas_inter : ∀ m n (C : Set (S × T)), MeasurableSet C →
      AEMeasurable (fun ω => ((ξ ω).prod (η ω)) (C ∩ (A m ×ˢ B n))) P := by
    intro m n
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_
    · simp
    · intro C hC
      obtain ⟨U, hU, V, hV, rfl⟩ := hC
      exact hrect_meas m n U V hU hV
    · intro C hC ih
      have hEmeas : MeasurableSet (A m ×ˢ B n) := (hAmeas m).prod (hBmeas n)
      have hEm : AEMeasurable (fun ω => ((ξ ω).prod (η ω)) (A m ×ˢ B n)) P := by
        simpa using hrect_meas m n Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
      have hsub' : AEMeasurable (fun ω => ((ξ ω).prod (η ω)) (A m ×ˢ B n) -
          ((ξ ω).prod (η ω)) (C ∩ (A m ×ˢ B n))) P := hEm.sub ih
      refine hsub'.congr ?_
      filter_upwards [hG_mem] with ω hω
      have : SigmaFinite (η ω) := hη_sf ω hω
      have hEfinite : ((ξ ω).prod (η ω)) (A m ×ˢ B n) < ∞ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (hG1 ω hω m) (hG2 ω hω n)
      have hset : Cᶜ ∩ (A m ×ˢ B n) = (A m ×ˢ B n) \ (C ∩ (A m ×ˢ B n)) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
        tauto
      have hfin' : ((ξ ω).prod (η ω)) (C ∩ (A m ×ˢ B n)) ≠ ∞ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hEfinite)
      rw [hset, measure_sdiff Set.inter_subset_right (hC.inter hEmeas).nullMeasurableSet hfin']
    · intro F hFdisj hFmeas ihF
      have hEmeas : MeasurableSet (A m ×ˢ B n) := (hAmeas m).prod (hBmeas n)
      have heq : (fun ω => ((ξ ω).prod (η ω)) ((⋃ i, F i) ∩ (A m ×ˢ B n))) =
          fun ω => ∑' i, ((ξ ω).prod (η ω)) (F i ∩ (A m ×ˢ B n)) := by
        funext ω
        rw [Set.iUnion_inter]
        exact measure_iUnion
          (fun i j hij => (hFdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
          (fun i => (hFmeas i).inter hEmeas)
      have hsum : AEMeasurable (fun ω => ∑' i, ((ξ ω).prod (η ω)) (F i ∩ (A m ×ˢ B n))) P := by
        have hrepr : (fun ω => ∑' i, ((ξ ω).prod (η ω)) (F i ∩ (A m ×ˢ B n))) =
            fun ω => ⨆ s : Finset ℕ, ∑ i ∈ s, ((ξ ω).prod (η ω)) (F i ∩ (A m ×ˢ B n)) := by
          funext ω
          rw [ENNReal.tsum_eq_iSup_sum]
        rw [hrepr]
        exact AEMeasurable.iSup (fun s => Finset.aemeasurable_fun_sum s (fun i _ => ihF i))
      exact hsum.congr (Filter.Eventually.of_forall (congr_fun heq.symm))
  have hmeas_all : ∀ C, MeasurableSet C →
      AEMeasurable (fun ω => ((ξ ω).prod (η ω)) C) P := by
    intro C hC
    have hcover : C = ⋃ k, (C ∩ (A k ×ˢ B k)) := by
      rw [← Set.inter_iUnion]
      have hE : (⋃ k, (A k ×ˢ B k)) = Set.univ := by
        ext z
        simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true]
        have hx : z.1 ∈ ⋃ k, A k := by rw [iUnion_spanningSets μ]; trivial
        have hy : z.2 ∈ ⋃ k, B k := by rw [iUnion_spanningSets ν]; trivial
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
        exact ⟨i ⊔ j, monotone_spanningSets μ (le_sup_left : i ≤ i ⊔ j) hi,
          monotone_spanningSets ν (le_sup_right : j ≤ i ⊔ j) hj⟩
      rw [hE, Set.inter_univ]
    have hfun : (fun ω => ((ξ ω).prod (η ω)) C) =
        fun ω => ⨆ k, ((ξ ω).prod (η ω)) (C ∩ (A k ×ˢ B k)) := by
      funext ω
      conv_lhs => rw [hcover]
      have hdir : DirectedOn (Function.onFun (fun x1 x2 => x1 ⊆ x2)
          (fun k => C ∩ (A k ×ˢ B k))) Set.univ := by
        intro i _ j _
        refine ⟨i ⊔ j, Set.mem_univ _, ?_, ?_⟩
        · intro z hz
          exact ⟨hz.1, monotone_spanningSets μ (le_sup_left : i ≤ i ⊔ j) hz.2.1,
            monotone_spanningSets ν (le_sup_left : i ≤ i ⊔ j) hz.2.2⟩
        · intro z hz
          exact ⟨hz.1, monotone_spanningSets μ (le_sup_right : j ≤ i ⊔ j) hz.2.1,
            monotone_spanningSets ν (le_sup_right : j ≤ i ⊔ j) hz.2.2⟩
      simpa using (measure_biUnion_eq_iSup (μ := (ξ ω).prod (η ω))
        (s := fun k => C ∩ (A k ×ˢ B k)) (t := Set.univ) Set.countable_univ hdir)
    exact (AEMeasurable.iSup fun k => hmeas_inter k k C hC).congr
      (Filter.Eventually.of_forall (congr_fun hfun.symm))
  let κ : Measure (S × T) := Measure.ofMeasurable
    (fun C _ => ∫⁻ ω, ((ξ ω).prod (η ω)) C ∂P)
    (by simp)
    (by
      intro F hF hFdisj
      have hpoint : ∀ ω, ((ξ ω).prod (η ω)) (⋃ i, F i) = ∑' i, ((ξ ω).prod (η ω)) (F i) :=
        fun ω => measure_iUnion hFdisj hF
      simp_rw [hpoint]
      exact lintegral_tsum (fun i => hmeas_all (F i) (hF i)))
  have hκ_apply : ∀ C (hC : MeasurableSet C), κ C = ∫⁻ ω, ((ξ ω).prod (η ω)) C ∂P :=
    fun C hC => Measure.ofMeasurable_apply C hC
  have hκ_eq : μ.prod ν = κ := by
    refine Measure.prod_eq ?_
    intro U V hU hV
    rw [hκ_apply (U ×ˢ V) (hU.prod hV)]
    have heq : (fun ω => ((ξ ω).prod (η ω)) (U ×ˢ V)) =ᵐ[P] fun ω => ξ ω U * η ω V := by
      filter_upwards [hG_mem] with ω hω
      have : SigmaFinite (η ω) := hη_sf ω hω
      rw [Measure.prod_prod]
    rw [lintegral_congr_ae heq]
    have indUV : IndepFun (fun ω => ξ ω U) (fun ω => η ω V) P :=
      hind.comp (Measure.measurable_coe hU) (Measure.measurable_coe hV)
    have hmul : ∫⁻ ω, ξ ω U * η ω V ∂P = μ U * ν V := by
      have h := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (f := fun ω => ξ ω U) (g := fun ω => η ω V)
        ((Measure.measurable_coe hU).comp hξ.measurable)
        ((Measure.measurable_coe hV).comp hη.measurable) indUV
      simpa [lintegral_apply_of_isPoissonProcess hξ hU, lintegral_apply_of_isPoissonProcess hη hV] using h
    exact hmul
  have hlin := lintegral_ofMeasure_ofMeasurable (κω := fun ω => (ξ ω).prod (η ω)) (κ := κ)
    hκ_apply hmeas_all f hf
  rw [← hκ_eq] at hlin
  exact hlin.symm

/-- [kallenberg2021], Lemma 15.22 (iv): the second moment of the integral of `f` against the product
of two independent Poisson processes. -/
theorem lintegral_sq_lintegral_prod_poisson
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {P : Measure Ω} {ξ : Ω → Measure S} {η : Ω → Measure T} {μ : Measure S} {ν : Measure T}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ^ 2 ∂P =
      ∫⁻ z, f z ^ 2 ∂μ.prod ν + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν +
        ∫⁻ s, (∫⁻ t, f (s, t) ∂ν) ^ 2 ∂μ + (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
  classical
  let _ := hξ.sigmaFinite
  let _ := hη.sigmaFinite
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  let Aξ : Set (Measure S) := {a | ∀ n, a (spanningSets μ n) < ∞}
  let Aη : Set (Measure T) := {b | ∀ n, b (spanningSets ν n) < ∞}
  have hAξ : MeasurableSet Aξ := by
    simp only [Aξ, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      (Measure.measurable_coe (measurableSet_spanningSets μ n)) measurableSet_Iio
  have hAη : MeasurableSet Aη := by
    simp only [Aη, Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      (Measure.measurable_coe (measurableSet_spanningSets ν n)) measurableSet_Iio
  let κξ : Kernel (Measure S) S := ⟨fun a ↦ a, measurable_id⟩
  let κη : Kernel (Measure T) T := ⟨fun b ↦ b, measurable_id⟩
  let ξ' : Kernel (Measure S) S := Kernel.piecewise hAξ κξ 0
  let η' : Kernel (Measure T) T := Kernel.piecewise hAη κη 0
  have hξ'fin (n : ℕ) (a : Measure S) : ξ' a (disjointed (spanningSets μ) n) < ∞ := by
    by_cases ha : a ∈ Aξ
    · simpa [ξ', Kernel.piecewise_apply', ha, κξ] using
        (measure_mono (disjointed_subset _ _)).trans_lt (ha n)
    · simp [ξ', Kernel.piecewise_apply', ha]
  have hη'fin (n : ℕ) (b : Measure T) : η' b (disjointed (spanningSets ν) n) < ∞ := by
    by_cases hb : b ∈ Aη
    · simpa [η', Kernel.piecewise_apply', hb, κη] using
        (measure_mono (disjointed_subset _ _)).trans_lt (hb n)
    · simp [η', Kernel.piecewise_apply', hb]
  have hξ'sf : IsSFiniteKernel ξ' := by
    apply ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover ξ'
      (disjointed (spanningSets μ)) (MeasurableSet.disjointed (measurableSet_spanningSets μ))
      (disjoint_disjointed _)
    · rw [iUnion_disjointed, iUnion_spanningSets]
    · exact hξ'fin
  have hη'sf : IsSFiniteKernel η' := by
    apply ProbabilityTheory.isSFiniteKernel_of_isFinite_on_disjoint_cover η'
      (disjointed (spanningSets ν)) (MeasurableSet.disjointed (measurableSet_spanningSets ν))
      (disjoint_disjointed _)
    · rw [iUnion_disjointed, iUnion_spanningSets]
    · exact hη'fin
  let _ := hξ'sf
  let _ := hη'sf
  have hgoodξ : ∀ᵐ a ∂P.map ξ, a ∈ Aξ := by
    apply (ae_map_iff hξ.measurable.aemeasurable hAξ).2
    simpa only [Aξ, Set.mem_ofPred_eq] using ae_all_iff.2 fun n ↦ by
      have h := hξ.hasLaw_apply (spanningSets μ n) (measurableSet_spanningSets μ n)
        (measure_spanningSets_lt_top μ n).ne
      apply ae_of_ae_map (p := fun x : ℝ≥0∞ ↦ x < ∞) h.aemeasurable
      rw [h.map_eq]
      refine (ae_map_iff (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop)
        (measurableSet_lt measurable_id measurable_const)).2 ?_
      exact Filter.Eventually.of_forall fun n ↦ ENNReal.natCast_lt_top n
  have hgoodη : ∀ᵐ b ∂P.map η, b ∈ Aη := by
    apply (ae_map_iff hη.measurable.aemeasurable hAη).2
    simpa only [Aη, Set.mem_ofPred_eq] using ae_all_iff.2 fun n ↦ by
      have h := hη.hasLaw_apply (spanningSets ν n) (measurableSet_spanningSets ν n)
        (measure_spanningSets_lt_top ν n).ne
      apply ae_of_ae_map (p := fun x : ℝ≥0∞ ↦ x < ∞) h.aemeasurable
      rw [h.map_eq]
      refine (ae_map_iff (f := fun n : ℕ ↦ (n : ℝ≥0∞)) (by fun_prop)
        (measurableSet_lt measurable_id measurable_const)).2 ?_
      exact Filter.Eventually.of_forall fun n ↦ ENNReal.natCast_lt_top n
  have hgoodξP : ∀ᵐ ω ∂P, ξ ω ∈ Aξ := by
    exact (ae_map_iff hξ.measurable.aemeasurable hAξ).1 hgoodξ
  have hgoodηP : ∀ᵐ ω ∂P, η ω ∈ Aη := by
    exact (ae_map_iff hη.measurable.aemeasurable hAη).1 hgoodη
  let ξfst : Kernel (Measure S × Measure T) S := Kernel.comap ξ' Prod.fst measurable_fst
  let ηsnd : Kernel (Measure S × Measure T) T := Kernel.comap η' Prod.snd measurable_snd
  let F : Measure S → Measure T → ℝ≥0∞ := fun a b ↦ ∫⁻ z, f z ∂(ξ' a).prod (η' b)
  have hFmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Measure S × Measure T ↦ ∫⁻ z, f z ∂(ξ' p.1).prod (η' p.2))
    simpa only [Function.comp_apply, Kernel.prod_apply, ξfst, ηsnd, Kernel.comap_apply] using
      (Measurable.lintegral_kernel_prod_right' (κ := ξfst ×ₖ ηsnd) (hf.comp measurable_snd))
  have horig : (fun ω ↦ (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ^ 2) =ᵐ[P]
      (fun ω ↦ (F (ξ ω) (η ω)) ^ 2) := by
    filter_upwards [hgoodξP, hgoodηP] with ω hωξ hωη
    simp [F, ξ', η', Kernel.piecewise_apply, hωξ, hωη, κξ, κη]
  have htransport : ∫⁻ ω, (F (ξ ω) (η ω)) ^ 2 ∂P =
      ∫⁻ a, ∫⁻ b, (F a b) ^ 2 ∂P.map η ∂P.map ξ := by
    calc ∫⁻ ω, (F (ξ ω) (η ω)) ^ 2 ∂P
        = ∫⁻ p : Measure S × Measure T, (F p.1 p.2) ^ 2 ∂P.map (fun ω ↦ (ξ ω, η ω)) :=
          (lintegral_map (hFmeas.pow_const 2) (hξ.measurable.prodMk hη.measurable)).symm
      _ = ∫⁻ p : Measure S × Measure T, (F p.1 p.2) ^ 2 ∂(P.map ξ).prod (P.map η) := by
          rw [hind.map_prod_eq_prod_map_map hξ.measurable.aemeasurable hη.measurable.aemeasurable]
      _ = ∫⁻ a, ∫⁻ b, (F a b) ^ 2 ∂P.map η ∂P.map ξ :=
          MeasureTheory.lintegral_prod _ (hFmeas.pow_const 2).aemeasurable
  let g : Measure S → T → ℝ≥0∞ := fun a t ↦ ∫⁻ s, f (s, t) ∂ξ' a
  let A : Measure S → ℝ≥0∞ := fun a ↦ ∫⁻ t, (g a t) ^ 2 ∂ν
  let B : Measure S → ℝ≥0∞ := fun a ↦ (∫⁻ t, g a t ∂ν) ^ 2
  have hg (a : Measure S) : Measurable (g a) := by
    exact hf.lintegral_prod_left'
  have hG (a : Measure S) : Measurable (fun b ↦ ∫⁻ z, f z ∂(ξ' a).prod (η' b)) := by
    have heq : (fun b ↦ ∫⁻ z, f z ∂(ξ' a).prod (η' b)) = fun b ↦ ∫⁻ t, g a t ∂η' b := by
      funext b
      exact MeasureTheory.lintegral_prod_symm _ hf.aemeasurable
    rw [heq]
    exact (Measure.measurable_lintegral (hg a)).comp η'.measurable
  have hinner (a : Measure S) : ∫⁻ b, (F a b) ^ 2 ∂P.map η = A a + B a := by
    calc ∫⁻ b, (F a b) ^ 2 ∂P.map η
        = ∫⁻ ω, (∫⁻ z, f z ∂(ξ' a).prod (η' (η ω))) ^ 2 ∂P :=
          lintegral_map ((hG a).pow_const 2) hη.measurable
      _ = ∫⁻ ω, (∫⁻ t, g a t ∂η ω) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hgoodηP, ae_sigmaFinite_of_isPoissonProcess hη] with ω hω hωsf
          let _ := hωsf
          rw [show η' (η ω) = η ω by simp [η', Kernel.piecewise_apply, hω, κη]]
          congr 1
          exact MeasureTheory.lintegral_prod_symm _ hf.aemeasurable
      _ = A a + B a := lintegral_sq_poisson hη (hg a)
  have hgfun : Measurable (fun p : (Measure S × T) × S ↦ f (p.2, p.1.2)) :=
    hf.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have hgmeas : Measurable (Function.uncurry g) := by
    change Measurable (fun p : Measure S × T ↦ ∫⁻ s, f (s, p.2) ∂ξ' p.1)
    simpa only [Function.comp_apply, Kernel.comap_apply] using
      (Measurable.lintegral_kernel_prod_right'
      (κ := Kernel.comap ξ' Prod.fst measurable_fst) hgfun)
  have hAmeas : Measurable A := by
    simpa only [A, Function.uncurry] using
      (Measurable.lintegral_prod_right (ν := ν) (hgmeas.pow_const 2))
  have hBmeas : Measurable B := by
    exact (Measurable.lintegral_prod_right (ν := ν) hgmeas).pow_const 2
  have hAinner (t : T) : ∫⁻ a, (g a t) ^ 2 ∂P.map ξ =
      ∫⁻ s, f (s, t) ^ 2 ∂μ + (∫⁻ s, f (s, t) ∂μ) ^ 2 := by
    have hgt : Measurable (fun a ↦ g a t) := by
      exact hgmeas.comp (measurable_id.prodMk measurable_const)
    calc ∫⁻ a, (g a t) ^ 2 ∂P.map ξ
        = ∫⁻ ω, (g (ξ ω) t) ^ 2 ∂P := lintegral_map (hgt.pow_const 2) hξ.measurable
      _ = ∫⁻ ω, (∫⁻ s, f (s, t) ∂ξ ω) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hgoodξP] with ω hω
          simp [g, ξ', Kernel.piecewise_apply, hω, κξ]
      _ = ∫⁻ s, f (s, t) ^ 2 ∂μ + (∫⁻ s, f (s, t) ∂μ) ^ 2 := by
          apply lintegral_sq_poisson hξ
          exact hf.comp (measurable_id.prodMk measurable_const)
  have hAcalc : ∫⁻ a, A a ∂P.map ξ =
      ∫⁻ z, f z ^ 2 ∂μ.prod ν + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν := by
    calc ∫⁻ a, A a ∂P.map ξ
        = ∫⁻ p : Measure S × T, (g p.1 p.2) ^ 2 ∂(P.map ξ).prod ν :=
          (MeasureTheory.lintegral_prod _ (hgmeas.pow_const 2).aemeasurable).symm
      _ = ∫⁻ t, ∫⁻ a, (g a t) ^ 2 ∂P.map ξ ∂ν :=
          MeasureTheory.lintegral_prod_symm _ (hgmeas.pow_const 2).aemeasurable
      _ = ∫⁻ t, (∫⁻ s, f (s, t) ^ 2 ∂μ + (∫⁻ s, f (s, t) ∂μ) ^ 2) ∂ν := by
          congr with t
          exact hAinner t
      _ = (∫⁻ t, ∫⁻ s, f (s, t) ^ 2 ∂μ ∂ν) + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν := by
          rw [lintegral_add_left]
          exact ((hf.pow_const 2).lintegral_prod_left')
      _ = ∫⁻ z, f z ^ 2 ∂μ.prod ν + ∫⁻ t, (∫⁻ s, f (s, t) ∂μ) ^ 2 ∂ν := by
          have hsq : (∫⁻ t, ∫⁻ s, f (s, t) ^ 2 ∂μ ∂ν) = ∫⁻ z, f z ^ 2 ∂μ.prod ν :=
            (MeasureTheory.lintegral_prod_symm (fun z ↦ f z ^ 2) (hf.pow_const 2).aemeasurable).symm
          rw [hsq]
  let f₁ : S → ℝ≥0∞ := fun s ↦ ∫⁻ t, f (s, t) ∂ν
  have hf₁ : Measurable f₁ := hf.lintegral_prod_right'
  have hBinner (a : Measure S) : ∫⁻ t, g a t ∂ν = ∫⁻ s, f₁ s ∂ξ' a := by
    calc ∫⁻ t, g a t ∂ν = ∫⁻ z, f z ∂(ξ' a).prod ν :=
          (MeasureTheory.lintegral_prod_symm _ hf.aemeasurable).symm
      _ = ∫⁻ s, f₁ s ∂ξ' a := MeasureTheory.lintegral_prod _ hf.aemeasurable
  have hBcalc : ∫⁻ a, B a ∂P.map ξ =
      ∫⁻ s, (∫⁻ t, f (s, t) ∂ν) ^ 2 ∂μ + (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
    calc ∫⁻ a, B a ∂P.map ξ = ∫⁻ ω, B (ξ ω) ∂P := lintegral_map hBmeas hξ.measurable
      _ = ∫⁻ ω, (∫⁻ s, f₁ s ∂ξ ω) ^ 2 ∂P := by
          apply lintegral_congr_ae
          filter_upwards [hgoodξP] with ω hω
          simp only [B, hBinner]
          simp [ξ', Kernel.piecewise_apply, hω, κξ]
      _ = ∫⁻ s, (f₁ s) ^ 2 ∂μ + (∫⁻ s, f₁ s ∂μ) ^ 2 := lintegral_sq_poisson hξ hf₁
      _ = ∫⁻ s, (∫⁻ t, f (s, t) ∂ν) ^ 2 ∂μ + (∫⁻ z, f z ∂μ.prod ν) ^ 2 := by
          rw [← MeasureTheory.lintegral_prod _ hf.aemeasurable]
  rw [lintegral_congr_ae horig, htransport]
  simp_rw [hinner]
  rw [lintegral_add_left hAmeas, hAcalc, hBcalc]
  exact (add_assoc _ _ _).symm

end Kallenberg.Internal.PointProcesses
