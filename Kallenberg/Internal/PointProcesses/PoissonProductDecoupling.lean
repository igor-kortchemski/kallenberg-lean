/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Kallenberg.Internal.PointProcesses.ColourSplitFinModel
public import Kallenberg.Internal.PointProcesses.FairCoinColouring

/-! # Auxiliary results ([kallenberg2021], 15.24)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DoublePoissonIntegrals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] FiniteModel.isProbabilityMeasure_finP

private lemma oneSubExpNeg_prod_le_add_add {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {A A' B B' : Ω → Measure S}
    (hB : ∀ᵐ ω ∂P, SigmaFinite (B ω)) (hB' : ∀ᵐ ω ∂P, SigmaFinite (B' ω))
    (f : S × S → ℝ≥0∞) :
    (fun ω => ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω).prod (B ω))) ≤ᵐ[P]
      fun ω => ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(A ω + A' ω).prod (B ω + B' ω)) := by
  filter_upwards [hB, hB'] with ω hω hω'
  let _ := hω
  let _ := hω'
  apply oneSubExpNeg_mono
  apply lintegral_mono' _ (le_refl f)
  exact Measure.prod_mono (Measure.le_add_right le_rfl) (Measure.le_add_right le_rfl)

private lemma half_add_self_intensity {S : Type*} [MeasurableSpace S] (m : Measure S) :
    ((2⁻¹ : ℝ≥0∞) • (m + m)) = m := by
  rw [smul_add, inv_two_smul_add_inv_two_smul]

private lemma finite_prod_self_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S} [IsFiniteMeasure μ]
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P)
    {f : S × S → ℝ≥0∞} (hf : Measurable f) (hdiag : ∀ x, f (x, x) = 0)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P) ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  let mhalf := ((2⁻¹ : ℝ≥0∞) • μ)
  let _ : IsFiniteMeasure mhalf := by
    dsimp [mhalf]
    exact Measure.smul_finite μ (by norm_num)
  let Q : Measure (Fin 4 → FiniteModel.FinModel S) := Measure.pi fun _ => FiniteModel.finP mhalf
  let _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let X : Fin 4 → (Fin 4 → FiniteModel.FinModel S) → Measure S := fun i ω => FiniteModel.finEta (ω i)
  have hX (i : Fin 4) : IsPoissonProcess (X i) mhalf Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 4 => FiniteModel.finP mhalf) i)
      (FiniteModel.finite_isPoissonProcess mhalf)
  have hXind : iIndepFun X Q := by
    simpa only [X, Q] using
      (iIndepFun_pi (μ := fun _ : Fin 4 => FiniteModel.finP mhalf)
        (X := fun _ => FiniteModel.finEta) (fun _ => FiniteModel.finEta_measurable.aemeasurable))
  have h01 : IndepFun (X 0) (X 1) Q := hXind.indepFun (by norm_num)
  have h02 : IndepFun (X 0) (X 2) Q := hXind.indepFun (by norm_num)
  have h23 : IndepFun (X 2) (X 3) Q := hXind.indepFun (by norm_num)
  have hsumA := isPoissonProcess_add (hX 0) (hX 1) h01
  have hsumB := isPoissonProcess_add (hX 2) (hX 3) h23
  have hsumC := isPoissonProcess_add (hX 0) (hX 2) h02
  simp only [mhalf, inv_two_smul_add_inv_two_smul] at hsumA hsumB hsumC
  have hA : IdentDistrib (fun ω => X 0 ω + X 1 ω) ξ Q P :=
    identDistrib_of_isPoissonProcess hsumA hξ
  have hB : IdentDistrib (fun ω => X 2 ω + X 3 ω) η Q P :=
    identDistrib_of_isPoissonProcess hsumB hη
  have hC : IdentDistrib (fun ω => X 0 ω + X 2 ω) ξ Q P :=
    identDistrib_of_isPoissonProcess hsumC hξ
  have hsums : IndepFun (fun ω => X 0 ω + X 1 ω) (fun ω => X 2 ω + X 3 ω) Q := by
    change IndepFun (X 0 + X 1) (X 2 + X 3) Q
    exact hXind.indepFun_add_add (fun i => (hX i).measurable)
      0 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpair := hA.prodMk hB hsums hind
  have hself := hC.comp (show Measurable (fun ρ : Measure S => (ρ, ρ)) from
    measurable_id.prodMk measurable_id)
  have hleft : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P) =
      ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 2 ω).prod (X 0 ω + X 2 ω)) ∂Q := by
    symm
    simpa only [Function.comp_def] using
      (lintegral_oneSubExpNeg_prod_eq_of_identDistrib hsumC hsumC hself hf)
  have hcolour := total_le_cross_of_indep_half (hX 0) (hX 2) h02 hf hdiag hfin
  have hmono := oneSubExpNeg_prod_le_add_add (A := X 0) (A' := X 1) (B := X 2) (B' := X 3)
    (ae_sigmaFinite_of_isPoissonProcess (hX 2))
    (ae_sigmaFinite_of_isPoissonProcess (hX 3)) f
  have hright : (∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 1 ω).prod (X 2 ω + X 3 ω)) ∂Q) =
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P :=
    lintegral_oneSubExpNeg_prod_eq_of_identDistrib hsumA hsumB hpair hf
  calc
    _ = ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 2 ω).prod (X 0 ω + X 2 ω)) ∂Q := hleft
    _ ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(X 0 ω).prod (X 2 ω)) ∂Q := hcolour
    _ ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 1 ω).prod (X 2 ω + X 3 ω)) ∂Q :=
      mul_le_mul_right (lintegral_mono_ae hmono) 4
    _ = _ := congrArg (4 * ·) hright

private lemma finite_prod_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S} [IsFiniteMeasure μ]
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P) (hind : IndepFun ξ η P)
    {f : S × S → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      f (x i, x j)) ≠ ∞) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P) ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  let Q : Measure (Fin 2 → FiniteModel.FinModel S) := Measure.pi fun _ => FiniteModel.finP μ
  let _ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let X : Fin 2 → (Fin 2 → FiniteModel.FinModel S) → Measure S := fun i ω => FiniteModel.finEta (ω i)
  have hX (i : Fin 2) : IsPoissonProcess (X i) μ Q :=
    Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 => FiniteModel.finP μ) i)
      (FiniteModel.finite_isPoissonProcess μ)
  have h01 : IndepFun (X 0) (X 1) Q := by
    have hind' : iIndepFun X Q := by
      simpa only [X, Q] using
        (iIndepFun_pi (μ := fun _ : Fin 2 => FiniteModel.finP μ)
          (X := fun _ => FiniteModel.finEta) (fun _ => FiniteModel.finEta_measurable.aemeasurable))
    exact hind'.indepFun (by norm_num)
  have hsum := isPoissonProcess_add (hX 0) (hX 1) h01
  have htotal := isPoissonProcess_add hξ hη hind
  have hID : IdentDistrib (fun ω => X 0 ω + X 1 ω) (fun ω => ξ ω + η ω) Q P :=
    identDistrib_of_isPoissonProcess hsum htotal
  have hself := hID.comp (show Measurable (fun ρ : Measure S => (ρ, ρ)) from
    measurable_id.prodMk measurable_id)
  have hmono0 := oneSubExpNeg_prod_le_add_add (A := ξ) (A' := η) (B := η) (B' := ξ)
    (ae_sigmaFinite_of_isPoissonProcess hη) (ae_sigmaFinite_of_isPoissonProcess hξ) f
  have hmono : (fun ω => ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω))) ≤ᵐ[P]
      fun ω => ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω + η ω).prod (ξ ω + η ω)) := by
    filter_upwards [hmono0] with ω hω
    simpa only [add_comm (η ω) (ξ ω)] using hω
  have hhalf (i : Fin 2) : IsPoissonProcess (X i) (((2⁻¹ : ℝ≥0∞) • (μ + μ))) Q := by
    rw [half_add_self_intensity]
    exact hX i
  have hcolour := total_le_kept_of_indep_half (hhalf 0) (hhalf 1) h01 hf hfin
  have htotalEq : (∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 1 ω).prod (X 0 ω + X 1 ω)) ∂Q) =
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω + η ω).prod (ξ ω + η ω)) ∂P := by
    simpa only [Function.comp_def] using
      (lintegral_oneSubExpNeg_prod_eq_of_identDistrib hsum hsum hself hf)
  have hzeroID : IdentDistrib (X 0) ξ Q P := identDistrib_of_isPoissonProcess (hX 0) hξ
  have hzeroSelf := hzeroID.comp (show Measurable (fun ρ : Measure S => (ρ, ρ)) from
    measurable_id.prodMk measurable_id)
  have hzeroEq : (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(X 0 ω).prod (X 0 ω)) ∂Q) =
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P := by
    simpa only [Function.comp_def] using
      (lintegral_oneSubExpNeg_prod_eq_of_identDistrib (hX 0) (hX 0) hzeroSelf hf)
  calc
    _ ≤ ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω + η ω).prod (ξ ω + η ω)) ∂P :=
      lintegral_mono_ae hmono
    _ = ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, f z ∂(X 0 ω + X 1 ω).prod (X 0 ω + X 1 ω)) ∂Q := htotalEq.symm
    _ ≤ 4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(X 0 ω).prod (X 0 ω)) ∂Q := hcolour
    _ = _ := congrArg (4 * ·) hzeroEq

private noncomputable def truncProd {S : Type*} (T : Set S) (K : ℕ)
    (f : S × S → ℝ≥0∞) : S × S → ℝ≥0∞ :=
  (T ×ˢ T).indicator fun z => min (f z) (K : ℝ≥0∞)

private lemma measurable_truncProd {S : Type*} [MeasurableSpace S] {T : Set S}
    (hT : MeasurableSet T) (K : ℕ) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    Measurable (truncProd T K f) :=
  (hf.min measurable_const).indicator (hT.prod hT)

private lemma truncProd_mono {S : Type*} {T : ℕ → Set S}
    (hT : Monotone T) (f : S × S → ℝ≥0∞) : Monotone fun K => truncProd (T K) K f := by
  intro j k hjk z
  by_cases hz : z ∈ T j ×ˢ T j
  · have hz' : z ∈ T k ×ˢ T k := ⟨hT hjk hz.1, hT hjk hz.2⟩
    simp only [truncProd, Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    exact min_le_min le_rfl (by exact_mod_cast hjk)
  · simp only [truncProd, Set.indicator_of_notMem hz]
    exact bot_le

private lemma finiteSums_ne_top_of_bound {S : Type*}
    (K : ℕ) (f : S × S → ℝ≥0∞) (hf : ∀ z, f z ≤ (K : ℝ≥0∞))
    (N : ℕ) (x : ℕ → S) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, f (x i, x j)) ≠ ∞ := by
  apply WithTop.sum_ne_top.mpr
  intro i hi
  apply WithTop.sum_ne_top.mpr
  intro j hj
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hf (x i, x j))

private lemma lintegral_truncProd_restrict {S : Type*} [MeasurableSpace S]
    {T : Set S} (hT : MeasurableSet T) (K : ℕ) {f : S × S → ℝ≥0∞}
    (_hf : Measurable f) (ρ σ : Measure S) [SFinite ρ] [SFinite σ] :
    (∫⁻ z, truncProd T K f z ∂(ρ.restrict T).prod (σ.restrict T)) =
      ∫⁻ z, truncProd T K f z ∂ρ.prod σ := by
  simp only [Measure.prod_restrict, truncProd, lintegral_indicator (hT.prod hT),
    Measure.restrict_restrict (hT.prod hT), Set.inter_self]

private lemma tendsto_min_natCast (x : ℝ≥0∞) :
    Tendsto (fun K : ℕ => min x (K : ℝ≥0∞)) atTop (𝓝 x) := by
  by_cases hx : x = ∞
  · subst x
    simp only [min_eq_right le_top]
    apply ENNReal.tendsto_nhds_top
    intro N
    filter_upwards [eventually_gt_atTop N] with K hK
    exact_mod_cast hK
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop N] with K hK
    have hxK : x ≤ (K : ℝ≥0∞) := hN.le.trans (by exact_mod_cast hK)
    simp [min_eq_left hxK]

private lemma iSup_truncProd {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ]
    (f : S × S → ℝ≥0∞) (z : S × S) :
    (⨆ K, truncProd (spanningSets μ K) K f z) = f z := by
  have hmono : Monotone fun K => truncProd (spanningSets μ K) K f z := fun j k hjk =>
    truncProd_mono (monotone_spanningSets μ) f hjk z
  have hz1 : z.1 ∈ ⋃ K, spanningSets μ K := by rw [iUnion_spanningSets]; trivial
  have hz2 : z.2 ∈ ⋃ K, spanningSets μ K := by rw [iUnion_spanningSets]; trivial
  obtain ⟨N1, hN1⟩ := Set.mem_iUnion.mp hz1
  obtain ⟨N2, hN2⟩ := Set.mem_iUnion.mp hz2
  let N := max N1 N2
  have hN : z ∈ spanningSets μ N ×ˢ spanningSets μ N :=
    ⟨spanningSets_mono (le_max_left _ _) hN1, spanningSets_mono (le_max_right _ _) hN2⟩
  have hev : (fun K => truncProd (spanningSets μ K) K f z) =ᶠ[atTop]
      fun K : ℕ => min (f z) (K : ℝ≥0∞) := by
    filter_upwards [eventually_ge_atTop N] with K hK
    rw [truncProd, Set.indicator_of_mem]
    exact ⟨spanningSets_mono ((le_max_left _ _).trans hK) hN1,
      spanningSets_mono ((le_max_right _ _).trans hK) hN2⟩
  exact iSup_eq_of_tendsto hmono ((tendsto_min_natCast (f z)).congr' hev.symm)

private lemma lintegral_oneSubExpNeg_truncProd_eq_iSup
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    {ξ η : Ω → Measure S} {μ : Measure S} [SigmaFinite μ] (hξ : IsPoissonProcess ξ μ P)
    (hη : IsPoissonProcess η μ P) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P) =
      ⨆ K, ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P := by
  have hmeas (K : ℕ) : AEMeasurable
      (fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) P :=
    aemeasurable_lintegral_prod_of_isPoissonProcess hξ hη
      (measurable_truncProd (measurableSet_spanningSets μ K) K hf)
  have hmono : ∀ᵐ ω ∂P, Monotone fun K =>
      ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω) := by
    filter_upwards [ae_sigmaFinite_of_isPoissonProcess hη] with ω hω
    let _ := hω
    exact fun j k hjk => lintegral_mono fun z => truncProd_mono (monotone_spanningSets μ) f hjk z
  have hsup : (fun ω => ∫⁻ z, f z ∂(ξ ω).prod (η ω)) =ᵐ[P]
      fun ω => ⨆ K, ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω) := by
    filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
      ae_sigmaFinite_of_isPoissonProcess hη] with ω hξω hηω
    let _ := hξω
    let _ := hηω
    rw [← lintegral_iSup (fun K => measurable_truncProd (measurableSet_spanningSets μ K) K hf)
      (truncProd_mono (monotone_spanningSets μ) f)]
    congr 1
    funext z
    exact (iSup_truncProd μ f z).symm
  calc
    _ = ∫⁻ ω, ⨆ K, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hsup, hmono] with ω hω hmonoω
      rw [hω]
      exact oneSubExpNeg_iSup hmonoω
    _ = _ := lintegral_iSup' (fun K => oneSubExpNeg_mono.measurable.comp_aemeasurable (hmeas K))
      (hmono.mono fun ω hω j k hjk => oneSubExpNeg_mono (hω hjk))

/-- [kallenberg2021], Lemma 15.24: the self-product expectation of `1 - exp (-x)` is bounded by
four times the independent-product expectation when the integrand vanishes on the diagonal. -/
theorem lintegral_oneSubExpNeg_prod_self_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P)
    (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f)
    (hdiag : ∀ x, f (x, x) = 0) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P := by
  let _ := hξ.sigmaFinite
  have hstep (K : ℕ) :
      (∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P) ≤
        4 * ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P := by
    have hfK : Measurable (truncProd (spanningSets μ K) K f) :=
      measurable_truncProd (measurableSet_spanningSets μ K) K hf
    have hdiagK : ∀ x, truncProd (spanningSets μ K) K f (x, x) = 0 := by
      intro x
      by_cases hx : (x, x) ∈ spanningSets μ K ×ˢ spanningSets μ K <;>
        simp [truncProd, hx, hdiag x]
    have hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        truncProd (spanningSets μ K) K f (x i, x j)) ≠ ∞ := by
      apply finiteSums_ne_top_of_bound K
      intro z
      by_cases hz : z ∈ spanningSets μ K ×ˢ spanningSets μ K <;>
        simp [truncProd, hz]
    let _ : IsFiniteMeasure (μ.restrict (spanningSets μ K)) := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_spanningSets_lt_top μ K
    have hξK := isPoissonProcess_restrict hξ (measurableSet_spanningSets μ K)
    have hηK := isPoissonProcess_restrict hη (measurableSet_spanningSets μ K)
    have hindK : IndepFun (fun ω => (ξ ω).restrict (spanningSets μ K))
        (fun ω => (η ω).restrict (spanningSets μ K)) P := by
      simpa only [Function.comp_def] using
        hind.comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_spanningSets μ K))
          (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_spanningSets μ K))
    have h := finite_prod_self_le hξK hηK hindK hfK hdiagK hfin
    have hself : (fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z
        ∂((ξ ω).restrict (spanningSets μ K)).prod ((ξ ω).restrict (spanningSets μ K))) =ᵐ[P]
        fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω) := by
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ] with ω hω
      let _ := hω
      exact lintegral_truncProd_restrict (measurableSet_spanningSets μ K) K hf _ _
    have hcross : (fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z
        ∂((ξ ω).restrict (spanningSets μ K)).prod ((η ω).restrict (spanningSets μ K))) =ᵐ[P]
        fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω) := by
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
        ae_sigmaFinite_of_isPoissonProcess hη] with ω hξω hηω
      let _ := hξω
      let _ := hηω
      exact lintegral_truncProd_restrict (measurableSet_spanningSets μ K) K hf _ _
    rw [lintegral_congr_ae (hself.mono fun _ h => congrArg ENNReal.oneSubExpNeg h),
      lintegral_congr_ae (hcross.mono fun _ h => congrArg ENNReal.oneSubExpNeg h)] at h
    exact h
  calc
    _ = ⨆ K, ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P :=
      lintegral_oneSubExpNeg_truncProd_eq_iSup hξ hξ hf
    _ ≤ ⨆ K, 4 * ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P :=
      iSup_le fun K => (hstep K).trans (le_iSup (fun K => 4 * ∫⁻ ω,
        ENNReal.oneSubExpNeg (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P) K)
    _ = 4 * ⨆ K, ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P :=
      (ENNReal.mul_iSup 4 _).symm
    _ = _ := by rw [← lintegral_oneSubExpNeg_truncProd_eq_iSup hξ hη hf]

/-- [kallenberg2021], Lemma 15.24: the independent-product expectation of `1 - exp (-x)` is
bounded by four times the self-product expectation. -/
theorem lintegral_oneSubExpNeg_prod_le {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η μ P)
    (hind : IndepFun ξ η P) {f : S × S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (η ω)) ∂P ≤
      4 * ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ z, f z ∂(ξ ω).prod (ξ ω)) ∂P := by
  let _ := hξ.sigmaFinite
  have hstep (K : ℕ) :
      (∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P) ≤
        4 * ∫⁻ ω, ENNReal.oneSubExpNeg
          (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P := by
    have hfK : Measurable (truncProd (spanningSets μ K) K f) :=
      measurable_truncProd (measurableSet_spanningSets μ K) K hf
    have hfin : ∀ N (x : ℕ → S), (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        truncProd (spanningSets μ K) K f (x i, x j)) ≠ ∞ := by
      apply finiteSums_ne_top_of_bound K
      intro z
      by_cases hz : z ∈ spanningSets μ K ×ˢ spanningSets μ K <;>
        simp [truncProd, hz]
    let _ : IsFiniteMeasure (μ.restrict (spanningSets μ K)) := by
      constructor
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_spanningSets_lt_top μ K
    have hξK := isPoissonProcess_restrict hξ (measurableSet_spanningSets μ K)
    have hηK := isPoissonProcess_restrict hη (measurableSet_spanningSets μ K)
    have hindK : IndepFun (fun ω => (ξ ω).restrict (spanningSets μ K))
        (fun ω => (η ω).restrict (spanningSets μ K)) P := by
      simpa only [Function.comp_def] using
        hind.comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_spanningSets μ K))
          (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_spanningSets μ K))
    have h := finite_prod_le hξK hηK hindK hfK hfin
    have hself : (fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z
        ∂((ξ ω).restrict (spanningSets μ K)).prod ((ξ ω).restrict (spanningSets μ K))) =ᵐ[P]
        fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω) := by
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ] with ω hω
      let _ := hω
      exact lintegral_truncProd_restrict (measurableSet_spanningSets μ K) K hf _ _
    have hcross : (fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z
        ∂((ξ ω).restrict (spanningSets μ K)).prod ((η ω).restrict (spanningSets μ K))) =ᵐ[P]
        fun ω => ∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω) := by
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
        ae_sigmaFinite_of_isPoissonProcess hη] with ω hξω hηω
      let _ := hξω
      let _ := hηω
      exact lintegral_truncProd_restrict (measurableSet_spanningSets μ K) K hf _ _
    rw [lintegral_congr_ae (hself.mono fun _ h => congrArg ENNReal.oneSubExpNeg h),
      lintegral_congr_ae (hcross.mono fun _ h => congrArg ENNReal.oneSubExpNeg h)] at h
    exact h
  calc
    _ = ⨆ K, ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (η ω)) ∂P :=
      lintegral_oneSubExpNeg_truncProd_eq_iSup hξ hη hf
    _ ≤ ⨆ K, 4 * ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P :=
      iSup_le fun K => (hstep K).trans (le_iSup (fun K => 4 * ∫⁻ ω,
        ENNReal.oneSubExpNeg (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P) K)
    _ = 4 * ⨆ K, ∫⁻ ω, ENNReal.oneSubExpNeg
        (∫⁻ z, truncProd (spanningSets μ K) K f z ∂(ξ ω).prod (ξ ω)) ∂P :=
      (ENNReal.mul_iSup 4 _).symm
    _ = _ := by rw [← lintegral_oneSubExpNeg_truncProd_eq_iSup hξ hξ hf]

/-- On a Dirac intensity, positivity of the two total counts controls both product integrals. -/
theorem lintegral_oneSubExpNeg_prod_dirac {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {c : ℝ≥0} {s : S}
    (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P)
    (hη : IsPoissonProcess η (c • Measure.dirac s) P) (hind : IndepFun ξ η P) :
    ENNReal.oneSubExpNeg 1 * ENNReal.oneSubExpNeg c ≤
        ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (ξ ω)) ∂P ∧
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (η ω)) ∂P ≤ ENNReal.oneSubExpNeg c ^ 2 := by
  let _ := isProbabilityMeasure_of_isPoissonProcess hξ
  let A : Set Ω := {ω | 0 < ξ ω Set.univ}
  let B : Set Ω := {ω | 0 < η ω Set.univ}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable)
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const ((Measure.measurable_coe MeasurableSet.univ).comp hη.measurable)
  have hPA : P A = ENNReal.oneSubExpNeg c := by
    simpa [A] using measure_poisson_pos hξ (B := Set.univ) MeasurableSet.univ
  have hPB : P B = ENNReal.oneSubExpNeg c := by
    simpa [B] using measure_poisson_pos hη (B := Set.univ) MeasurableSet.univ
  constructor
  · have hpoint : (fun ω => ENNReal.oneSubExpNeg 1 * A.indicator (fun _ => (1 : ℝ≥0∞)) ω) ≤ᵐ[P]
        fun ω => ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (ξ ω)) := by
      have hlaw : HasLaw (fun ω => ξ ω Set.univ)
          ((poissonMeasure c).map fun n : ℕ => (n : ℝ≥0∞)) P := by
        simpa using hξ.hasLaw_apply Set.univ MeasurableSet.univ (by simp)
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
        Kallenberg.Internal.JumpProcess.ae_exists_eq_natCast hlaw] with ω hω hint
      let _ := hω
      obtain ⟨n, hn⟩ := hint
      by_cases hωA : ω ∈ A
      · rw [Set.indicator_of_mem hωA, mul_one]
        apply oneSubExpNeg_mono
        rw [lintegral_one_prod]
        have hnpos : 0 < n := by
          by_contra h
          have : n = 0 := Nat.eq_zero_of_not_pos h
          subst n
          have hzero : ξ ω Set.univ = 0 := by simpa only [Nat.cast_zero] using hn
          exact (ne_of_gt (show 0 < ξ ω Set.univ from hωA)) hzero
        rw [hn]
        exact one_le_mul (by exact_mod_cast hnpos) (by exact_mod_cast hnpos)
      · simp [Set.indicator_of_notMem hωA]
    calc
      ENNReal.oneSubExpNeg 1 * ENNReal.oneSubExpNeg c =
          ∫⁻ ω, ENNReal.oneSubExpNeg 1 * A.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_const_mul _ (measurable_const.indicator hA), lintegral_indicator hA,
          lintegral_const, Measure.restrict_apply_univ, hPA]
        simp
      _ ≤ _ := lintegral_mono_ae hpoint
  · have hpoint : (fun ω => ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (η ω))) ≤ᵐ[P]
        fun ω => (A ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      filter_upwards [ae_sigmaFinite_of_isPoissonProcess hξ,
        ae_sigmaFinite_of_isPoissonProcess hη] with ω hξω hηω
      let _ := hηω
      by_cases hωA : ω ∈ A
      · by_cases hωB : ω ∈ B
        · rw [Set.indicator_of_mem (Set.mem_inter hωA hωB)]
          exact oneSubExpNeg_le_one _
        · have hzero : η ω Set.univ = 0 := le_antisymm (le_of_not_gt hωB) bot_le
          rw [Set.indicator_of_notMem (fun h => hωB h.2), lintegral_one_prod, hzero,
            mul_zero, oneSubExpNeg_zero]
      · have hzero : ξ ω Set.univ = 0 := le_antisymm (le_of_not_gt hωA) bot_le
        rw [Set.indicator_of_notMem (fun h => hωA h.1), lintegral_one_prod, hzero,
          zero_mul, oneSubExpNeg_zero]
    calc
      ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ _, 1 ∂(ξ ω).prod (η ω)) ∂P
          ≤ ∫⁻ ω, (A ∩ B).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := lintegral_mono_ae hpoint
      _ = P (A ∩ B) := by
        rw [lintegral_indicator (hA.inter hB), lintegral_const, Measure.restrict_apply_univ]
        simp
      _ = ENNReal.oneSubExpNeg c ^ 2 := by
        have hcounts : IndepFun (fun ω => ξ ω Set.univ) (fun ω => η ω Set.univ) P := by
          simpa [Function.comp_def] using
            hind.comp (Measure.measurable_coe MeasurableSet.univ)
              (Measure.measurable_coe MeasurableSet.univ)
        have hmul := hcounts.measure_inter_preimage_eq_mul {x : ℝ≥0∞ | 0 < x} {x | 0 < x}
          (measurableSet_lt measurable_const measurable_id)
          (measurableSet_lt measurable_const measurable_id)
        have hinter : P (A ∩ B) = P A * P B := by
          simpa only [A, B, Function.comp_def, Set.preimage_ofPred_eq] using hmul
        rw [hinter, hPA, hPB, pow_two]

end Kallenberg.Internal.PointProcesses
