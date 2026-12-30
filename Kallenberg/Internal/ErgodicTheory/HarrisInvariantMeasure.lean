/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.PotentialKernelInvariantLaw
public import Kallenberg.Internal.ErgodicTheory.MeasurableResolventInvariance
public import Kallenberg.Internal.ErgodicTheory.FellerKernelMeasurability
public import Kallenberg.Internal.ErgodicTheory.PotentialMinorants
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.Internal.ErgodicTheory.PotentialExponentialBounds

/-! # Auxiliary results: existence and uniqueness of the invariant measure

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Potentials of a Markov family -/

section General

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {P : Kernel S Ω} {h : S → ℝ≥0∞}

/-- Step for [kallenberg2021], Theorem 26.18: if `h` is bounded and `∫_0^∞ h(X_t) dt = ∞` almost
surely for `P_x`, then `U_h h(x) = 1`. -/
theorem ratePotential_self_eq_one_of_ae_eq_top [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hh : Measurable h)
    {C : ℝ≥0} (hC : ∀ y, h y ≤ C) {x : S} (htop : ∀ᵐ ω ∂P x, ∫⁻ t, h (X t ω) ∂lebesgueNNReal = ∞) :
    ratePotential X P h h x = 1 := by
  rw [ratePotential_self_eq_lintegral hX hh hC x]
  have h1 : ∀ᵐ ω ∂P x, 1 - EReal.exp (-((∫⁻ t, h (X t ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) = (1 : ℝ≥0∞) := by
    filter_upwards [htop] with ω hω
    rw [hω]
    simp
  rw [lintegral_congr_ae h1]
  simp

/-- For `a ≥ 1`, the potential `U_a f` with constant rate `a` of a function `f ≤ M` is at most `M`.
-/
private lemma ratePotential_const_le [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {a : ℝ≥0} (ha : 1 ≤ a)
    {f : S → ℝ≥0∞} {M : ℝ≥0∞} (hM : ∀ y, f y ≤ M) (x : S) :
    ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x ≤ M := by
  have ha' : (1 : ℝ≥0∞) ≤ a := by exact_mod_cast ha
  calc ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x
      ≤ ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) (fun _ ↦ M * (a : ℝ≥0∞)) x :=
        ratePotential_mono (fun y ↦ (hM y).trans (le_mul_of_one_le_right' ha')) x
    _ = M * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) (fun _ ↦ (a : ℝ≥0∞)) x :=
        ratePotential_const_mul hX measurable_const M measurable_const x
    _ ≤ M * 1 := by
        gcongr
        exact ratePotential_self_le_one hX measurable_const x
    _ = M := mul_one M

/-- Step for [kallenberg2021], Theorem 26.18, existence: let `h ≤ 1`, let `ν` be a finite measure
and let `λ` be a measure with `ν(U_h G) = λ G` and `λ(h G) = ν G` for all measurable `G ≥ 0`. Then
`λ(a U_a f) = λ f` for all `a ≥ 1` and all measurable `f ≥ 0`. -/
theorem lintegral_mul_ratePotential_const_eq (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2)
    (hh : Measurable h) (hh1 : ∀ y, h y ≤ 1) {lam ν : Measure S} [IsFiniteMeasure ν]
    (hν : ∀ G : S → ℝ≥0∞, Measurable G → ∫⁻ x, ratePotential X P h G x ∂ν = ∫⁻ x, G x ∂lam)
    (hlam : ∀ G : S → ℝ≥0∞, Measurable G → ∫⁻ x, h x * G x ∂lam = ∫⁻ x, G x ∂ν) {a : ℝ≥0} (ha : 1 ≤ a)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x ∂lam = ∫⁻ x, f x ∂lam := by
  have := hP.isMarkovKernel
  have ha' : (1 : ℝ≥0∞) ≤ a := by exact_mod_cast ha
  have hc : Measurable fun _ : S ↦ (a : ℝ≥0∞) := measurable_const
  -- bounded functions
  have hbdd : ∀ f : S → ℝ≥0∞, Measurable f → ∀ M : ℝ≥0, (∀ y, f y ≤ M) →
      ∫⁻ x, a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x ∂lam = ∫⁻ x, f x ∂lam := by
    intro f hf M hM
    let V : S → ℝ≥0∞ := ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f
    have hV : Measurable V := measurable_ratePotential hX hc hf
    have key (x : S) : ratePotential X P h f x + ratePotential X P h (fun y ↦ h y * V y) x =
        V x + ratePotential X P h (fun y ↦ a * V y) x := by
      have hadd := ratePotential_add (P := P) hX hh (f := fun y ↦ (a - h y) * V y) (g := fun y ↦ h y * V y)
        ((hc.sub hh).mul hV) (hh.mul hV) x
      rw [(ratePotential_eq_add_ratePotential hP hX hf hc hh (fun y ↦ (hh1 y).trans ha') ⟨a, fun _ ↦ le_rfl⟩ x).2, add_assoc]
      refine congrArg (V x + ·) (hadd.symm.trans ?_)
      congr 1
      funext y
      simp only [Pi.add_apply]
      rw [← add_mul, tsub_add_cancel_of_le ((hh1 y).trans ha')]
    have hint := lintegral_congr (μ := ν) key
    rw [lintegral_add_left (measurable_ratePotential hX hh hf), lintegral_add_left hV, hν f hf,
      hν (fun y ↦ h y * V y) (hh.mul hV), hν (fun y ↦ a * V y) (hV.const_mul _), hlam V hV, add_comm] at hint
    have hfin : ∫⁻ x, V x ∂ν ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (lintegral_mono fun x ↦ ratePotential_const_le hX ha hM x)
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top ν _)
    exact ((ENNReal.add_right_inj hfin).1 hint).symm
  -- monotone limits
  let F : ℕ → S → ℝ≥0∞ := fun n y ↦ min (f y) n
  have hF (n : ℕ) : Measurable (F n) := hf.min measurable_const
  have hFmono : Monotone F := fun i j hij y ↦ min_le_min le_rfl (by exact_mod_cast hij)
  have hsup : f = fun y ↦ ⨆ n, F n y := by
    funext y
    simp only [F]
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hVmono : Monotone fun n x ↦ (a : ℝ≥0∞) * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) (F n) x := fun i j hij x ↦ by
    dsimp only
    gcongr
    exact ratePotential_mono (fun y ↦ hFmono hij y) x
  have h1 (x : S) : a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x = ⨆ n, a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) (F n) x := by
    rw [← ENNReal.mul_iSup, ← ratePotential_iSup hX hc hF hFmono x, ← hsup]
  simp_rw [h1]
  rw [lintegral_iSup (fun n ↦ (measurable_ratePotential hX hc (hF n)).const_mul _) hVmono]
  conv_rhs => rw [hsup]
  rw [lintegral_iSup hF hFmono]
  refine iSup_congr fun n ↦ hbdd (F n) (hF n) n fun y ↦ ?_
  exact (min_le_right _ _).trans (by simp)

/-- Lower semicontinuity of the potential in the rate: `U_h F ≤ liminf_n U_{h + δ_n} F` if `h ≤ 1`
and `δ_n → 0`. -/
private lemma ratePotential_le_liminf (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hh : Measurable h) (hh1 : ∀ y, h y ≤ 1)
    {δ : ℕ → ℝ≥0} (hδ : Tendsto δ atTop (𝓝 0)) {F : S → ℝ≥0∞} (hF : Measurable F) (x : S) :
    ratePotential X P h F x ≤ liminf (fun n ↦ ratePotential X P (fun y ↦ h y + δ n) F x) atTop := by
  have hhn (n : ℕ) : Measurable fun y ↦ h y + (δ n : ℝ≥0∞) := hh.add_const _
  have hm (n : ℕ) := measurable_ratePotential_integrand hX (hhn n) hF
  refine le_trans ?_ (lintegral_liminf_le fun n ↦ (hm n).lintegral_prod_left')
  refine lintegral_mono fun ω ↦ ?_
  refine le_trans ?_ (lintegral_liminf_le fun n ↦ (hm n).comp (measurable_id.prodMk measurable_const))
  refine lintegral_mono fun t ↦ le_of_eq (Tendsto.liminf_eq ?_).symm
  have hA : ∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (lintegral_mono fun s ↦ hh1 (X s ω))
    rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, one_mul]
    exact ENNReal.coe_ne_top
  have hsum (n : ℕ) : ∫⁻ s in Set.Iic t, (h (X s ω) + δ n) ∂lebesgueNNReal =
      ∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal + ((δ n * t : ℝ≥0) : ℝ≥0∞) := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ENNReal.coe_mul]
  have hlim : Tendsto (fun n ↦ ∫⁻ s in Set.Iic t, (h (X s ω) + δ n) ∂lebesgueNNReal) atTop
      (𝓝 (∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal)) := by
    simp_rw [hsum]
    have h0 : Tendsto (fun n ↦ ((δ n * t : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_coe.2 (hδ.mul_const t)
      simpa using this
    simpa using h0.const_add (∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal)
  have hcont : Continuous fun a : ℝ≥0∞ ↦ EReal.exp (-(a : EReal)) :=
    ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal)
  refine ENNReal.Tendsto.mul_const ((hcont.tendsto _).comp hlim) (Or.inl ?_)
  rw [Ne, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff]
  simpa using hA

/-- Step for [kallenberg2021], Theorem 26.18, uniqueness: let `h ≤ 1` and let `λ` be a σ-finite
measure with `λ(a U_a f) = λ f` for all `a > 0`. Then `λ(h U_h F) ≤ λ F` for every measurable
`F ≥ 0` with `λ F < ∞`. -/
theorem lintegral_mul_ratePotential_le (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2)
    (hh : Measurable h) (hh1 : ∀ y, h y ≤ 1) {lam : Measure S}
    (hinv : ∀ a : ℝ≥0, 0 < a → ∀ f : S → ℝ≥0∞, Measurable f →
      ∫⁻ x, a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) f x ∂lam = ∫⁻ x, f x ∂lam)
    {F : S → ℝ≥0∞} (hF : Measurable F) (hFlam : ∫⁻ x, F x ∂lam ≠ ∞) :
    ∫⁻ x, h x * ratePotential X P h F x ∂lam ≤ ∫⁻ x, F x ∂lam := by
  -- the bound for the rates `h + δ`
  have hstep : ∀ δ : ℝ≥0, 0 < δ → ∫⁻ x, h x * ratePotential X P (fun y ↦ h y + δ) F x ∂lam ≤ ∫⁻ x, F x ∂lam := by
    intro δ hδ
    let a : ℝ≥0 := 1 + δ
    have ha : 0 < a := by positivity
    have hc : Measurable fun _ : S ↦ (a : ℝ≥0∞) := measurable_const
    have hhδ : Measurable fun y ↦ h y + (δ : ℝ≥0∞) := hh.add_const _
    have hle (y : S) : h y + δ ≤ (a : ℝ≥0∞) := by
      simp only [a, ENNReal.coe_add, ENNReal.coe_one]
      gcongr
      exact hh1 y
    let G : S → ℝ≥0∞ := ratePotential X P (fun y ↦ h y + δ) F
    have hG : Measurable G := measurable_ratePotential hX hhδ hF
    have hGle (x : S) : G x ≤ ratePotential X P (fun _ ↦ (δ : ℝ≥0∞)) F x := by
      rw [(ratePotential_eq_add_ratePotential hP hX hF hhδ measurable_const (fun y ↦ le_add_self) ⟨a, hle⟩ x).1]
      exact le_self_add
    have hδG : ∫⁻ x, δ * G x ∂lam ≠ ∞ := by
      refine ne_top_of_le_ne_top hFlam ?_
      rw [← hinv δ hδ F hF]
      exact lintegral_mono fun x ↦ mul_le_mul_right (hGle x) _
    have hGfin : ∫⁻ x, G x ∂lam ≠ ∞ := by
      rw [lintegral_const_mul _ hG] at hδG
      intro htop
      rw [htop, ENNReal.mul_top (by exact_mod_cast hδ.ne')] at hδG
      exact hδG rfl
    have haG : ∫⁻ x, (a : ℝ≥0∞) * G x ∂lam ≠ ∞ := by
      rw [lintegral_const_mul _ hG]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hGfin
    let D : S → ℝ≥0∞ := fun y ↦ (a - (h y + δ)) * G y
    have hD : Measurable D := (hc.sub hhδ).mul hG
    have hres (x : S) : a * G x = a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) F x + a * ratePotential X P (fun _ ↦ (a : ℝ≥0∞)) D x := by
      rw [← mul_add]
      congr 1
      exact (ratePotential_eq_add_ratePotential hP hX hF hc hhδ hle ⟨a, fun _ ↦ le_rfl⟩ x).1
    have hI := lintegral_congr (μ := lam) hres
    rw [lintegral_add_left ((measurable_ratePotential hX hc hF).const_mul _), hinv a ha F hF, hinv a ha D hD] at hI
    have hDsum : ∫⁻ x, D x ∂lam + ∫⁻ x, (h x + δ) * G x ∂lam = ∫⁻ x, a * G x ∂lam := by
      rw [← lintegral_add_left hD]
      refine lintegral_congr fun x ↦ ?_
      simp only [D]
      rw [← add_mul, tsub_add_cancel_of_le (hle x)]
    have hDfin : ∫⁻ x, D x ∂lam ≠ ∞ := ne_top_of_le_ne_top haG (hDsum ▸ le_self_add)
    have heq : ∫⁻ x, (h x + δ) * G x ∂lam = ∫⁻ x, F x ∂lam := by
      rw [hI, add_comm (∫⁻ x, F x ∂lam)] at hDsum
      exact (ENNReal.add_right_inj hDfin).1 hDsum
    rw [← heq]
    exact lintegral_mono fun x ↦ mul_le_mul_left le_self_add _
  -- let `δ` decrease to `0`
  let δ : ℕ → ℝ≥0 := fun n ↦ 1 / ((n : ℝ≥0) + 1)
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδpos (n : ℕ) : 0 < δ n := by positivity
  have hUm (n : ℕ) : Measurable (ratePotential X P (fun y ↦ h y + δ n) F) := measurable_ratePotential hX (hh.add_const _) hF
  have hwd {g : S → ℝ≥0∞} (hg : Measurable g) : ∫⁻ x, h x * g x ∂lam = ∫⁻ x, g x ∂lam.withDensity h :=
    (lintegral_withDensity_eq_lintegral_mul lam hh hg).symm
  rw [hwd (measurable_ratePotential hX hh hF)]
  calc ∫⁻ x, ratePotential X P h F x ∂lam.withDensity h
      ≤ ∫⁻ x, liminf (fun n ↦ ratePotential X P (fun y ↦ h y + δ n) F x) atTop ∂lam.withDensity h :=
        lintegral_mono fun x ↦ ratePotential_le_liminf hX hh hh1 hδ0 hF x
    _ ≤ liminf (fun n ↦ ∫⁻ x, ratePotential X P (fun y ↦ h y + δ n) F x ∂lam.withDensity h) atTop := lintegral_liminf_le hUm
    _ ≤ ∫⁻ x, F x ∂lam := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        refine hn.trans ?_
        rw [← hwd (hUm n)]
        exact hstep (δ n) (hδpos n)

end General

/-! ### Harris recurrent Feller processes -/

section Harris

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Step for [kallenberg2021], Theorem 26.18: for a Harris recurrent process and a bounded,
measurable function `g > 0`, `U_g g = 1` everywhere. -/
theorem ratePotential_self_eq_one_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) {g : S → ℝ≥0∞} (hg : Measurable g) {C : ℝ≥0}
    (hC : ∀ y, g y ≤ C) (hpos : ∀ y, g y ≠ 0) (x : S) :
    ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P g g x = 1 := by
  have hM := (isMarkovFamily_of_isConservativeFellerFamily h.isConservativeFellerFamily).1
  have := hM.isMarkovKernel
  refine ratePotential_self_eq_one_of_ae_eq_top measurable_eval_and_shift_cadlagPath.1 hg hC ?_
  have hopen : ρ.IsOpenPosMeasure := isOpenPosMeasure_of_hasContinuousPositiveDensity
    h.isConservativeFellerFamily.isFellerTransitionSemigroup h.hasContinuousPositiveDensity
  let B : ℕ → Set S := fun n ↦ {y | (n : ℝ≥0∞)⁻¹ ≤ g y}
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const hg
  obtain ⟨n, hn⟩ : ∃ n, ρ (B n) ≠ 0 := by
    by_contra! hcon
    have hU : (⋃ n, B n) = Set.univ := by
      refine Set.eq_univ_of_forall fun y ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (hpos y)
      exact Set.mem_iUnion.2 ⟨n, hn.le⟩
    have h0 : ρ Set.univ = 0 := hU ▸ measure_iUnion_null hcon
    exact (isOpen_univ.measure_pos ρ ⟨x, trivial⟩).ne' h0
  filter_upwards [h.ae_lintegral_eq_top x (hB n) hn] with ω hω
  have hsec : Measurable fun t : ℝ≥0 ↦ ω.1 t := measurable_cadlagPath_apply ω
  refine top_unique ?_
  calc ∞ = (n : ℝ≥0∞)⁻¹ * ∫⁻ t, (B n).indicator (fun _ ↦ 1) (ω.1 t) ∂lebesgueNNReal := by
        rw [hω, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))]
    _ = ∫⁻ t, (n : ℝ≥0∞)⁻¹ * (B n).indicator (fun _ ↦ 1) (ω.1 t) ∂lebesgueNNReal :=
        (lintegral_const_mul _ ((measurable_const.indicator (hB n)).comp hsec)).symm
    _ ≤ ∫⁻ t, g (ω.1 t) ∂lebesgueNNReal := by
        refine lintegral_mono fun t ↦ ?_
        by_cases ht : ω.1 t ∈ B n
        · rw [Set.indicator_of_mem ht, mul_one]
          exact ht
        · simp [Set.indicator_of_notMem ht]

/-- [kallenberg2021], Theorem 26.18 (Harris, Watanabe): for a Harris recurrent Feller process with
supporting measure `ρ`, (i) there is a locally finite, invariant measure `λ`, equivalent to `ρ`;
(ii) every σ-finite, invariant measure is a multiple `c λ` of `λ`, with `0 ≤ c < ∞`. -/
theorem exists_invariant_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) :
    ∃ lam : Measure S, IsLocallyFiniteMeasure lam ∧ (∀ t, (κ t).Invariant lam) ∧ lam ≪ ρ ∧ ρ ≪ lam ∧
      ∀ lam' : Measure S, SigmaFinite lam' → (∀ t, (κ t).Invariant lam') → ∃ c : ℝ≥0, lam' = (c : ℝ≥0∞) • lam := by
  rcases isEmpty_or_nonempty S with hS | hS
  · refine ⟨0, inferInstance, fun t ↦ ?_, ?_, ?_, fun lam' _ _ ↦ ⟨0, ?_⟩⟩
    · exact Measure.eq_zero_of_isEmpty _
    · exact Measure.AbsolutelyContinuous.zero _
    · rw [Measure.eq_zero_of_isEmpty ρ]
    · rw [Measure.eq_zero_of_isEmpty lam', smul_zero]
  have hP := h.isConservativeFellerFamily
  have hρ := h.hasContinuousPositiveDensity
  have hM := (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have := hM.isMarkovKernel
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S ↦ p.2.1 p.1 := measurable_eval_and_shift_cadlagPath.1
  have hsem := hP.isFellerTransitionSemigroup.isTransitionSemigroup
  have hjm : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B :=
    fun B hB ↦ measurable_uncurry_of_isFellerTransitionSemigroup hP.isFellerTransitionSemigroup hB
  obtain ⟨g, k, hgk⟩ := exists_isPotentialMinorant hP hρ
  let H : S → ℝ≥0∞ := fun y ↦ g y
  have hH : Measurable H := hgk.continuous_left.measurable.coe_nnreal_ennreal
  have hk : Measurable fun y ↦ (k y : ℝ≥0∞) := hgk.continuous_right.measurable.coe_nnreal_ennreal
  have hH1 (y : S) : H y ≤ 1 := ENNReal.coe_le_one_iff.2 (hgk.left_mem y).2
  have hH0 (y : S) : H y ≠ 0 := ENNReal.coe_ne_zero.2 (hgk.left_mem y).1.ne'
  have hHtop (y : S) : H y ≠ ∞ := ENNReal.coe_ne_top
  have hUH := ratePotential_self_eq_one_of_isHarrisRecurrent h hH (C := 1) (by simpa using hH1) hH0
  obtain ⟨⟨Q, hQ, -⟩, hQop⟩ := existsUnique_isRatePotentialKernel (X := fun t (ω : CadlagPath S) ↦ ω.1 t) (P := P) hX hH
  have hQG (G : S → ℝ≥0∞) (hG : Measurable G) (x : S) := hQop Q hQ G hG x
  obtain ⟨ν, hνQ, hνρ, hρν, -, huniq⟩ := exists_isInvariantDistribution_of_isRatePotentialKernel hP hρ hgk hQ hUH
  have := hνQ.isProbabilityMeasure
  -- the measure `λ = h⁻¹ ν`
  let lam : Measure S := ν.withDensity fun y ↦ ((g y)⁻¹ : ℝ≥0)
  have hinvm : Measurable fun y ↦ (((g y)⁻¹ : ℝ≥0) : ℝ≥0∞) := hgk.continuous_left.measurable.inv.coe_nnreal_ennreal
  have hinvH (y : S) : (((g y)⁻¹ : ℝ≥0) : ℝ≥0∞) = (H y)⁻¹ := ENNReal.coe_inv (hgk.left_mem y).1.ne'
  have hlf : IsLocallyFiniteMeasure lam :=
    IsLocallyFiniteMeasure.withDensity_coe (hgk.continuous_left.inv₀ fun y ↦ (hgk.left_mem y).1.ne')
  have hlamG (G : S → ℝ≥0∞) (hG : Measurable G) : ∫⁻ x, G x ∂lam = ∫⁻ x, (H x)⁻¹ * G x ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul ν hinvm hG]
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, hinvH]
  have hinv (t : ℝ≥0) : (κ t).Invariant lam := by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hsem.zero]
      exact Measure.id_comp
    refine (forall_invariant_iff_forall_semigroupResolvent_of_measurable hsem hjm lam one_pos).2 (fun a ha f hf ↦ ?_) t (pos_iff_ne_zero.2 ht)
    rw [← ratePotential_const_eq_semigroupResolvent hP a hf]
    refine lintegral_mul_ratePotential_const_eq (ν := ν) hM hX hH hH1 (fun G hG ↦ ?_) (fun G hG ↦ ?_) ha hf
    · have hG' : Measurable fun x ↦ (H x)⁻¹ * G x := hH.inv.mul hG
      rw [hlamG G hG]
      conv_rhs => rw [← hνQ.invariant.def, Measure.lintegral_bind Q.aemeasurable hG'.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      have h1 := hQG _ hG' x
      rw [Kernel.transitionOpENNReal] at h1
      rw [h1]
      congr 1
      funext y
      rw [← mul_assoc, ENNReal.mul_inv_cancel (hH0 y) (hHtop y), one_mul]
    · rw [hlamG (fun x ↦ H x * G x) (hH.mul hG)]
      refine lintegral_congr fun x ↦ ?_
      rw [← mul_assoc, ENNReal.inv_mul_cancel (hH0 x) (hHtop x), one_mul]
  refine ⟨lam, hlf, hinv, (withDensity_absolutelyContinuous _ _).trans hνρ, hρν.trans ?_, fun lam' hsf hinv' ↦ ?_⟩
  · refine withDensity_absolutelyContinuous' hinvm.aemeasurable (ae_of_all _ fun y ↦ ?_)
    rw [hinvH]
    exact ENNReal.inv_ne_zero.2 (hHtop y)
  -- uniqueness: the measure `ν' = h λ'`
  let ν' : Measure S := lam'.withDensity H
  have hν'sf : SigmaFinite ν' := SigmaFinite.withDensity_of_ne_top' hHtop
  have hres (a : ℝ≥0) (ha : 0 < a) (f : S → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ x, a * ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (a : ℝ≥0∞)) f x ∂lam' = ∫⁻ x, f x ∂lam' := by
    rw [ratePotential_const_eq_semigroupResolvent hP a hf]
    exact (forall_invariant_iff_forall_semigroupResolvent_of_measurable hsem hjm lam' ha).1 (fun t _ ↦ hinv' t) a le_rfl f hf
  have hsub (B : Set S) (hB : MeasurableSet B) : ∫⁻ x, Q x B ∂ν' ≤ ν' B := by
    rcases eq_or_ne (ν' B) ∞ with htop | hfin
    · rw [htop]
      exact le_top
    have hBH : Measurable (B.indicator H) := hH.indicator hB
    have hBeq : ν' B = ∫⁻ x, B.indicator H x ∂lam' := by
      rw [withDensity_apply _ hB, lintegral_indicator hB]
    rw [lintegral_withDensity_eq_lintegral_mul lam' hH (Q.measurable_coe hB), hBeq]
    refine le_trans (le_of_eq ?_) (lintegral_mul_ratePotential_le hM hX hH hH1 hres hBH (hBeq ▸ hfin))
    refine lintegral_congr fun x ↦ ?_
    rw [Pi.mul_apply, hQ x hB]
  have hν'fin : IsFiniteMeasure ν' := by
    obtain ⟨n, hn⟩ : ∃ n, ρ (spanningSets ν' n) ≠ 0 := by
      by_contra! hcon
      have hopen : ρ.IsOpenPosMeasure := isOpenPosMeasure_of_hasContinuousPositiveDensity hP.isFellerTransitionSemigroup hρ
      have h0 : ρ Set.univ = 0 := iUnion_spanningSets ν' ▸ measure_iUnion_null hcon
      exact (isOpen_univ.measure_pos ρ Set.univ_nonempty).ne' h0
    let B := spanningSets ν' n
    have hB : MeasurableSet B := measurableSet_spanningSets ν' n
    have hBH : Measurable (B.indicator H) := hH.indicator hB
    let c : ℝ≥0∞ := ∫⁻ y, k y * B.indicator H y ∂ρ
    have hc : c ≠ 0 := by
      intro hc0
      have hae := (lintegral_eq_zero_iff (hk.mul hBH)).1 hc0
      refine hn (measure_mono_null (fun y hy ↦ ?_) hae)
      have hky : (k y : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hgk.right_mem y).1.ne'
      have : (k y : ℝ≥0∞) * B.indicator H y ≠ 0 := by
        rw [Set.indicator_of_mem hy]
        exact mul_ne_zero hky (hH0 y)
      exact this
    have hle : c * ν' Set.univ ≤ ν' B := by
      rw [← lintegral_const]
      refine (lintegral_mono fun x ↦ ?_).trans (hsub B hB)
      have h1 := hgk.le_ratePotential (B.indicator H) hBH x
      rw [hUH x, mul_one] at h1
      rw [hQ x hB]
      exact h1
    refine ⟨lt_top_iff_ne_top.2 fun htop ↦ ?_⟩
    rw [htop, ENNReal.mul_top hc] at hle
    exact (measure_spanningSets_lt_top ν' n).not_ge hle
  have hQν' : Q.Invariant ν' := by
    have hle : ν'.bind Q ≤ ν' := Measure.le_iff.2 fun B hB ↦ by
      rw [Measure.bind_apply hB Q.aemeasurable]
      exact hsub B hB
    have : IsFiniteMeasure (ν'.bind Q) := isFiniteMeasure_of_le ν' hle
    refine Measure.eq_of_le_of_measure_univ_eq hle ?_
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    have h1 (x : S) : Q x Set.univ = 1 := by
      rw [hQ x MeasurableSet.univ, Set.indicator_univ]
      exact hUH x
    simp_rw [h1]
    rw [lintegral_const, one_mul]
  obtain ⟨c, hc⟩ := huniq ν' hν'sf hQν'
  refine ⟨c, ?_⟩
  have hback : ν'.withDensity (H⁻¹) = lam' := withDensity_inv_same hH (ae_of_all _ hH0) (ae_of_all _ hHtop)
  have hlam : lam = ν.withDensity (H⁻¹) := congrArg ν.withDensity (funext hinvH)
  rw [← hback, hc, hlam, withDensity_smul_measure]

end Harris

end Kallenberg.Internal.ErgodicTheory
