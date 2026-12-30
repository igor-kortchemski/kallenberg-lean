/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.PotentialMinorants
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.RatePotentialGeometricDecay
public import Kallenberg.Internal.ErgodicTheory.PotentialExponentialBounds
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.Internal.ErgodicTheory.PotentialKernelInvariantLaw
public import Kallenberg.Internal.ErgodicTheory.ContinuousRatePotentials
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.Measure.TotalVariation
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Auxiliary results: the dichotomy: Harris recurrent or uniformly transient

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- For a measurable function bounded by `1`, the zero-rate potential is the supremum of the
potentials with rates `(n + 1)⁻¹ h`. -/
private lemma ratePotential_zero_eq_iSup_mul {S Ω : Type*} [MeasurableSpace S]
    {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {P : Kernel S Ω} {h f : S → ℝ≥0∞}
    (hX : Measurable fun p : ℝ≥0 × Ω => X p.1 p.2)
    (hh : Measurable h) (hh_le_one : ∀ y, h y ≤ 1) (hf : Measurable f) (x : S) :
    ratePotential X P (fun _ => (0 : ℝ≥0∞)) f x =
      ⨆ n : ℕ, ratePotential X P
        (fun y => ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) * h y) f x := by
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  let Hn : ℕ → S → ℝ≥0∞ := fun n y => (e n : ℝ≥0∞) * h y
  have he_le_one : ∀ n, e n ≤ 1 := by
    intro n
    dsimp [e]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 n)
  have he_anti : Antitone e := by
    intro m n hmn
    dsimp [e]
    gcongr
  have hHn_meas : ∀ n, Measurable (Hn n) := fun n =>
    measurable_const.mul hh
  have hD : ∀ n, Measurable fun p : ℝ≥0 × Ω =>
      EReal.exp (-((∫⁻ s in Set.Iic p.1, Hn n (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X p.1 p.2) := fun n =>
    measurable_ratePotential_integrand hX (hHn_meas n) hf
  have hD0 : Measurable fun p : ℝ≥0 × Ω =>
      EReal.exp (-((∫⁻ s in Set.Iic p.1,
        (fun _ : S => (0 : ℝ≥0∞)) (X s p.2) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
        f (X p.1 p.2) :=
    measurable_ratePotential_integrand hX measurable_const hf
  have he_tendsto : Tendsto e atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp_cont : Continuous fun a : ℝ≥0∞ => EReal.exp (-(a : EReal)) :=
    ENNReal.continuous_exp.comp (continuous_neg.comp continuous_coe_ennreal_ereal)
  have hpoint_eq : ∀ (ω : Ω) (t : ℝ≥0),
      EReal.exp (-((∫⁻ s in Set.Iic t,
        (fun _ : S => (0 : ℝ≥0∞)) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) =
        ⨆ n : ℕ, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          f (X t ω) := by
    intro ω t
    let A0 : ℝ≥0∞ := ∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal
    have hA0_le : A0 ≤ (t : ℝ≥0∞) := by
      calc A0 ≤ ∫⁻ _ in Set.Iic t, (1 : ℝ≥0∞) ∂lebesgueNNReal :=
            setLIntegral_mono' measurableSet_Iic fun s _ => hh_le_one (X s ω)
        _ = lebesgueNNReal (Set.Iic t) := setLIntegral_one _
        _ = (t : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic t
    have hA0_ne_top : A0 ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top hA0_le
    have hAn_eq : ∀ n, ∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal =
        (e n : ℝ≥0∞) * A0 := by
      intro n
      change ∫⁻ s, ((e n : ℝ≥0∞) * h (X s ω)) ∂(lebesgueNNReal.restrict (Set.Iic t)) = _
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    let a0 : ℝ≥0 := A0.toNNReal
    have hA0_eq : A0 = (a0 : ℝ≥0∞) := (ENNReal.coe_toNNReal hA0_ne_top).symm
    have hAn_tendsto : Tendsto (fun n => ∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal)
        atTop (𝓝 0) := by
      have hprod : Tendsto (fun n => e n * a0) atTop (𝓝 0) := by
        simpa using he_tendsto.mul_const a0
      have hcoe : Tendsto (fun n => ((e n * a0 : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
        simpa using (ENNReal.tendsto_coe.2 hprod)
      refine hcoe.congr' ?_
      filter_upwards with n
      rw [hAn_eq n, hA0_eq, ← ENNReal.coe_mul]
    have hexp_tendsto : Tendsto (fun n =>
        EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)))
        atTop (𝓝 1) := by
      have h := (hexp_cont.tendsto 0).comp hAn_tendsto
      have h' := Tendsto.congr' (Eventually.of_forall fun n =>
        (rfl : (fun a : ℝ≥0∞ => EReal.exp (-(a : EReal)))
          (∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal) =
            EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
              ∂lebesgueNNReal : ℝ≥0∞) : EReal)))) h
      simpa using h'
    have hsup_exp : (⨆ n : ℕ,
        EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))) = 1 := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun n => ?_
        rw [EReal.exp_le_one_iff]
        exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
      · exact le_of_tendsto' hexp_tendsto fun n =>
          le_iSup (fun n : ℕ =>
            EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal))) n
    have hbase : EReal.exp (-((∫⁻ s in Set.Iic t,
        (fun _ : S => (0 : ℝ≥0∞)) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) = 1 := by
      simp
    rw [hbase, one_mul]
    change f (X t ω) = ⨆ n : ℕ,
      EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)
    rw [← ENNReal.iSup_mul, hsup_exp, one_mul]
  have hinner_eq : ∀ ω : Ω,
      (∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t,
        (fun _ : S => (0 : ℝ≥0∞)) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)
        ∂lebesgueNNReal) =
      ⨆ n : ℕ, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
        ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal := by
    intro ω
    have hF_meas : ∀ n, Measurable fun t : ℝ≥0 =>
        EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          f (X t ω) := fun n =>
      (hD n).comp (measurable_id.prodMk measurable_const)
    have hF_mono : Monotone fun n => fun t : ℝ≥0 =>
        EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
          f (X t ω) := by
      refine monotone_nat_of_le_succ fun n t => ?_
      gcongr
      rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact setLIntegral_mono' measurableSet_Iic fun s _ => by
        dsimp [Hn]
        gcongr
        exact he_anti (Nat.le_succ n)
    calc (∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t,
          (fun _ : S => (0 : ℝ≥0∞)) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)
          ∂lebesgueNNReal)
        = ∫⁻ t, ⨆ n : ℕ, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
            ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal :=
            lintegral_congr fun t => hpoint_eq ω t
      _ = ⨆ n : ℕ, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
            ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal :=
            lintegral_iSup hF_meas hF_mono
  have hinner_meas : ∀ n, Measurable fun ω : Ω =>
      ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
        ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal := fun n =>
    (hD n).lintegral_prod_left'
  have hinner_mono : Monotone fun n => fun ω : Ω =>
      ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
        ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal := by
    refine monotone_nat_of_le_succ fun n ω => ?_
    refine lintegral_mono fun t => ?_
    gcongr
    rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact setLIntegral_mono' measurableSet_Iic fun s _ => by
      dsimp [Hn]
      gcongr
      exact he_anti (Nat.le_succ n)
  unfold ratePotential
  calc (∫⁻ ω, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t,
        (fun _ : S => (0 : ℝ≥0∞)) (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω)
        ∂lebesgueNNReal ∂P x)
      = ∫⁻ ω, ⨆ n : ℕ, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
          ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal ∂P x := by
          refine lintegral_congr fun ω => hinner_eq ω
    _ = ⨆ n : ℕ, ∫⁻ ω, ∫⁻ t, EReal.exp (-((∫⁻ s in Set.Iic t, Hn n (X s ω)
          ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X t ω) ∂lebesgueNNReal ∂P x :=
          lintegral_iSup hinner_meas hinner_mono

/-- Iterates a pointwise inequality `g ≤ Q g` for powers of a kernel. -/
private lemma le_kernel_pow_transitionOpENNReal_of_le {S : Type*} [MeasurableSpace S]
    {Q : Kernel S S} {g : S → ℝ≥0∞} (hg : Measurable g)
    (hstep : ∀ x, g x ≤ Q.transitionOpENNReal g x) (n : ℕ) (x : S) :
    g x ≤ (Q ^ n).transitionOpENNReal g x := by
  induction n generalizing x with
  | zero =>
      rw [pow_zero]
      change g x ≤ (Kernel.id : Kernel S S).transitionOpENNReal g x
      rw [Kernel.transitionOpENNReal, Kernel.lintegral_id' hg x]
  | succ n ih =>
      have hmono : Q.transitionOpENNReal g x ≤
          Q.transitionOpENNReal ((Q ^ n).transitionOpENNReal g) x := by
        rw [Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
        exact lintegral_mono fun y => ih y
      have hcomp : Q.transitionOpENNReal ((Q ^ n).transitionOpENNReal g) x =
          (Q ^ (n + 1)).transitionOpENNReal g x := by
        rw [pow_succ, Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
        change ∫⁻ y, ((Q ^ n).transitionOpENNReal g) y ∂Q x =
          ∫⁻ y, g y ∂((Q ^ n) ∘ₖ Q) x
        rw [Kernel.lintegral_comp (Q ^ n) Q x hg]
        rfl
      exact (hstep x).trans (hmono.trans_eq hcomp)

/-- The integral of a measurable function with values in `[0, 1]` is continuous with respect to
the total variation distance of probability measures. -/
private lemma tendsto_lintegral_of_tendsto_etvDist {S : Type*} [MeasurableSpace S]
    {μ : ℕ → Measure S} {ν : Measure S} [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] {g : S → ℝ≥0∞} (hg1 : ∀ y, g y ≤ 1)
    (hconv : Tendsto (fun n => etvDist (μ n) ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ y, g y ∂μ n) atTop (𝓝 (∫⁻ y, g y ∂ν)) := by
  let B : ℝ≥0∞ := ∫⁻ y, g y ∂ν
  have hUpper : ∀ n, ∫⁻ y, g y ∂μ n ≤ B + 1 * etvDist (μ n) ν := by
    intro n
    have h := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist
      (α := μ n) (β := ν) (h := g) (M := 1) hg1 Set.univ
    simpa [B] using h
  have hLower : ∀ n, B - etvDist (μ n) ν ≤ ∫⁻ y, g y ∂μ n := by
    intro n
    have h := Kallenberg.Internal.Measure.setLIntegral_le_add_mul_etvDist
      (α := ν) (β := μ n) (h := g) (M := 1) hg1 Set.univ
    rw [etvDist_comm ν (μ n)] at h
    rw [tsub_le_iff_right]
    simpa [B] using h
  have hB_le_one : B ≤ 1 := by
    calc B ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono hg1
      _ = 1 * ν Set.univ := lintegral_const _
      _ = 1 := by simp
  have hB_ne_top : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hB_le_one
  have hLowerLim : Tendsto (fun n => B - etvDist (μ n) ν) atTop (𝓝 B) := by
    have h := (ENNReal.continuous_sub_left hB_ne_top).tendsto 0 |>.comp hconv
    have h' := Tendsto.congr' (Eventually.of_forall fun n =>
      (rfl : (fun x : ℝ≥0∞ => B - x) (etvDist (μ n) ν) =
        B - etvDist (μ n) ν)) h
    simpa using h'
  have hUpperLim : Tendsto (fun n => B + 1 * etvDist (μ n) ν) atTop (𝓝 B) := by
    have h := ENNReal.Tendsto.const_mul hconv (a := (1 : ℝ≥0∞)) (Or.inr ENNReal.one_ne_top)
    have h' := h.const_add B
    simpa using h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLowerLim hUpperLim hLower hUpper

/-- If `S` is nonempty, a Harris recurrent process is not uniformly transient. -/
private lemma not_isHarrisRecurrent_and_isUniformlyTransient {S : Type*}
    [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    {ρ : Measure S} (hS : Nonempty S) (hHarr : IsHarrisRecurrent κ P ρ)
    (hTrans : IsUniformlyTransient P) : False := by
  classical
  let x0 : S := hS.some
  obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds x0
  have hopen : ρ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_hasContinuousPositiveDensity
      hHarr.isConservativeFellerFamily.isFellerTransitionSemigroup
      hHarr.hasContinuousPositiveDensity
  have hρK_ne : ρ K ≠ 0 := by
    obtain ⟨U, hUK, hUopen, hxU⟩ := mem_nhds_iff.mp hKmem
    have hUne : 0 < ρ U := pos_iff_ne_zero.mpr (hopen.open_pos U hUopen ⟨x0, hxU⟩)
    exact (lt_of_lt_of_le hUne (measure_mono hUK)).ne'
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hae := hHarr.ae_lintegral_eq_top x0 hKmeas hρK_ne
  let occ : S → ℝ≥0∞ := fun x =>
    ∫⁻ ω, ∫⁻ t, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂P x
  have hprobx : IsProbabilityMeasure (P x0) :=
    ((isMarkovFamily_of_isConservativeFellerFamily hHarr.isConservativeFellerFamily).1.isMarkovKernel).isProbabilityMeasure x0
  have hocc_top : occ x0 = ∞ := by
    change ∫⁻ ω, (∫⁻ t, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t)
      ∂lebesgueNNReal) ∂P x0 = ∞
    calc ∫⁻ ω, (∫⁻ t, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t)
          ∂lebesgueNNReal) ∂P x0
        = ∫⁻ _, (∞ : ℝ≥0∞) ∂P x0 := lintegral_congr_ae hae
      _ = ∞ * (P x0) Set.univ := lintegral_const ∞
      _ = ∞ := by rw [hprobx.measure_univ, mul_one]
  have hsup : (⨆ x, occ x) < ∞ := hTrans hK
  have hle : occ x0 ≤ ⨆ x, occ x := le_iSup occ x0
  exact (lt_of_le_of_lt hle hsup).ne hocc_top

/-- Let `h` and `k` be functions with `IsPotentialMinorant P ρ h k`. If `U_h h` is not identically
`1`, then the process is uniformly transient. -/
private lemma isUniformlyTransient_of_not_forall_ratePotential_eq_one {S : Type*}
    [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    {ρ : Measure S} {h k : S → ℝ≥0} {Q : Kernel S S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (hhk : IsPotentialMinorant P ρ h k)
    (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) => ω.1 t) P
      (fun y => (h y : ℝ≥0∞)) Q)
    (hnot : ¬ ∀ x, ratePotential (fun t (ω : CadlagPath S) => ω.1 t) P
      (fun y => (h y : ℝ≥0∞)) (fun y => (h y : ℝ≥0∞)) x = 1) :
    IsUniformlyTransient P := by
  classical
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  let H : S → ℝ≥0∞ := fun y => (h y : ℝ≥0∞)
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hPm : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S => X p.1 p.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hHmeas : Measurable H :=
    ENNReal.continuous_coe.measurable.comp hhk.continuous_left.measurable
  have hHle1 : ∀ y, H y ≤ 1 := fun y => ENNReal.coe_le_coe.mpr (hhk.left_mem y).2
  have hHbound : ∃ C : ℝ≥0, ∀ y, H y ≤ (C : ℝ≥0∞) := ⟨1, hHle1⟩
  obtain ⟨r, hr_pos, hr_lt_one, hgeom⟩ :=
    exists_iSup_pow_le_of_isRatePotentialKernel hP hρ hhk hQ hnot
  let R : ℝ≥0∞ := (r : ℝ≥0∞)
  let C : ℝ≥0∞ := (1 - R)⁻¹
  have hR_lt_one : R < 1 := by
    change (r : ℝ≥0∞) < 1
    exact_mod_cast hr_lt_one
  have hQtrans : ∀ (f : S → ℝ≥0∞), Measurable f → ∀ x,
      Q.transitionOpENNReal f x = ratePotential X P H (fun y => H y * f y) x :=
    fun f hf x => isRatePotentialKernel_transitionOpENNReal hX hHmeas hQ hf x
  have hpow_apply_meas : ∀ (n : ℕ) {f : S → ℝ≥0∞}, Measurable f →
      Measurable ((Q ^ n).transitionOpENNReal f) := by
    intro n f hf
    exact hf.lintegral_kernel (κ := Q ^ n)
  have hpow_comp_Q : ∀ (n : ℕ) {f : S → ℝ≥0∞}, Measurable f → ∀ x,
      (Q ^ n).transitionOpENNReal (Q.transitionOpENNReal f) x =
        (Q ^ (n + 1)).transitionOpENNReal f x := by
    intro n f hf x
    have hp := Kernel.pow_add Q 1 n
    rw [show 1 + n = n + 1 by omega] at hp
    rw [hp, pow_one, Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
    change ∫⁻ y, (Q.transitionOpENNReal f) y ∂(Q ^ n) x =
      ∫⁻ y, f y ∂(Q ∘ₖ (Q ^ n)) x
    rw [Kernel.lintegral_comp Q (Q ^ n) x hf]
    rfl
  have hpow_add : ∀ (n : ℕ) {f g : S → ℝ≥0∞}, Measurable f → ∀ x,
      (Q ^ n).transitionOpENNReal (f + g) x =
        (Q ^ n).transitionOpENNReal f x + (Q ^ n).transitionOpENNReal g x := by
    intro n f g hf x
    rw [Kernel.transitionOpENNReal, Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
    exact lintegral_add_left hf g
  have hQ_one_eq : ∀ x, Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) x =
      ratePotential X P H H x := by
    intro x
    calc Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) x
        = ratePotential X P H (fun y => H y * 1) x := hQtrans _ measurable_const x
      _ = ratePotential X P H H x := by
          congr 1
          funext y
          rw [mul_one]
  have hbound_e : ∀ (ε : ℝ≥0), 0 < ε → ε ≤ 1 → ∀ x,
      ratePotential X P (fun y => (ε : ℝ≥0∞) * H y) H x ≤ C := by
    intro ε hεpos hεle x
    let Hε : S → ℝ≥0∞ := fun y => (ε : ℝ≥0∞) * H y
    have hHεmeas : Measurable Hε := measurable_const.mul hHmeas
    let v : S → ℝ≥0∞ := fun y => ratePotential X P Hε H y
    have hv_meas : Measurable v := measurable_ratePotential hX hHεmeas hHmeas
    have hHε_le_H : ∀ y, Hε y ≤ H y := by
      intro y
      dsimp [Hε]
      calc (ε : ℝ≥0∞) * H y ≤ 1 * H y := by
            gcongr
            exact_mod_cast hεle
        _ = H y := one_mul _
    have hv_le_inv : ∀ y, v y ≤ (ε : ℝ≥0∞)⁻¹ := by
      intro y
      have hself : ratePotential X P Hε Hε y ≤ 1 :=
        ratePotential_self_le_one hX hHεmeas y
      have hmul : (ε : ℝ≥0∞) * v y ≤ 1 := by
        calc (ε : ℝ≥0∞) * v y
            = ratePotential X P Hε (fun z => (ε : ℝ≥0∞) * H z) y :=
                (ratePotential_const_mul hX hHεmeas (ε : ℝ≥0∞) hHmeas y).symm
          _ = ratePotential X P Hε Hε y := rfl
          _ ≤ 1 := hself
      have hmul' : v y * (ε : ℝ≥0∞) ≤ 1 := by simpa [mul_comm] using hmul
      exact ENNReal.le_inv_iff_mul_le.mpr hmul'
    have hv_step : ∀ y, v y ≤ Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y +
        Q.transitionOpENNReal v y := by
      intro y
      -- the same resolvent estimate at `y`
      have hself : ratePotential X P Hε Hε y ≤ 1 :=
        ratePotential_self_le_one hX hHεmeas y
      have hmul : (ε : ℝ≥0∞) * v y ≤ 1 := by
        calc (ε : ℝ≥0∞) * v y
            = ratePotential X P Hε (fun z => (ε : ℝ≥0∞) * H z) y :=
                (ratePotential_const_mul hX hHεmeas (ε : ℝ≥0∞) hHmeas y).symm
          _ = ratePotential X P Hε Hε y := rfl
          _ ≤ 1 := hself
      have hv_y_inv : v y ≤ (ε : ℝ≥0∞)⁻¹ := by
        have hmul' : v y * (ε : ℝ≥0∞) ≤ 1 := by simpa [mul_comm] using hmul
        exact ENNReal.le_inv_iff_mul_le.mpr hmul'
      have hres_y := (ratePotential_eq_add_ratePotential (X := X)
        (𝓕 := Filtration.pathRightCont IsCadlag) (θ := CadlagPath.shift) (P := P)
        (f := H) (h := H) (k := Hε) hMarkov hX hHmeas hHmeas hHεmeas hHε_le_H hHbound y).1
      have hWle : ratePotential X P H (fun z => (H z - Hε z) * v z) y ≤
          Q.transitionOpENNReal v y := by
        calc ratePotential X P H (fun z => (H z - Hε z) * v z) y
            ≤ ratePotential X P H (fun z => H z * v z) y := by
                refine ratePotential_mono ?_ y
                intro z
                gcongr
                exact tsub_le_self
          _ = Q.transitionOpENNReal v y := (hQtrans v hv_meas y).symm
      calc v y = ratePotential X P H H y +
            ratePotential X P H (fun z => (H z - Hε z) * v z) y := hres_y
        _ ≤ Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y + Q.transitionOpENNReal v y := by
            rw [← hQ_one_eq y]
            exact add_le_add le_rfl hWle
    have hiter : ∀ n : ℕ, ∀ y,
        v y ≤ (∑ j ∈ Finset.range n,
          (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
          (Q ^ n).transitionOpENNReal v y := by
      intro n
      induction n with
      | zero =>
          intro y
          rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero]
          change v y ≤ (Kernel.id : Kernel S S).transitionOpENNReal v y
          rw [Kernel.transitionOpENNReal, Kernel.lintegral_id' hv_meas y]
      | succ n ih =>
          intro y
          have hmono : (Q ^ n).transitionOpENNReal v y ≤
              (Q ^ n).transitionOpENNReal (Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) +
                Q.transitionOpENNReal v) y := by
            rw [Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
            exact lintegral_mono fun z => hv_step z
          have hQ1m : Measurable (Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞))) := by
            simpa using hpow_apply_meas 1 (f := fun _ => (1 : ℝ≥0∞)) measurable_const
          calc v y ≤ (∑ j ∈ Finset.range n,
                (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
                (Q ^ n).transitionOpENNReal v y := ih y
            _ ≤ (∑ j ∈ Finset.range n,
                (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
                (Q ^ n).transitionOpENNReal (Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) +
                  Q.transitionOpENNReal v) y := add_le_add le_rfl hmono
            _ = (∑ j ∈ Finset.range n,
                (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
                ((Q ^ n).transitionOpENNReal (Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞))) y +
                  (Q ^ n).transitionOpENNReal (Q.transitionOpENNReal v) y) := by
                rw [hpow_add n (f := Q.transitionOpENNReal (fun _ => (1 : ℝ≥0∞)))
                  (g := Q.transitionOpENNReal v) hQ1m y]
            _ = (∑ j ∈ Finset.range n,
                (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
                ((Q ^ (n + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y +
                  (Q ^ (n + 1)).transitionOpENNReal v y) := by
                rw [hpow_comp_Q n measurable_const y, hpow_comp_Q n hv_meas y]
            _ = (∑ j ∈ Finset.range (n + 1),
                (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) y) +
                (Q ^ (n + 1)).transitionOpENNReal v y := by
                rw [Finset.sum_range_succ, add_assoc]
    have hfin_bound : ∀ n : ℕ,
        v x ≤ C + (ε : ℝ≥0∞)⁻¹ * R ^ n := by
      intro n
      have h1 := hiter (n + 1) x
      have hsum_bound : (∑ j ∈ Finset.range (n + 1),
          (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) x) ≤
          ∑ j ∈ Finset.range (n + 1), R ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Kernel.transitionOpENNReal, lintegral_one]
        exact (le_iSup (fun x : S => (Q ^ (j + 1)) x Set.univ) x).trans (hgeom j)
      have hsum_C : (∑ j ∈ Finset.range (n + 1), R ^ j) ≤ C := by
        calc (∑ j ∈ Finset.range (n + 1), R ^ j) ≤ ∑' j : ℕ, R ^ j :=
              ENNReal.sum_le_tsum _
          _ = C := ENNReal.tsum_geometric R
      have hQvb : (Q ^ (n + 1)).transitionOpENNReal v x ≤ (ε : ℝ≥0∞)⁻¹ * R ^ n := by
        calc (Q ^ (n + 1)).transitionOpENNReal v x
            ≤ (Q ^ (n + 1)).transitionOpENNReal (fun _ => (ε : ℝ≥0∞)⁻¹) x := by
                rw [Kernel.transitionOpENNReal, Kernel.transitionOpENNReal]
                exact lintegral_mono fun y => hv_le_inv y
          _ = (ε : ℝ≥0∞)⁻¹ * ((Q ^ (n + 1)) x Set.univ) := by
                rw [Kernel.transitionOpENNReal, lintegral_const]
          _ ≤ (ε : ℝ≥0∞)⁻¹ * R ^ n := by
                gcongr
                exact (le_iSup (fun x : S => (Q ^ (n + 1)) x Set.univ) x).trans (hgeom n)
      calc v x ≤ (∑ j ∈ Finset.range (n + 1),
            (Q ^ (j + 1)).transitionOpENNReal (fun _ => (1 : ℝ≥0∞)) x) +
            (Q ^ (n + 1)).transitionOpENNReal v x := h1
        _ ≤ (∑ j ∈ Finset.range (n + 1), R ^ j) + (ε : ℝ≥0∞)⁻¹ * R ^ n :=
            add_le_add hsum_bound hQvb
        _ ≤ C + (ε : ℝ≥0∞)⁻¹ * R ^ n := add_le_add hsum_C le_rfl
    have hpow0 : Tendsto (fun n : ℕ => R ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hR_lt_one
    have hconst_ne_top : (ε : ℝ≥0∞)⁻¹ ≠ ∞ := by
      refine ENNReal.inv_ne_top.mpr ?_
      exact_mod_cast hεpos.ne'
    have hmul0 : Tendsto (fun n : ℕ => (ε : ℝ≥0∞)⁻¹ * R ^ n) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hpow0 (a := (ε : ℝ≥0∞)⁻¹) (Or.inr hconst_ne_top)
      simpa using h
    have hlim : Tendsto (fun n : ℕ => C + (ε : ℝ≥0∞)⁻¹ * R ^ n) atTop (𝓝 C) := by
      have h := hmul0.const_add C
      simpa using h
    exact ge_of_tendsto' hlim hfin_bound
  have hU0_bound : ∀ x, ratePotential X P (fun _ => (0 : ℝ≥0∞)) H x ≤ C := by
    intro x
    rw [ratePotential_zero_eq_iSup_mul hX hHmeas hHle1 hHmeas x]
    refine iSup_le fun n => ?_
    have hεpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
    have hεle : (1 / ((n : ℝ≥0) + 1) : ℝ≥0) ≤ 1 := by
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 n)
    exact hbound_e _ hεpos hεle x
  refine fun K hK => ?_
  by_cases hKne : K.Nonempty
  · obtain ⟨x0, hx0K, hx0min⟩ := hK.exists_isMinOn hKne hhk.continuous_left.continuousOn
    let δ : ℝ≥0 := h x0
    have hδpos : 0 < δ := (hhk.left_mem x0).1
    have hδle : ∀ y ∈ K, δ ≤ h y := fun y hy => hx0min hy
    have hind_le : ∀ y, K.indicator (fun _ => (1 : ℝ≥0∞)) y ≤
        (δ : ℝ≥0∞)⁻¹ * H y := by
      intro y
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        have hge : (δ : ℝ≥0∞) ≤ H y := ENNReal.coe_le_coe.mpr (hδle y hy)
        calc (1 : ℝ≥0∞) = (δ : ℝ≥0∞)⁻¹ * (δ : ℝ≥0∞) := by
              rw [ENNReal.inv_mul_cancel]
              · exact_mod_cast hδpos.ne'
              · exact ENNReal.coe_ne_top
          _ ≤ (δ : ℝ≥0∞)⁻¹ * H y := mul_le_mul_right hge (δ : ℝ≥0∞)⁻¹
      · rw [Set.indicator_of_notMem hy]
        exact zero_le
    have hocc_bound : ∀ x : S,
        (∫⁻ ω, ∫⁻ t, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t)
          ∂lebesgueNNReal ∂P x) ≤ (δ : ℝ≥0∞)⁻¹ * C := by
      intro x
      calc (∫⁻ ω, ∫⁻ t, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t)
            ∂lebesgueNNReal ∂P x)
          = ratePotential X P (fun _ => (0 : ℝ≥0∞))
              (K.indicator (fun _ => (1 : ℝ≥0∞))) x :=
              (ratePotential_zero _ x).symm
        _ ≤ ratePotential X P (fun _ => (0 : ℝ≥0∞))
              (fun y => (δ : ℝ≥0∞)⁻¹ * H y) x :=
              ratePotential_mono hind_le x
        _ = (δ : ℝ≥0∞)⁻¹ * ratePotential X P (fun _ => (0 : ℝ≥0∞)) H x :=
              ratePotential_const_mul hX measurable_const (δ : ℝ≥0∞)⁻¹ hHmeas x
        _ ≤ (δ : ℝ≥0∞)⁻¹ * C := mul_le_mul_right (hU0_bound x) (δ : ℝ≥0∞)⁻¹
    have hCfin : (δ : ℝ≥0∞)⁻¹ * C < ∞ := by
      have hδinv : (δ : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (by exact_mod_cast hδpos.ne')
      have hCne : C ≠ ∞ := by
        refine ENNReal.inv_ne_top.mpr ?_
        have hpos : (0 : ℝ≥0∞) < 1 - R := tsub_pos_iff_lt.mpr hR_lt_one
        exact ne_of_gt hpos
      exact ENNReal.mul_lt_top hδinv.lt_top hCne.lt_top
    refine lt_of_le_of_lt (iSup_le hocc_bound) hCfin
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    subst K
    simp

/-- If `U_h h = 1` everywhere, then the rate potential kernel gives a Harris recurrent
process. -/
private lemma isHarrisRecurrent_of_forall_ratePotential_eq_one {S : Type*}
    [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    {ρ : Measure S} {h k : S → ℝ≥0} {Q : Kernel S S} (hS : Nonempty S)
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (hhk : IsPotentialMinorant P ρ h k)
    (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) => ω.1 t) P
      (fun y => (h y : ℝ≥0∞)) Q)
    (h1 : ∀ x, ratePotential (fun t (ω : CadlagPath S) => ω.1 t) P
      (fun y => (h y : ℝ≥0∞)) (fun y => (h y : ℝ≥0∞)) x = 1) :
    IsHarrisRecurrent κ P ρ := by
  classical
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  let H : S → ℝ≥0∞ := fun y => (h y : ℝ≥0∞)
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hPm : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hX : Measurable fun p : ℝ≥0 × CadlagPath S => X p.1 p.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hHmeas : Measurable H :=
    ENNReal.continuous_coe.measurable.comp hhk.continuous_left.measurable
  have hkmeas : Measurable fun y : S => (k y : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp hhk.continuous_right.measurable
  have hHle1 : ∀ y, H y ≤ 1 := fun y => ENNReal.coe_le_coe.mpr (hhk.left_mem y).2
  have hHbound : ∃ C : ℝ≥0, ∀ y, H y ≤ (C : ℝ≥0∞) := ⟨1, hHle1⟩
  have hQH : IsRatePotentialKernel X P H Q := hQ
  have hQtrans : ∀ (f : S → ℝ≥0∞), Measurable f → ∀ x,
      Q.transitionOpENNReal f x = ratePotential X P H (fun y => H y * f y) x :=
    fun f hf x => isRatePotentialKernel_transitionOpENNReal hX hHmeas hQH hf x
  have hQuniv : ∀ x, Q x Set.univ = 1 := by
    intro x
    rw [hQ x MeasurableSet.univ, Set.indicator_univ, h1 x]
  have hQmarkov : IsMarkovKernel Q := ⟨fun x => ⟨hQuniv x⟩⟩
  have hQpow_univ : ∀ (n : ℕ) (x : S), (Q ^ n) x Set.univ = 1 := by
    intro n
    induction n with
    | zero =>
        intro x
        rw [pow_zero]
        change (Kernel.id : Kernel S S) x Set.univ = 1
        rw [Kernel.id_apply]
        simp
    | succ n ih =>
        intro x
        have h := Kernel.pow_add_apply_eq_lintegral (κ := Q) 1 n x
          (s := Set.univ) MeasurableSet.univ
        rw [show 1 + n = n + 1 by omega] at h
        rw [h]
        simp [ih, hQuniv x]
  obtain ⟨ν, hνdist, hν_le_ρ, hρ_le_ν, hconv, -⟩ :=
    exists_isInvariantDistribution_of_isRatePotentialKernel hP hρ hhk hQH h1
  have hνprob : IsProbabilityMeasure ν := hνdist.isProbabilityMeasure
  refine ⟨hP, hρ, ?_⟩
  intro x B hB hρB
  let f : S → ℝ≥0∞ := B.indicator H
  have hfmeas : Measurable f := hHmeas.indicator hB
  have hf_le_H : ∀ y, f y ≤ H y := by
    intro y
    by_cases hy : y ∈ B
    · simp [f, hy]
    · simp [f, hy]
  have hf_le_one : ∀ y, f y ≤ (1 : ℝ≥0∞) := fun y => (hf_le_H y).trans (hHle1 y)
  let V : S → ℝ≥0∞ := fun y => ratePotential X P f f y
  have hVmeas : Measurable V := measurable_ratePotential hX hfmeas hfmeas
  have hVle_one : ∀ y, V y ≤ 1 := fun y =>
    ratePotential_self_le_one hX hfmeas y
  let g : S → ℝ≥0∞ := fun y => (1 : ℝ≥0∞) - V y
  have hgmeas : Measurable g := measurable_const.sub hVmeas
  have hgle_one : ∀ y, g y ≤ 1 := fun y => tsub_le_self
  have hVg : ∀ y, V y + g y = 1 := by
    intro y
    rw [add_comm]
    exact tsub_add_cancel_of_le (hVle_one y)
  have hVcont : Continuous V := by
    refine continuous_ratePotential hP hρ hfmeas ?_ hfmeas ?_ ?_
    · exact ⟨1, fun y => by simpa using hf_le_one y⟩
    · exact ⟨1, fun y => by simpa using hf_le_one y⟩
    · exact ⟨1, fun y => by simpa using hVle_one y⟩
  have hHfmeas : Measurable fun y : S => H y - f y := hHmeas.sub hfmeas
  let A : S → ℝ≥0∞ := fun y => ratePotential X P H f y
  let D : S → ℝ≥0∞ := fun y => ratePotential X P H (fun z => H z - f z) y
  let W : S → ℝ≥0∞ := fun y => ratePotential X P H (fun z => (H z - f z) * V z) y
  let E : S → ℝ≥0∞ := fun y => ratePotential X P H (fun z => (H z - f z) * g z) y
  have hfVmeas : Measurable fun z : S => (H z - f z) * V z := hHfmeas.mul hVmeas
  have hfgmeas : Measurable fun z : S => (H z - f z) * g z := hHfmeas.mul hgmeas
  have hAle_one : ∀ y, A y ≤ 1 := by
    intro y
    calc A y ≤ ratePotential X P H H y := ratePotential_mono hf_le_H y
      _ = 1 := h1 y
  have hD_le_one : ∀ y, D y ≤ 1 := by
    intro y
    calc D y ≤ ratePotential X P H H y := by
          refine ratePotential_mono ?_ y
          intro z
          exact tsub_le_self
      _ = 1 := h1 y
  have hresV : ∀ y, V y = A y + W y := by
    intro y
    exact (ratePotential_eq_add_ratePotential (X := X)
      (𝓕 := Filtration.pathRightCont IsCadlag) (θ := CadlagPath.shift) (P := P)
      (f := f) (h := H) (k := f) hMarkov hX hfmeas hHmeas hfmeas hf_le_H hHbound y).1
  have hAD : ∀ y, A y + D y = 1 := by
    intro y
    have hadd := ratePotential_add (X := X) (P := P) hX hHmeas hfmeas hHfmeas y
    have hsum : f + (fun z : S => H z - f z) = H := by
      funext z
      exact add_tsub_cancel_of_le (hf_le_H z)
    rw [hsum] at hadd
    rw [← hadd, h1 y]
  have hW_le_D : ∀ y, W y ≤ D y := by
    intro y
    refine ratePotential_mono ?_ y
    intro z
    calc (H z - f z) * V z ≤ (H z - f z) * 1 :=
          mul_le_mul_right (hVle_one z) (H z - f z)
      _ = H z - f z := mul_one _
  have hWg : ∀ y, W y + g y = D y := by
    intro y
    have hAle_ne : A y ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hAle_one y)
    have hsum : A y + (W y + g y) = A y + D y := by
      calc A y + (W y + g y) = (A y + W y) + g y := by rw [add_assoc]
        _ = V y + g y := by rw [← hresV y]
        _ = 1 := hVg y
        _ = A y + D y := (hAD y).symm
    exact (ENNReal.add_right_inj hAle_ne).mp hsum
  have hE_eq_g : ∀ y, g y = E y := by
    intro y
    have hfun : (fun z : S => (H z - f z) * V z) +
        (fun z : S => (H z - f z) * g z) = fun z : S => H z - f z := by
      funext z
      rw [Pi.add_apply]
      calc (H z - f z) * V z + (H z - f z) * g z
          = (H z - f z) * (V z + g z) := (mul_add _ _ _).symm
        _ = (H z - f z) * 1 := by rw [hVg z]
        _ = H z - f z := mul_one _
    have hadd := ratePotential_add (X := X) (P := P) hX hHmeas hfVmeas hfgmeas y
    rw [hfun] at hadd
    have hDWE : D y = W y + E y := by
      simpa [D, W, E] using hadd
    have hWleD := hW_le_D y
    have hDle1 := hD_le_one y
    have hWne : W y ≠ ∞ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top hDle1) hWleD
    have hsum : W y + g y = W y + E y := by
      calc W y + g y = D y := hWg y
        _ = W y + E y := hDWE
    exact (ENNReal.add_right_inj hWne).mp hsum
  have hg_step : ∀ y, g y ≤ Q.transitionOpENNReal g y := by
    intro y
    have hEW : E y ≤ ratePotential X P H (fun z => H z * g z) y := by
      refine ratePotential_mono ?_ y
      intro z
      exact mul_le_mul_left (tsub_le_self : H z - f z ≤ H z) (g z)
    calc g y = E y := hE_eq_g y
      _ ≤ ratePotential X P H (fun z => H z * g z) y := hEW
      _ = Q.transitionOpENNReal g y := (hQtrans g hgmeas y).symm
  have hgle_pow : ∀ (n : ℕ) (y : S),
      g y ≤ (Q ^ n).transitionOpENNReal g y :=
    fun n y => le_kernel_pow_transitionOpENNReal_of_le hgmeas hg_step n y
  let c : ℝ≥0∞ := ∫⁻ y, g y ∂ν
  have hconvQ : ∀ y : S,
      Tendsto (fun n : ℕ => ∫⁻ z, g z ∂((Q ^ n) y)) atTop (𝓝 c) := by
    intro y
    have hprobpow : ∀ n : ℕ, IsProbabilityMeasure ((Q ^ n) y) :=
      fun n => ⟨hQpow_univ n y⟩
    exact tendsto_lintegral_of_tendsto_etvDist (μ := fun n => (Q ^ n) y) (ν := ν)
      (g := g) hgle_one (hconv y)
  have hg_le_c : ∀ y, g y ≤ c := by
    intro y
    exact ge_of_tendsto' (hconvQ y) fun n => hgle_pow n y
  have hg_le_cD : ∀ y, g y ≤ c * D y := by
    intro y
    calc g y = E y := hE_eq_g y
      _ ≤ ratePotential X P H (fun z => c * (H z - f z)) y := by
          refine ratePotential_mono ?_ y
          intro z
          calc (H z - f z) * g z ≤ (H z - f z) * c :=
                mul_le_mul_right (hg_le_c z) (H z - f z)
            _ = c * (H z - f z) := mul_comm _ _
      _ = c * D y := ratePotential_const_mul hX hHmeas c hHfmeas y
  let q : ℝ≥0∞ := ∫⁻ y, (k y : ℝ≥0∞) * f y ∂ρ
  have hD_le_sub : ∀ y, D y ≤ 1 - q := by
    intro y
    have hminor := hhk.le_ratePotential f hfmeas y
    have hqA : q ≤ A y := by
      have hUH : ratePotential X P H H y = 1 := by simpa [H] using h1 y
      have h' : q * ratePotential X P H H y ≤ A y := by simpa [q, A] using hminor
      simpa [hUH] using h'
    have hqD : q + D y ≤ 1 := by
      calc q + D y ≤ A y + D y := add_le_add hqA le_rfl
        _ = 1 := hAD y
    have hqne : q ≠ ∞ :=
      ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hAle_one y)) hqA
    exact ENNReal.le_sub_of_add_le_left hqne hqD
  have hc_le : c ≤ c * (1 - q) := by
    calc c = ∫⁻ y, g y ∂ν := rfl
      _ ≤ ∫⁻ y, c * (1 - q) ∂ν := by
          refine lintegral_mono fun y => ?_
          exact (hg_le_cD y).trans (mul_le_mul_right (hD_le_sub y) c)
      _ = (c * (1 - q)) * ν Set.univ := lintegral_const _
      _ = c * (1 - q) := by rw [hνprob.measure_univ, mul_one]
  have hφmeas : Measurable fun y : S => (k y : ℝ≥0∞) * f y := hkmeas.mul hfmeas
  have hq_pos : 0 < q := by
    have hsupp : Function.support (fun y : S => (k y : ℝ≥0∞) * f y) = B := by
      ext y
      simp only [Function.mem_support]
      constructor
      · intro hne
        by_contra hy
        apply hne
        simp [f, hy]
      · intro hy
        have hfy : f y = H y := by simp [f, hy]
        rw [hfy]
        exact mul_ne_zero
          (ENNReal.coe_ne_zero.mpr (hhk.right_mem y).1.ne')
          (ENNReal.coe_ne_zero.mpr (hhk.left_mem y).1.ne')
    change 0 < ∫⁻ y, (k y : ℝ≥0∞) * f y ∂ρ
    rw [lintegral_pos_iff_support hφmeas, hsupp]
    exact pos_iff_ne_zero.mpr hρB
  have hc_eq_zero : c = 0 := by
    by_contra hcne
    have hc_le_one : c ≤ 1 := by
      calc c = ∫⁻ y, g y ∂ν := rfl
        _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν := lintegral_mono hgle_one
        _ = 1 := by rw [lintegral_one, hνprob.measure_univ]
    have hc_ne_top : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_le_one
    have hsub_lt : 1 - q < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hq_pos.ne'
    have hlt : c * (1 - q) < c := by
      have h := ENNReal.mul_lt_mul_right hcne hc_ne_top hsub_lt
      simpa using h
    exact (not_le_of_gt hlt) hc_le
  have hgν0 : g =ᵐ[ν] 0 := (lintegral_eq_zero_iff hgmeas).mp hc_eq_zero
  have hgρ0 : g =ᵐ[ρ] 0 := hρ_le_ν.ae_eq hgν0
  have hg0 : ∀ y, g y = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y0, hgy0⟩ := hnot
    have hVlt : V y0 < 1 := by
      have hgpos : 0 < g y0 := pos_iff_ne_zero.mpr hgy0
      exact tsub_pos_iff_lt.mp hgpos
    let U : Set S := V ⁻¹' Set.Iio (1 : ℝ≥0∞)
    have hUopen : IsOpen U := hVcont.isOpen_preimage (Set.Iio (1 : ℝ≥0∞)) isOpen_Iio
    have hy0U : y0 ∈ U := hVlt
    have hρopen : ρ.IsOpenPosMeasure :=
      isOpenPosMeasure_of_hasContinuousPositiveDensity hP.isFellerTransitionSemigroup hρ
    have hUne : 0 < ρ U :=
      pos_iff_ne_zero.mpr (hρopen.open_pos U hUopen ⟨y0, hy0U⟩)
    have hnull : ρ (Function.support g) = 0 := by
      exact (ae_iff.mp hgρ0)
    have hle_supp : ρ U ≤ ρ (Function.support g) := by
      refine measure_mono fun y hy => ?_
      have hVy : V y < 1 := hy
      exact ne_of_gt (tsub_pos_iff_lt.mpr hVy)
    rw [hnull] at hle_supp
    exact (not_lt_of_ge hle_supp) hUne
  have hV1 : ∀ y, V y = 1 := by
    intro y
    have h0 : (1 : ℝ≥0∞) - V y = 0 := hg0 y
    exact le_antisymm (hVle_one y) (tsub_eq_zero_iff_le.mp h0)
  have hPprobx : IsProbabilityMeasure (P x) := hPm.isProbabilityMeasure x
  let Φ : CadlagPath S → ℝ≥0∞ := fun ω =>
    (1 : ℝ≥0∞) - EReal.exp (-((∫⁻ t : ℝ≥0, f (ω.1 t) ∂lebesgueNNReal : ℝ≥0∞) : EReal))
  have hlin : ∫⁻ ω, Φ ω ∂P x = 1 := by
    have hself := ratePotential_self_eq_lintegral (X := X) (P := P) hX hfmeas
      (C := 1) (by simpa using hf_le_one) x
    calc ∫⁻ ω, Φ ω ∂P x = ratePotential X P f f x := hself.symm
      _ = 1 := hV1 x
  have hΦ_ae : Φ =ᵐ[P x] (fun _ => (1 : ℝ≥0∞)) := by
    refine (lintegral_eq_iff_ae_eq_of_ae_le ?_ measurable_const.aemeasurable ?_).mp ?_
    · rw [hlin]
      exact ENNReal.one_ne_top
    · exact Eventually.of_forall fun ω => tsub_le_self
    · rw [hlin, lintegral_one, hPprobx.measure_univ]
  have hAe_inf : ∀ᵐ ω ∂P x, ∫⁻ t : ℝ≥0, f (ω.1 t) ∂lebesgueNNReal = ∞ := by
    filter_upwards [hΦ_ae] with ω hω
    let Ainf : ℝ≥0∞ := ∫⁻ t : ℝ≥0, f (ω.1 t) ∂lebesgueNNReal
    have hy_zero : EReal.exp (-((Ainf : ℝ≥0∞) : EReal)) = 0 := by
      by_contra hy0
      have hlt : (1 : ℝ≥0∞) -
          EReal.exp (-((Ainf : ℝ≥0∞) : EReal)) < 1 :=
        ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hy0
      exact (ne_of_lt hlt) hω
    have hneg : -((Ainf : ℝ≥0∞) : EReal) = ⊥ := EReal.exp_eq_zero_iff.mp hy_zero
    by_contra hAne
    have hcoe_top : ((Ainf : ℝ≥0∞) : EReal) = ⊤ := EReal.neg_eq_bot_iff.mp hneg
    exact hAne (EReal.coe_ennreal_eq_top_iff.mp hcoe_top)
  have hf_le_ind : ∀ y, f y ≤ B.indicator (fun _ => (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ B
    · have hfy : f y = H y := by simp [f, hy]
      rw [hfy, Set.indicator_of_mem hy]
      exact hHle1 y
    · have hfy : f y = 0 := by simp [f, hy]
      rw [hfy, Set.indicator_of_notMem hy]
  filter_upwards [hAe_inf] with ω hω
  have hle : ∫⁻ t : ℝ≥0, f (ω.1 t) ∂lebesgueNNReal ≤
      ∫⁻ t : ℝ≥0, B.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal :=
    lintegral_mono fun t : ℝ≥0 => hf_le_ind (ω.1 t)
  rw [hω] at hle
  exact top_unique hle

/-- [kallenberg2021], Theorem 26.17: a regular Feller process is either Harris recurrent or
uniformly transient. If `S` is not empty, it is not both. -/
theorem isHarrisRecurrent_or_isUniformlyTransient {S : Type*}
    [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    {ρ : Measure S} (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) :
    (IsHarrisRecurrent κ P ρ ∨ IsUniformlyTransient P) ∧
      (Nonempty S → ¬ (IsHarrisRecurrent κ P ρ ∧ IsUniformlyTransient P)) := by
  classical
  by_cases hS : Nonempty S
  · obtain ⟨h, k, hhk⟩ := exists_isPotentialMinorant hP hρ
    let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
    let H : S → ℝ≥0∞ := fun y => (h y : ℝ≥0∞)
    have hX : Measurable fun p : ℝ≥0 × CadlagPath S => X p.1 p.2 :=
      measurable_eval_and_shift_cadlagPath.1
    have hHmeas : Measurable H :=
      ENNReal.continuous_coe.measurable.comp hhk.continuous_left.measurable
    have hPm : IsMarkovKernel P :=
      (isMarkovFamily_of_isConservativeFellerFamily hP).1.isMarkovKernel
    obtain ⟨⟨Q, hQ, -⟩, -⟩ :=
      existsUnique_isRatePotentialKernel (X := X) (P := P) (h := H) hX hHmeas
    refine ⟨?_, fun _ hboth => ?_⟩
    · by_cases h1 : ∀ x, ratePotential X P H H x = 1
      · exact Or.inl (isHarrisRecurrent_of_forall_ratePotential_eq_one hS hP hρ hhk hQ h1)
      · exact Or.inr (isUniformlyTransient_of_not_forall_ratePotential_eq_one hP hρ hhk hQ h1)
    · exact not_isHarrisRecurrent_and_isUniformlyTransient hS hboth.1 hboth.2
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
    have hHarr : IsHarrisRecurrent κ P ρ :=
      ⟨hP, hρ, fun x => (hEmpty.false x).elim⟩
    have hUnif : IsUniformlyTransient P := by
      intro K hK
      have hzero : (⨆ x : S, ∫⁻ ω : CadlagPath S,
          ∫⁻ t : ℝ≥0, K.indicator (fun _ => (1 : ℝ≥0∞)) (ω.1 t)
            ∂lebesgueNNReal ∂P x) = 0 := by
        simp
      rw [hzero]
      exact ENNReal.zero_lt_top
    exact ⟨Or.inl hHarr, fun hSne _ => (hS hSne).elim⟩

end Kallenberg.Internal.ErgodicTheory
