/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.PointProcesses.ExpIntegralPointwise
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria
public import Mathlib.Probability.ConditionalExpectation

/-! # ExpIntegralODE

An ordinary differential equation for the exponential integral of an increasing process and the
conditional expectation identity for a compensated time random measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- Integration over `(s, t]` with respect to `lebesgueNNReal` is integration over the real
interval `(s, t]`. -/
private lemma integral_lebesgueNNReal_Ioc_real (g : ℝ → ℝ) (s t : ℝ≥0) :
    ∫ r in Set.Ioc s t, g r ∂lebesgueNNReal =
      ∫ x in Set.Ioc (s : ℝ) (t : ℝ), g x ∂volume := by
  have hfun : (fun r : ℝ≥0 => (Set.Ioc s t).indicator (fun r : ℝ≥0 => g r) r) =
      (fun x : ℝ => (Set.Ioc (s : ℝ) (t : ℝ)).indicator g x) ∘ ((↑) : ℝ≥0 → ℝ) := by
    funext r
    by_cases hr : r ∈ Set.Ioc s t
    · have hrR : (r : ℝ) ∈ Set.Ioc (s : ℝ) (t : ℝ) :=
        ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
      simp [Set.indicator_of_mem hr, Set.indicator_of_mem hrR]
    · have hrR : (r : ℝ) ∉ Set.Ioc (s : ℝ) (t : ℝ) := by
        intro hR
        exact hr ⟨by exact_mod_cast hR.1, by exact_mod_cast hR.2⟩
      simp [Set.indicator_of_notMem hr, Set.indicator_of_notMem hrR]
  rw [← integral_indicator measurableSet_Ioc, hfun]
  change ∫ r : Set.Ici (0 : ℝ),
      (Set.Ioc (s : ℝ) (t : ℝ)).indicator g (r : ℝ) ∂(volume.comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ici]
  have hsub : Set.Ioc (s : ℝ) (t : ℝ) ⊆ Set.Ici (0 : ℝ) := fun x hx =>
    Set.mem_Ici.mpr (le_trans (NNReal.coe_nonneg s) hx.1.le)
  have hind : (Set.Ici (0 : ℝ)).indicator
      ((Set.Ioc (s : ℝ) (t : ℝ)).indicator g) = (Set.Ioc (s : ℝ) (t : ℝ)).indicator g := by
    funext x
    by_cases hx : x ∈ Set.Ioc (s : ℝ) (t : ℝ)
    · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
    · simp [Set.indicator_of_notMem hx]
  rw [← integral_indicator measurableSet_Ici, hind, integral_indicator measurableSet_Ioc]

/-- The integral of an exponential over `(s, t]` with respect to `lebesgueNNReal`. -/
private lemma integral_exp_Ioc_lebesgueNNReal {lam : ℝ} (hlam : 0 < lam) (s t : ℝ≥0)
    (hst : s ≤ t) :
    ∫ r in Set.Ioc s t, Real.exp (-lam * r) ∂lebesgueNNReal =
      (Real.exp (-lam * (s : ℝ)) - Real.exp (-lam * (t : ℝ))) / lam := by
  rw [integral_lebesgueNNReal_Ioc_real (fun x : ℝ => Real.exp (-lam * x)) s t]
  rw [← intervalIntegral.integral_of_le (by exact_mod_cast hst)]
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-lam * y) / lam)
      (Real.exp (-lam * x)) x := by
    have h := ((Real.hasDerivAt_exp (-lam * x)).comp x ((hasDerivAt_id x).const_mul (-lam))).neg.div_const lam
    convert h using 1
    · ext y
      rfl
    · field_simp
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun x => (hderiv x).deriv)
    (fun x _ => (hderiv x).differentiableAt) (by fun_prop)]
  field_simp [hlam.ne']
  ring

/-- The real measure of `(u, v]` under `lebesgueNNReal`. -/
private lemma lebesgueNNReal_real_Ioc {u v : ℝ≥0} (huv : u ≤ v) :
    lebesgueNNReal.real (Set.Ioc u v) = (v : ℝ) - (u : ℝ) := by
  rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
    ENNReal.toReal_sub_of_le (by exact_mod_cast huv) ENNReal.coe_ne_top,
    ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- A bounded measurable function is integrable on a bounded interval with respect to
`lebesgueNNReal`. -/
private lemma integrableOn_lebesgueNNReal_Ioc_of_bound {F : ℝ≥0 → ℝ} (hFm : Measurable F)
    {C : ℝ} (hC : ∀ r : ℝ≥0, |F r| ≤ C) (s t : ℝ≥0) :
    IntegrableOn F (Set.Ioc s t) lebesgueNNReal := by
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc s t)) :=
    isFiniteMeasure_restrict.mpr (by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_ne_top)
  exact Integrable.of_bound hFm.aestronglyMeasurable C (Eventually.of_forall fun r => by
    simpa [Real.norm_eq_abs] using hC r)

/-- A function satisfying the integral equation with zero initial value and small interval length
vanishes on the interval. -/
private lemma eq_zero_on_Icc_of_integral_eq {H : ℝ≥0 → ℝ} {lam C : ℝ} (hlam : 0 < lam)
    (hH_eq : ∀ s t : ℝ≥0, s ≤ t → H t - H s = -lam * ∫ r in Set.Ioc s t, H r ∂lebesgueNNReal)
    (hC : ∀ r : ℝ≥0, |H r| ≤ C) {u v : ℝ≥0} (huv : u ≤ v) (hHu : H u = 0)
    (hsmall : lam * ((v : ℝ) - (u : ℝ)) < 1) :
    ∀ r : ℝ≥0, u ≤ r → r ≤ v → H r = 0 := by
  classical
  let S : Set ℝ := (fun r : ℝ≥0 => |H r|) '' Set.Icc u v
  have hS_ne : S.Nonempty := ⟨|H u|, u, ⟨le_rfl, huv⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨C, by rintro y ⟨r, hr, rfl⟩; exact hC r⟩
  let M : ℝ := sSup S
  have hM_ge (r : ℝ≥0) (hr : r ∈ Set.Icc u v) : |H r| ≤ M := le_csSup hS_bdd ⟨r, hr, rfl⟩
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM_ge u ⟨le_rfl, huv⟩)
  have hpoint (r : ℝ≥0) (hr : r ∈ Set.Icc u v) :
      |H r| ≤ lam * ((v : ℝ) - (u : ℝ)) * M := by
    have hur : u ≤ r := hr.1
    have hHr : H r = -lam * ∫ x in Set.Ioc u r, H x ∂lebesgueNNReal := by
      have h := hH_eq u r hur
      rw [hHu, sub_zero] at h
      exact h
    have hnorm : |∫ x in Set.Ioc u r, H x ∂lebesgueNNReal| ≤ M * ((r : ℝ) - (u : ℝ)) := by
      have hb := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal)
        (f := H) (C := M)
        (by
          show lebesgueNNReal (Set.Ioc u r) < ∞
          rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          exact ENNReal.coe_lt_top)
        (by
          intro x hx
          have hxIcc : x ∈ Set.Icc u v := ⟨hx.1.le, hx.2.trans hr.2⟩
          rw [Real.norm_eq_abs]
          exact hM_ge x hxIcc)
      rwa [lebesgueNNReal_real_Ioc hur, Real.norm_eq_abs] at hb
    calc |H r| = lam * |∫ x in Set.Ioc u r, H x ∂lebesgueNNReal| := by
          rw [hHr, abs_mul, abs_neg, abs_of_pos hlam]
      _ ≤ lam * (M * ((r : ℝ) - (u : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hnorm hlam.le
      _ ≤ lam * ((v : ℝ) - (u : ℝ)) * M := by
          have hru' : (r : ℝ) - (u : ℝ) ≤ (v : ℝ) - (u : ℝ) := by
            have hru : (r : ℝ) ≤ (v : ℝ) := by exact_mod_cast hr.2
            linarith
          have hlm : 0 ≤ lam * M := mul_nonneg hlam.le hM_nonneg
          calc lam * (M * ((r : ℝ) - (u : ℝ)))
              = (lam * M) * ((r : ℝ) - (u : ℝ)) := by ring
            _ ≤ (lam * M) * ((v : ℝ) - (u : ℝ)) := mul_le_mul_of_nonneg_left hru' hlm
            _ = lam * ((v : ℝ) - (u : ℝ)) * M := by ring
  have hM_le : M ≤ lam * ((v : ℝ) - (u : ℝ)) * M := by
    refine csSup_le hS_ne ?_
    rintro y ⟨r, hr, rfl⟩
    exact hpoint r hr
  have hM_zero : M = 0 := by
    have hcoef_nonneg : 0 ≤ lam * ((v : ℝ) - (u : ℝ)) :=
      mul_nonneg hlam.le (sub_nonneg.mpr (by exact_mod_cast huv))
    nlinarith [hM_le, hsmall, hM_nonneg, hcoef_nonneg]
  intro r hur hrv
  have hle : |H r| ≤ M := hM_ge r ⟨hur, hrv⟩
  have hz : |H r| = 0 := le_antisymm (by simpa [hM_zero] using hle) (abs_nonneg _)
  exact abs_eq_zero.mp hz

/-- A bounded solution of the integral equation is an exponential. -/
private lemma eq_exp_of_integral_sub {F : ℝ≥0 → ℝ} {lam C : ℝ} (hFm : Measurable F)
    (hlam : 0 ≤ lam) (hF_bdd : ∀ r : ℝ≥0, |F r| ≤ C)
    (hint : ∀ s t : ℝ≥0, s ≤ t →
      F t - F s = -lam * ∫ r in Set.Ioc s t, F r ∂lebesgueNNReal) :
    ∀ t : ℝ≥0, F t = F 0 * Real.exp (-lam * (t : ℝ)) := by
  by_cases hlam0 : lam = 0
  · intro t
    have h := hint 0 t (zero_le : (0 : ℝ≥0) ≤ t)
    rw [hlam0, neg_zero, zero_mul] at h
    have : F t = F 0 := by linarith
    rw [this, hlam0]
    simp
  · have hlampos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    let G : ℝ≥0 → ℝ := fun r => F 0 * Real.exp (-lam * (r : ℝ))
    have hGm : Measurable G :=
      measurable_const.mul (Real.measurable_exp.comp
        ((measurable_const.mul measurable_coe_nnreal_real)))
    have hG_bound : ∀ r : ℝ≥0, |G r| ≤ |F 0| := by
      intro r
      dsimp only [G]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-lam * (r : ℝ)) ≤ 1 := by
        exact Real.exp_le_one_iff.mpr (by
          have hrr : 0 ≤ (r : ℝ) := r.coe_nonneg
          nlinarith [hlam, hrr])
      have hF0 := abs_nonneg (F 0)
      nlinarith
    have hG_eq : ∀ s t : ℝ≥0, s ≤ t →
        G t - G s = -lam * ∫ r in Set.Ioc s t, G r ∂lebesgueNNReal := by
      intro s t hst
      have hGint : ∫ r in Set.Ioc s t, G r ∂lebesgueNNReal =
          F 0 * ((Real.exp (-lam * (s : ℝ)) - Real.exp (-lam * (t : ℝ))) / lam) := by
        dsimp only [G]
        rw [integral_const_mul, integral_exp_Ioc_lebesgueNNReal hlampos s t hst]
      rw [hGint]
      dsimp only [G]
      field_simp [hlampos.ne']
      ring
    let H : ℝ≥0 → ℝ := fun r => F r - G r
    have hHm : Measurable H := hFm.sub hGm
    have hH_bdd : ∀ r : ℝ≥0, |H r| ≤ C + |F 0| := by
      intro r
      dsimp only [H]
      calc |F r - G r| ≤ |F r| + |G r| := abs_sub _ _
        _ ≤ C + |F 0| := add_le_add (hF_bdd r) (hG_bound r)
    have hH0 : H 0 = 0 := by
      dsimp only [H, G]
      simp
    have hH_eq : ∀ s t : ℝ≥0, s ≤ t →
        H t - H s = -lam * ∫ r in Set.Ioc s t, H r ∂lebesgueNNReal := by
      intro s t hst
      have hFint := integrableOn_lebesgueNNReal_Ioc_of_bound hFm hF_bdd s t
      have hGint := integrableOn_lebesgueNNReal_Ioc_of_bound hGm hG_bound s t
      have hsub : ∫ r in Set.Ioc s t, H r ∂lebesgueNNReal =
          (∫ r in Set.Ioc s t, F r ∂lebesgueNNReal) -
            ∫ r in Set.Ioc s t, G r ∂lebesgueNNReal := by
        dsimp only [H]
        exact integral_sub hFint hGint
      rw [hsub]
      have h1 := hint s t hst
      have h2 := hG_eq s t hst
      dsimp only [H]
      linarith
    let δ : ℝ≥0 := Real.toNNReal (1 / (2 * lam))
    have hδR : (δ : ℝ) = 1 / (2 * lam) := by
      dsimp only [δ]
      rw [Real.coe_toNNReal _ (by positivity)]
    have hδpos : 0 < δ := by
      rw [← NNReal.coe_pos, hδR]
      positivity
    have hgood : ∀ n : ℕ, ∀ r : ℝ≥0, r ≤ (n : ℝ≥0) * δ → H r = 0 := by
      intro n
      induction n with
      | zero =>
          intro r hr
          have hr0 : r = 0 := le_antisymm (by simpa using hr) (zero_le : (0 : ℝ≥0) ≤ r)
          rw [hr0, hH0]
      | succ n ih =>
          intro r hr
          let u : ℝ≥0 := (n : ℝ≥0) * δ
          let v : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) * δ
          have huv : u ≤ v := by
            dsimp only [u, v]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
              (zero_le : (0 : ℝ≥0) ≤ δ)
          have hsmall : lam * ((v : ℝ) - (u : ℝ)) < 1 := by
            have hdiff : (v : ℝ) - (u : ℝ) = (δ : ℝ) := by
              dsimp only [u, v]
              push_cast
              ring
            rw [hdiff, hδR]
            field_simp [hlampos.ne']
            norm_num
          by_cases hru : r ≤ u
          · exact ih r hru
          · have hur : u ≤ r := le_of_not_ge hru
            have hrv : r ≤ v := by simpa [v] using hr
            exact eq_zero_on_Icc_of_integral_eq hlampos hH_eq hH_bdd huv (ih u le_rfl)
              hsmall r hur hrv
    intro t
    have hδposR : 0 < (δ : ℝ) := by exact_mod_cast hδpos
    obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) / (δ : ℝ))
    have ht_le : t ≤ (n : ℝ≥0) * δ := by
      rw [← NNReal.coe_le_coe]
      have hdiv : (t : ℝ) / (δ : ℝ) ≤ (n : ℝ) := hn
      have htR : (t : ℝ) ≤ (n : ℝ) * (δ : ℝ) := (div_le_iff₀ hδposR).mp hdiv
      simpa [NNReal.coe_mul, mul_comm] using htR
    have hHt : H t = 0 := hgood n t ht_le
    have : F t = G t := by
      dsimp only [H] at hHt
      linarith
    rw [this]

/-- An adapted process with right-continuous paths is jointly measurable. -/
private lemma measurable_uncurry_of_rightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable (X t))
    (hrc : ∀ ω, IsRightContinuous fun t => X t ω) :
    Measurable (Function.uncurry X) := by
  let c : ℕ → ℕ → ℝ≥0 := fun k n ↦ ((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)
  let a : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊((k : ℝ≥0) + 1) * s⌋₊
  have h1 (k : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ X (c k (a k p.1)) p.2 := by
    have h : Measurable fun q : ℕ × Ω ↦ X (c k q.1) q.2 :=
      measurable_from_prod_countable_right fun n ↦ hX (c k n)
    have h' : Measurable fun p : ℝ≥0 × Ω ↦ (a k p.1, p.2) :=
      ((Nat.measurable_floor.comp (measurable_id.const_mul _)).comp measurable_fst).prodMk
        measurable_snd
    simpa [Function.comp_def] using h.comp h'
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨s, ω⟩ := p
  change Tendsto (fun k ↦ X (c k (a k s)) ω) atTop (𝓝 (X s ω))
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    simp only [c, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
    rw [mul_comm s]
    exact_mod_cast (Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * s)).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    simp only [c, a]
    rw [div_le_iff₀ (by positivity)]
    calc
      (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) + 1 ≤ ((k : ℝ≥0) + 1) * s + 1 := by
        have hfloor : (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * s :=
          Nat.floor_le (by positivity)
        exact add_le_add hfloor le_rfl
      _ = (s + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        field_simp [hk]
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hrc ω s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- Translation invariance of the integral over `(s, s + ·]` with respect to `lebesgueNNReal`. -/
private lemma integral_lebesgueNNReal_Ioc_add {F : ℝ≥0 → ℝ} (s a b : ℝ≥0) (hab : a ≤ b) :
    ∫ r in Set.Ioc (s + a) (s + b), F r ∂lebesgueNNReal =
      ∫ r in Set.Ioc a b, F (s + r) ∂lebesgueNNReal := by
  have hleft : ∫ r in Set.Ioc (s + a) (s + b), F r ∂lebesgueNNReal =
      ∫ x in Set.Ioc ((s + a : ℝ≥0) : ℝ) ((s + b : ℝ≥0) : ℝ), F x.toNNReal ∂volume := by
    simpa [Real.toNNReal_coe] using
      integral_lebesgueNNReal_Ioc_real (fun x : ℝ => F x.toNNReal) (s + a) (s + b)
  have hright : ∫ r in Set.Ioc a b, F (s + r) ∂lebesgueNNReal =
      ∫ x in Set.Ioc (a : ℝ) (b : ℝ), F (s + x.toNNReal) ∂volume := by
    simpa [Real.toNNReal_coe] using
      integral_lebesgueNNReal_Ioc_real (fun x : ℝ => F (s + x.toNNReal)) a b
  rw [hleft, hright]
  have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hle' : ((s + a : ℝ≥0) : ℝ) ≤ ((s + b : ℝ≥0) : ℝ) := by
    exact_mod_cast add_le_add_right hab s
  rw [← intervalIntegral.integral_of_le hle', ← intervalIntegral.integral_of_le hle]
  have hshift := intervalIntegral.integral_comp_add_right (f := fun x : ℝ => F x.toNNReal)
    (a := (a : ℝ)) (b := (b : ℝ)) (d := (s : ℝ))
  have hcongr : ∫ x in (a : ℝ)..(b : ℝ), F (x + (s : ℝ)).toNNReal =
      ∫ x in (a : ℝ)..(b : ℝ), F ((s : ℝ≥0) + x.toNNReal) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle] at hx
    have hx0 : 0 ≤ x := le_trans (NNReal.coe_nonneg a) hx.1
    have hto : (x + (s : ℝ)).toNNReal = (s : ℝ≥0) + x.toNNReal := by
      rw [Real.toNNReal_add hx0 (NNReal.coe_nonneg s), Real.toNNReal_coe, add_comm]
    rw [hto]
  rw [← hcongr, hshift]
  have haeq : (a : ℝ) + (s : ℝ) = ((s + a : ℝ≥0) : ℝ) := by
    push_cast; ring
  have hbeq : (b : ℝ) + (s : ℝ) = ((s + b : ℝ≥0) : ℝ) := by
    push_cast; ring
  rw [haeq, hbeq]

/-- The exponential integral of the mass process solves an autonomous linear ODE on the half-line:
`E[e^{-u X_t}; A] = e^{-λ(t-s)} E[e^{-u X_s}; A]`, `λ = c (1 - e^{-u})`. -/
private lemma exp_integral_ode_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0)
    (u : ℝ) (hu : 0 < u) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, Real.exp (-u * massProcess η t ω) ∂P) =
      Real.exp (-((c : ℝ) * (1 - Real.exp (-u)) * ((t : ℝ) - (s : ℝ)))) *
        (∫ ω in A, Real.exp (-u * massProcess η s ω) ∂P) := by
  classical
  have : IsFiniteMeasure (P.restrict A) :=
    isFiniteMeasure_restrict.mpr (by exact measure_ne_top P A)
  have hA_amb : MeasurableSet A := (𝓕.le s) A hA
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let lam : ℝ := (c : ℝ) * (1 - Real.exp (-u))
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).1
  have hXmeas : ∀ r : ℝ≥0, Measurable (X r) := fun r =>
    (hXinc.adapted r).mono (𝓕.le r) le_rfl
  have hXuncurry : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_rightContinuous hXmeas hXinc.isRightContinuous
  let F : ℝ≥0 → ℝ := fun r => ∫ ω in A, Real.exp (-u * X r ω) ∂P
  have hFuncurry : StronglyMeasurable
      (Function.uncurry fun (r : ℝ≥0) (ω : Ω) => A.indicator
        (fun ω => Real.exp (-u * X r ω)) ω) := by
    have hprod : Measurable (fun p : ℝ≥0 × Ω => Real.exp (-u * X p.1 p.2)) :=
      Real.measurable_exp.comp ((measurable_const (a := -u)).mul hXuncurry)
    have hset : MeasurableSet (Set.univ ×ˢ A : Set (ℝ≥0 × Ω)) :=
      MeasurableSet.univ.prod hA_amb
    have hfun : Function.uncurry (fun (r : ℝ≥0) (ω : Ω) => A.indicator
        (fun ω => Real.exp (-u * X r ω)) ω) =
        (Set.univ ×ˢ A : Set (ℝ≥0 × Ω)).indicator
          (fun p : ℝ≥0 × Ω => Real.exp (-u * X p.1 p.2)) := by
      funext p
      rcases p with ⟨r, ω⟩
      change A.indicator (fun ω => Real.exp (-u * X r ω)) ω =
        (Set.univ ×ˢ A).indicator (fun p : ℝ≥0 × Ω =>
          Real.exp (-u * X p.1 p.2)) (r, ω)
      by_cases hω : ω ∈ A
      · have hmem : (r, ω) ∈ Set.univ ×ˢ A := ⟨trivial, hω⟩
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hmem]
      · have hmem : (r, ω) ∉ Set.univ ×ˢ A := fun h => hω h.2
        rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hmem]
    rw [hfun]
    exact (hprod.indicator hset).stronglyMeasurable
  have hFm : Measurable F := by
    have hstrong := hFuncurry.integral_prod_right (ν := P)
    have hFeq : F = fun r => ∫ ω, A.indicator (fun ω => Real.exp (-u * X r ω)) ω ∂P := by
      funext r
      dsimp only [F]
      rw [integral_indicator hA_amb]
    rw [hFeq]
    exact hstrong.measurable
  have hXnn : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ X r ω := fun r ω => by
    simp [X, massProcess]
  have hF_nonneg (r : ℝ≥0) : 0 ≤ F r :=
    integral_nonneg (fun ω => (Real.exp_pos _).le)
  have hF_bdd (r : ℝ≥0) : |F r| ≤ 1 := by
    rw [abs_of_nonneg (hF_nonneg r)]
    have hexp_le : ∀ ω, Real.exp (-u * X r ω) ≤ 1 := by
      intro ω
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hXnn r ω])
    have hexp_int : Integrable (fun ω => Real.exp (-u * X r ω)) (P.restrict A) := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (Real.measurable_exp.comp (measurable_const.mul (hXmeas r))).aestronglyMeasurable
      · filter_upwards [] with ω
        change |Real.exp (-u * X r ω)| ≤ 1
        rw [abs_of_pos (Real.exp_pos _)]
        exact hexp_le ω
    calc F r ≤ ∫ ω in A, (1 : ℝ) ∂P := by
          refine integral_mono hexp_int (integrable_const _) ?_
          intro ω
          exact hexp_le ω
      _ = P.real A := by
          simp [integral_const, measureReal_def]
      _ ≤ 1 := by
          rw [measureReal_def]
          have hleA : P A ≤ P Set.univ := measure_mono (Set.subset_univ A)
          calc (P A).toReal ≤ (P Set.univ).toReal := ENNReal.toReal_mono (by simp) hleA
            _ = 1 := by simp
  have hODE (r1 r2 : ℝ≥0) (hs1 : s ≤ r1) (h12 : r1 ≤ r2) :
      F r2 - F r1 = -lam * ∫ r in Set.Ioc r1 r2, F r ∂lebesgueNNReal := by
    have hA_r1 : MeasurableSet[𝓕 r1] A := (𝓕.mono hs1) A hA
    have heq := exp_integral_eq_of_isCompensator hright hcomplete hη hsimple hadapt c hcomp
      hnoatom u hu r1 r2 h12 A hA_r1
    have hFeq (r : ℝ≥0) : F r = ∫ ω in A, Real.exp (-u * X r ω) ∂P := rfl
    rw [hFeq r2, hFeq r1, heq]
    have hc_lam : (Real.exp (-u) - 1) * (c : ℝ) = -lam := by
      dsimp only [lam]
      ring
    rw [hc_lam]
  let Fsh : ℝ≥0 → ℝ := fun r => F (s + r)
  have hFshm : Measurable Fsh := hFm.comp (measurable_const.add measurable_id)
  have hFsh_bdd : ∀ r : ℝ≥0, |Fsh r| ≤ 1 := fun r => hF_bdd (s + r)
  have hFsh_eq : ∀ a b : ℝ≥0, a ≤ b →
      Fsh b - Fsh a = -lam * ∫ r in Set.Ioc a b, Fsh r ∂lebesgueNNReal := by
    intro a b hab
    have hs_a : s ≤ s + a := by
      simp
    have hs_ab : s + a ≤ s + b := add_le_add_right hab s
    have hode := hODE (s + a) (s + b) hs_a hs_ab
    dsimp only [Fsh]
    rw [hode, integral_lebesgueNNReal_Ioc_add s a b hab]
  have hlam_nonneg : 0 ≤ lam := by
    dsimp only [lam]
    refine mul_nonneg (NNReal.coe_nonneg c) (sub_nonneg.mpr ?_)
    exact Real.exp_le_one_iff.mpr (by nlinarith [hu.le])
  have hFsh_exp := eq_exp_of_integral_sub hFshm hlam_nonneg hFsh_bdd hFsh_eq
  have htt : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hts : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
  have hFt' : F t = Real.exp (-lam * ((t : ℝ) - (s : ℝ))) * F s := by
    have h := hFsh_exp (t - s)
    dsimp only [Fsh] at h
    rw [htt, show s + (0 : ℝ≥0) = s by simp, hts] at h
    rw [h, mul_comm]
  simpa [F, lam] using hFt'

/-- The conditional Laplace transform of an increment of the mass process, given the past, is
constant for a process with a linear compensator. -/
private lemma condExp_exp_sub_massProcess_eq_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0)
    (u : ℝ) (hu : 0 < u) (s t : ℝ≥0) (hst : s ≤ t) :
    P[fun ω => Real.exp (-u * (massProcess η t ω - massProcess η s ω)) | 𝓕 s]
      =ᵐ[P] fun _ => Real.exp (-((c : ℝ) * (1 - Real.exp (-u)) * ((t : ℝ) - (s : ℝ)))) := by
  classical
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let lam : ℝ := (c : ℝ) * (1 - Real.exp (-u))
  let K : ℝ := Real.exp (-lam * ((t : ℝ) - (s : ℝ)))
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).1
  have hXmeas : ∀ r : ℝ≥0, Measurable (X r) := fun r =>
    (hXinc.adapted r).mono (𝓕.le r) le_rfl
  have hXmeas_s : Measurable[𝓕 s] (X s) := hXinc.adapted s
  have hXnn : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ X r ω := fun r ω => by
    simp [X, massProcess]
  have hexp_le_one (r : ℝ≥0) : ∀ ω : Ω, Real.exp (-u * X r ω) ≤ 1 := fun ω =>
    Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hXnn r ω])
  have hlam_nonneg : 0 ≤ lam := by
    dsimp only [lam]
    exact mul_nonneg (NNReal.coe_nonneg c)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le])))
  have hK_le_one : K ≤ 1 := by
    dsimp only [K]
    refine Real.exp_le_one_iff.mpr ?_
    have hdiff : 0 ≤ (t : ℝ) - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hst)
    nlinarith [hlam_nonneg, hdiff]
  have hK_nonneg : 0 ≤ K := (Real.exp_pos _).le
  -- conditional expectation of e^{-u X_t}
  have hm : 𝓕 s ≤ m := 𝓕.le s
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have : SigmaFinite (P.trim hm) := IsFiniteMeasure.toSigmaFinite (P.trim hm)
  have hcondX : P[fun ω => Real.exp (-u * X t ω) | 𝓕 s] =ᵐ[P]
      fun ω => K * Real.exp (-u * X s ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m) hm
      ?_ ?_ ?_ ?_).symm
    · -- integrability of e^{-u X_t}
      refine Integrable.of_bound ?_ 1 ?_
      · exact (Real.measurable_exp.comp (measurable_const.mul (hXmeas t))).aestronglyMeasurable
      · filter_upwards [] with ω
        change |Real.exp (-u * X t ω)| ≤ 1
        rw [abs_of_pos (Real.exp_pos _)]
        exact hexp_le_one t ω
    · -- integrability on finite-measure sets of K * e^{-u X_s}
      intro B hB hBfin
      have : IsFiniteMeasure (P.restrict B) := isFiniteMeasure_restrict.mpr hBfin.ne
      refine IntegrableOn.of_bound hBfin ?_ 1 ?_
      · exact (measurable_const.mul
          (Real.measurable_exp.comp (measurable_const.mul (hXmeas s)))).aestronglyMeasurable
      · filter_upwards [] with ω
        change ‖K * Real.exp (-u * X s ω)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nonneg,
          abs_of_pos (Real.exp_pos _)]
        have hmul : K * Real.exp (-u * X s ω) ≤ 1 * 1 :=
          mul_le_mul hK_le_one (hexp_le_one s ω) (Real.exp_pos _).le zero_le_one
        simpa using hmul
    · -- equality of integrals on 𝓕_s-measurable finite-measure sets
      intro B hB hBfin
      have hode := exp_integral_ode_of_isCompensator hright hcomplete hη hsimple hadapt c hcomp
        hnoatom u hu s t hst B hB
      have hint_exp_s : Integrable (fun ω => Real.exp (-u * X s ω)) (P.restrict B) := by
        have : IsFiniteMeasure (P.restrict B) := isFiniteMeasure_restrict.mpr hBfin.ne
        refine Integrable.of_bound ?_ 1 ?_
        · exact (Real.measurable_exp.comp
            (measurable_const.mul (hXmeas s))).aestronglyMeasurable
        · filter_upwards [] with ω
          change |Real.exp (-u * X s ω)| ≤ 1
          rw [abs_of_pos (Real.exp_pos _)]
          exact hexp_le_one s ω
      rw [integral_const_mul]
      simpa [X, lam, K] using hode.symm
    · -- strong measurability with respect to the smaller σ-field
      have hg_meas_s : Measurable[𝓕 s] (fun ω => K * Real.exp (-u * X s ω)) :=
        measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hXmeas_s))
      exact hg_meas_s.stronglyMeasurable.aestronglyMeasurable
  -- pull out f₁ = e^{u X_s}
  let f1 : Ω → ℝ := fun ω => Real.exp (u * X s ω)
  let f2 : Ω → ℝ := fun ω => Real.exp (-u * X t ω)
  have hf1_strong : StronglyMeasurable[𝓕 s] f1 := by
    exact (Measurable.stronglyMeasurable
      (f := fun ω => Real.exp (u * X s ω))
      (Real.measurable_exp.comp (measurable_const.mul hXmeas_s)))
  have hf2_int : Integrable f2 P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact (Real.measurable_exp.comp (measurable_const.mul (hXmeas t))).aestronglyMeasurable
    · filter_upwards [] with ω
      change |Real.exp (-u * X t ω)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]
      exact hexp_le_one t ω
  have hXle : ∀ ω, X s ω ≤ X t ω := fun ω => hXinc.mono ω hst
  have hf1f2_int : Integrable (f1 * f2) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · exact ((Real.measurable_exp.comp (measurable_const.mul (hXmeas s))).mul
        (Real.measurable_exp.comp (measurable_const.mul (hXmeas t)))).aestronglyMeasurable
    · filter_upwards [] with ω
      dsimp only [f1, f2, Pi.mul_apply]
      rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hXle ω])
  have hpull := condExp_mul_of_stronglyMeasurable_left hf1_strong hf1f2_int hf2_int
  have hmul : (fun ω => f1 ω * (P[f2 | 𝓕 s]) ω) =ᵐ[P] fun _ => K := by
    filter_upwards [hcondX] with ω hω
    rw [hω]
    dsimp only [f1, f2, K]
    have hprod1 : Real.exp (u * X s ω) * Real.exp (-u * X s ω) = 1 := by
      rw [← Real.exp_add]
      have : u * X s ω + -u * X s ω = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (u * X s ω) * (Real.exp (-lam * ((t : ℝ) - (s : ℝ))) *
          Real.exp (-u * X s ω))
        = Real.exp (-lam * ((t : ℝ) - (s : ℝ))) *
            (Real.exp (u * X s ω) * Real.exp (-u * X s ω)) := by ring
      _ = Real.exp (-lam * ((t : ℝ) - (s : ℝ))) := by rw [hprod1, mul_one]
  have hcond_inc := hpull.trans hmul
  have hfun_eq : (f1 * f2) = fun ω => Real.exp (-u * (X t ω - X s ω)) := by
    funext ω
    dsimp only [f1, f2, Pi.mul_apply]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun_eq] at hcond_inc
  simpa [X, lam, K] using hcond_inc

/-- The conditional Laplace formula integrated over a past event. -/
lemma setIntegral_exp_sub_eq_of_isCompensator {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    (hright : 𝓕.IsRightContinuous) (hcomplete : 𝓕.IsCompleteFor P)
    {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    (hsimple : ∀ ω, (η ω).IsSimplePointMeasure)
    (hadapt : Adapted 𝓕 (massProcess η)) (c : ℝ≥0)
    (hcomp : IsCompensator 𝓕 P (massProcess η) (fun t (_ : Ω) => (c : ℝ) * (t : ℝ)))
    (hnoatom : ∀ r : ℝ≥0, ∀ᵐ ω ∂P, η ω {r} = 0)
    (u : ℝ) (hu : 0 < u) (s t : ℝ≥0) (hst : s ≤ t) (A : Set Ω)
    (hA : MeasurableSet[𝓕 s] A) :
    (∫ ω in A, Real.exp (-u * (massProcess η t ω - massProcess η s ω)) ∂P)
      = P.real A * Real.exp (-((c : ℝ) * (1 - Real.exp (-u)) * ((t : ℝ) - (s : ℝ)))) := by
  classical
  let X : ℝ≥0 → Ω → ℝ := massProcess η
  let K : ℝ := Real.exp (-((c : ℝ) * (1 - Real.exp (-u)) * ((t : ℝ) - (s : ℝ))))
  have hXinc : IsIncreasingProcess 𝓕 X :=
    (isTimeRandomMeasure_pathMeasure_and_massProcess.2 η hη hadapt).1
  have hXmeas : ∀ r : ℝ≥0, Measurable (X r) := fun r =>
    (hXinc.adapted r).mono (𝓕.le r) le_rfl
  have hXnn : ∀ (r : ℝ≥0) (ω : Ω), 0 ≤ X r ω := fun r ω => by simp [X, massProcess]
  have hXle : ∀ ω, X s ω ≤ X t ω := fun ω => hXinc.mono ω hst
  have hfinc_int : Integrable (fun ω => Real.exp (-u * (X t ω - X s ω))) P := by
    refine Integrable.of_bound ?_ 1 ?_
    · have hmeas : Measurable (fun ω => X t ω - X s ω) := (hXmeas t).sub (hXmeas s)
      exact (Real.measurable_exp.comp (measurable_const.mul hmeas)).aestronglyMeasurable
    · filter_upwards [] with ω
      change |Real.exp (-u * (X t ω - X s ω))| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hXle ω, hXnn t ω, hXnn s ω])
  have hcond := condExp_exp_sub_massProcess_eq_of_isCompensator hright hcomplete hη hsimple
    hadapt c hcomp hnoatom u hu s t hst
  have hm : 𝓕 s ≤ m := 𝓕.le s
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have : SigmaFinite (P.trim hm) := IsFiniteMeasure.toSigmaFinite (P.trim hm)
  have hA_amb : MeasurableSet A := (𝓕.le s) A hA
  calc ∫ ω in A, Real.exp (-u * (X t ω - X s ω)) ∂P
      = ∫ ω in A, (P[fun ω => Real.exp (-u * (X t ω - X s ω)) | 𝓕 s]) ω ∂P :=
        (setIntegral_condExp (E := ℝ) (μ := P) (m := 𝓕 s) (m₀ := m) hm hfinc_int hA).symm
    _ = ∫ ω in A, K ∂P := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hcond] with ω hω
        exact hω
    _ = P.real A * K := by
        rw [integral_const]
        simp [K, measureReal_def]
    _ = P.real A * Real.exp (-((c : ℝ) * (1 - Real.exp (-u)) * ((t : ℝ) - (s : ℝ)))) := rfl

/-! ### Criterion 2 and the exponential spacing criteria -/

end Kallenberg.Internal.PointProcesses
