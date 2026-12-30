/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Gronwall's lemma

Used for the statements of `Kallenberg.StochasticEquations.StrongSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal isFiniteMeasureOnCompacts_lebesgueNNReal

/-- Variant of [kallenberg2021], Lemma 32.4 (Gronwall), on `[0, T]`: if `f` is continuous on
`[0, T]` and `f(t) ≤ a + b ∫_0^t f(s) ds` for `t ≤ T`, with `b ≥ 0`, then `f(t) ≤ a e^{b t}` for
`t ≤ T`. -/
theorem le_mul_exp_of_le_add_mul_integral_of_le {f : ℝ≥0 → ℝ} (T : ℝ≥0)
    (hf : ContinuousOn f (Set.Icc 0 T)) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ≥0, t ≤ T → f t ≤ a + b * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal)
    {t : ℝ≥0} (ht : t ≤ T) : f t ≤ a * Real.exp (b * t) := by
  let φ : ℝ → ℝ := fun s ↦ f s.toNNReal
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, φ s
  let H : ℝ → ℝ := fun r ↦ Real.exp (-b * r) * (a + b * G r)
  have hG_eq : ∀ r : ℝ, 0 ≤ r → G r = ∫ s in Set.Ioc 0 r.toNNReal, f s ∂lebesgueNNReal := by
    intro r hr
    have h1 := Kallenberg.Internal.BrownianCalculus.setIntegral_Ioc_lebesgueNNReal_eq
      (g := f) (a := (0 : ℝ≥0)) (b := r.toNNReal) zero_le
    simp only [G, φ, NNReal.coe_zero, Real.coe_toNNReal r hr] at h1 ⊢
    exact h1.symm
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (T : ℝ)) := by
    refine hf.comp continuous_real_toNNReal.continuousOn ?_
    intro r hr
    refine ⟨zero_le, ?_⟩
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
    exact hr.2
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) (T : ℝ)) := by
    have h_int : IntegrableOn φ (Set.uIcc (0 : ℝ) (T : ℝ)) volume := by
      rw [Set.uIcc_of_le (NNReal.coe_nonneg T)]
      exact hφ_cont.integrableOn_Icc
    have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := (T : ℝ)) (f := φ) h_int
    rwa [Set.uIcc_of_le (NNReal.coe_nonneg T)] at h2
  have hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) (T : ℝ)) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (continuousOn_const.mul hG_cont))
  have hH_deriv : ∀ x : ℝ, 0 < x → x < T →
      HasDerivAt H (b * Real.exp (-b * x) * (φ x - (a + b * G x))) x := by
    intro x hx0 hxT
    have hmem_nhds : Set.Icc (0 : ℝ) (T : ℝ) ∈ 𝓝 x :=
      Icc_mem_nhds hx0 hxT
    have hφ_at : ContinuousAt φ x := (hφ_cont.continuousAt hmem_nhds)
    have h_int_x : IntervalIntegrable φ volume 0 x :=
      (hφ_cont.mono (Set.Icc_subset_Icc_right hxT.le)).intervalIntegrable_of_Icc hx0.le
    have hφ_ssm : StronglyMeasurableAtFilter φ (𝓝 x) volume :=
      (hφ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx0, hxT⟩
    have hG_deriv : HasDerivAt G (φ x) x :=
      intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
        (f := φ) h_int_x hφ_ssm hφ_at
    have hExp_deriv : HasDerivAt (fun r : ℝ ↦ Real.exp (-b * r)) (Real.exp (-b * x) * (-b)) x := by
      have h1 : HasDerivAt (fun r : ℝ ↦ -b * r) (-b) x := by
        simpa using (hasDerivAt_id x).const_mul (-b)
      simpa using h1.exp
    have hA_deriv : HasDerivAt (fun r : ℝ ↦ a + b * G r) (b * φ x) x := by
      have h1 : HasDerivAt (fun r : ℝ ↦ b * G r) (b * φ x) x := hG_deriv.const_mul b
      simpa using h1.const_add a
    have hprod := hExp_deriv.mul hA_deriv
    refine hprod.congr_deriv ?_
    ring
  have hH_anti : AntitoneOn H (Set.Icc (0 : ℝ) (T : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x : ℝ ↦ b * Real.exp (-b * x) * (φ x - (a + b * G x)))
      (convex_Icc (0 : ℝ) (T : ℝ)) hH_cont ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hH_deriv x hx.1 hx.2).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxT' : x.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal x hx.1.le]
        exact hx.2.le
      have h1 : f x.toNNReal ≤ a + b * G x := by
        have h2 := h x.toNNReal hxT'
        rwa [← hG_eq x hx.1.le] at h2
      have hmin : φ x - (a + b * G x) ≤ 0 := sub_nonpos.mpr h1
      have hpos : 0 ≤ Real.exp (-b * x) := (Real.exp_pos _).le
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb hpos) hmin
  have hHle : H (t : ℝ) ≤ H 0 := by
    exact hH_anti ⟨le_rfl, NNReal.coe_nonneg T⟩ ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht⟩
      (NNReal.coe_nonneg t)
  have hH0 : H 0 = a := by
    simp [H, G]
  have hbound : a + b * G (t : ℝ) ≤ a * Real.exp (b * (t : ℝ)) := by
    rw [hH0] at hHle
    have h1 := mul_le_mul_of_nonneg_left hHle (Real.exp_pos (b * (t : ℝ))).le
    calc a + b * G (t : ℝ)
        = Real.exp (b * (t : ℝ)) * (Real.exp (-b * (t : ℝ)) * (a + b * G (t : ℝ))) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
      _ ≤ Real.exp (b * (t : ℝ)) * a := h1
      _ = a * Real.exp (b * (t : ℝ)) := by ring
  have hft : f t ≤ a + b * G (t : ℝ) := by
    have h2 := h t ht
    have hG_eq_t : G (t : ℝ) = ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal := by
      rw [hG_eq (t : ℝ) (NNReal.coe_nonneg t), Real.toNNReal_coe]
    rwa [← hG_eq_t] at h2
  exact hft.trans hbound

/-- [kallenberg2021], Lemma 32.4 (Gronwall): if `f` is continuous on `ℝ₊` and
`f(t) ≤ a + b ∫_0^t f(s) ds` for all `t`, with `b ≥ 0`, then `f(t) ≤ a e^{b t}` for all `t`. The
book also assumes `a ≥ 0`, which is not needed. -/
theorem le_mul_exp_of_le_add_mul_integral {f : ℝ≥0 → ℝ} (hf : Continuous f) {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ≥0, f t ≤ a + b * ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) (t : ℝ≥0) :
    f t ≤ a * Real.exp (b * t) :=
  le_mul_exp_of_le_add_mul_integral_of_le t hf.continuousOn hb (fun s _ ↦ h s) le_rfl

/-- Variant of [kallenberg2021], Lemma 32.4 (Gronwall), for monotone functions with values in
`[0, ∞]`: if `g` is monotone, `g T < ∞`, and `g t ≤ a + c ∫⁻_{(0, t]} g` for all `t ≤ T`, where `a`
and `c` are finite, then `g T ≤ a e^{c T}`. -/
theorem lintegral_gronwall {g : ℝ≥0 → ℝ≥0∞} (hg : Monotone g) {T : ℝ≥0} (hT : g T < ∞)
    {a c : ℝ≥0∞} (ha : a ≠ ∞) (hc : c ≠ ∞)
    (h : ∀ t : ℝ≥0, t ≤ T → g t ≤ a + c * ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) :
    g T ≤ a * ENNReal.ofReal (Real.exp (c.toReal * T)) := by
  let G : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal
  have hGT_lt : G T < ∞ := by
    calc G T ≤ ∫⁻ s in Set.Ioc 0 T, g T ∂lebesgueNNReal := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hg hs.2
      _ = g T * lebesgueNNReal (Set.Ioc 0 T) := setLIntegral_const _ _
      _ = g T * (T : ℝ≥0∞) := by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp
      _ < ∞ := ENNReal.mul_lt_top hT (by simp)
  have hG_lt_of_le : ∀ r : ℝ≥0, r ≤ T → G r < ∞ := fun r hr ↦
    lt_of_le_of_lt (lintegral_mono_set (Set.Ioc_subset_Ioc_right hr)) hGT_lt
  let F : ℝ≥0 → ℝ := fun t ↦ (G t).toReal
  have hG_add : ∀ {s t : ℝ≥0}, s ≤ t →
      G t = G s + ∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal := by
    intro s t hst
    have hset : Set.Ioc 0 t = Set.Ioc 0 s ∪ Set.Ioc s t := by
      rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst]
    have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s t) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
    simp only [G]
    rw [hset, lintegral_union measurableSet_Ioc hdisj]
  have hF_lip_aux : ∀ {s t : ℝ≥0}, s ∈ Set.Icc 0 T → t ∈ Set.Icc 0 T → s ≤ t →
      dist (F s) (F t) ≤ (g T).toReal * dist s t := by
    intro s t hs ht hst
    have hGs_lt : G s < ∞ := hG_lt_of_le s hs.2
    have hGt_lt : G t < ∞ := hG_lt_of_le t ht.2
    have hH_lt : (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal) < ∞ := by
      refine lt_of_le_of_lt (lintegral_mono_set ?_) hGt_lt
      intro r hr
      exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hr.1, hr.2⟩
    have hH_le : (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal) ≤ g T * ((t - s : ℝ≥0) : ℝ≥0∞) := by
      calc (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal)
          ≤ ∫⁻ r in Set.Ioc s t, g T ∂lebesgueNNReal := by
            refine setLIntegral_mono' measurableSet_Ioc fun r hr ↦ hg (hr.2.trans ht.2)
        _ = g T * lebesgueNNReal (Set.Ioc s t) := setLIntegral_const _ _
        _ = g T * ((t - s : ℝ≥0) : ℝ≥0∞) := by
          rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub]
    have hF_diff : F t - F s = (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal).toReal := by
      have h1 : F t = F s + (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal).toReal := by
        simp only [F]
        rw [hG_add hst, ENNReal.toReal_add (ne_of_lt hGs_lt) (ne_of_lt hH_lt)]
      rw [h1]
      ring
    have hH_toReal_le : (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal).toReal ≤
        (g T).toReal * ((t : ℝ) - (s : ℝ)) := by
      calc (∫⁻ r in Set.Ioc s t, g r ∂lebesgueNNReal).toReal
          ≤ (g T * ((t - s : ℝ≥0) : ℝ≥0∞)).toReal :=
            ENNReal.toReal_mono (ne_of_lt (ENNReal.mul_lt_top hT ENNReal.coe_lt_top)) hH_le
        _ = (g T).toReal * (((t - s : ℝ≥0) : ℝ≥0∞)).toReal := ENNReal.toReal_mul
        _ = (g T).toReal * ((t - s : ℝ≥0) : ℝ) := by rw [ENNReal.coe_toReal]
        _ = (g T).toReal * ((t : ℝ) - (s : ℝ)) := by rw [NNReal.coe_sub hst]
    have hnonneg : 0 ≤ F t - F s := by
      rw [hF_diff]
      exact ENNReal.toReal_nonneg
    have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    rw [Real.dist_eq, NNReal.dist_eq]
    have h1 : |F s - F t| = F t - F s := by
      rw [abs_of_nonpos]
      · ring
      · linarith
    have h2 : |(s : ℝ) - (t : ℝ)| = (t : ℝ) - (s : ℝ) := by
      rw [abs_of_nonpos]
      · ring
      · linarith
    rw [h1, h2, hF_diff]
    exact hH_toReal_le
  have hF_lip : LipschitzOnWith (g T).toNNReal F (Set.Icc 0 T) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rcases le_total s t with hst | hts
    · rw [ENNReal.coe_toNNReal_eq_toReal]
      exact hF_lip_aux hs ht hst
    · rw [dist_comm (F s) (F t), dist_comm s t, ENNReal.coe_toNNReal_eq_toReal]
      exact hF_lip_aux ht hs hts
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := hF_lip.continuousOn
  let u : ℝ≥0 → ℝ := fun t ↦ a.toReal + c.toReal * F t
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    continuousOn_const.add (continuousOn_const.mul hF_cont)
  have hu_nonneg : ∀ s : ℝ≥0, 0 ≤ u s := fun s ↦
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hF_le_int : ∀ t : ℝ≥0, t ≤ T →
      F t ≤ ∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal := by
    intro t ht
    have hu_int_compact : IntegrableOn u (Set.Icc 0 t) lebesgueNNReal :=
      (hu_cont.mono (Set.Icc_subset_Icc_right ht)).integrableOn_Icc
    have hu_int : IntegrableOn u (Set.Ioc 0 t) lebesgueNNReal :=
      hu_int_compact.mono_set Set.Ioc_subset_Icc_self
    have hofReal : ENNReal.ofReal (∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal) =
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (u s) ∂lebesgueNNReal :=
      ofReal_integral_eq_lintegral_ofReal hu_int (ae_of_all _ hu_nonneg)
    have hgs_le : ∀ s : ℝ≥0, s ∈ Set.Ioc 0 t → g s ≤ ENNReal.ofReal (u s) := by
      intro s hs
      have hsT : s ≤ T := hs.2.trans ht
      have hgs_lt : g s < ∞ := lt_of_le_of_lt (hg hsT) hT
      have hGs_lt : G s < ∞ := hG_lt_of_le s hsT
      have h1 : g s ≤ a + c * G s := h s hsT
      have hRHS_lt : a + c * G s < ∞ :=
        ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ha,
          ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hGs_lt⟩
      have h2 : (g s).toReal ≤ (a + c * G s).toReal :=
        ENNReal.toReal_mono (ne_of_lt hRHS_lt) h1
      have h3 : (a + c * G s).toReal = u s := by
        rw [ENNReal.toReal_add ha (ENNReal.mul_ne_top hc (ne_of_lt hGs_lt)),
          ENNReal.toReal_mul]
      have h2' : (g s).toReal ≤ u s := by rwa [h3] at h2
      rw [← ENNReal.ofReal_toReal (ne_of_lt hgs_lt)]
      exact ENNReal.ofReal_le_ofReal h2'
    have hI_le : G t ≤ ENNReal.ofReal (∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal) := by
      calc G t = ∫⁻ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := rfl
        _ ≤ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (u s) ∂lebesgueNNReal :=
            setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hgs_le s hs
        _ = ENNReal.ofReal (∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal) := hofReal.symm
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI_le
    rw [ENNReal.toReal_ofReal (integral_nonneg hu_nonneg)] at htoReal
    exact htoReal
  have hu_le : ∀ t : ℝ≥0, t ≤ T →
      u t ≤ a.toReal + c.toReal * ∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal := by
    intro t ht
    have hFt := hF_le_int t ht
    calc u t = a.toReal + c.toReal * F t := rfl
      _ ≤ a.toReal + c.toReal * ∫ s in Set.Ioc 0 t, u s ∂lebesgueNNReal :=
          add_le_add_right (mul_le_mul_of_nonneg_left hFt ENNReal.toReal_nonneg) _
  have hu_bound : u T ≤ a.toReal * Real.exp (c.toReal * T) :=
    le_mul_exp_of_le_add_mul_integral_of_le (f := u) T hu_cont ENNReal.toReal_nonneg hu_le le_rfl
  have hGT_ne : G T ≠ ∞ := ne_of_lt hGT_lt
  have hfin : (a + c * G T) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ha, ENNReal.mul_ne_top hc hGT_ne⟩
  have hle_real : (g T).toReal ≤ a.toReal * Real.exp (c.toReal * T) := by
    calc (g T).toReal ≤ (a + c * G T).toReal :=
          ENNReal.toReal_mono hfin (h T le_rfl)
      _ = a.toReal + (c * G T).toReal := by rw [ENNReal.toReal_add ha (ENNReal.mul_ne_top hc hGT_ne)]
      _ = a.toReal + c.toReal * F T := by rw [ENNReal.toReal_mul]
      _ = u T := rfl
      _ ≤ a.toReal * Real.exp (c.toReal * T) := hu_bound
  calc g T = ENNReal.ofReal (g T).toReal := (ENNReal.ofReal_toReal (ne_of_lt hT)).symm
    _ ≤ ENNReal.ofReal (a.toReal * Real.exp (c.toReal * T)) := ENNReal.ofReal_le_ofReal hle_real
    _ = ENNReal.ofReal a.toReal * ENNReal.ofReal (Real.exp (c.toReal * T)) :=
        ENNReal.ofReal_mul ENNReal.toReal_nonneg
    _ = a * ENNReal.ofReal (Real.exp (c.toReal * T)) := by rw [ENNReal.ofReal_toReal ha]

end Kallenberg.Internal.StochasticEquations
