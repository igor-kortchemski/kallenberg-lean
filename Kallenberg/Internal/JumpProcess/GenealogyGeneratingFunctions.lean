/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.GenealogyLaw
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Auxiliary results ([kallenberg2021], 13.16 (iii))

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-- The number of individuals of the tree `T` alive at time `t`. -/
noncomputable def treePop (T : Tree) (t : ℝ≥0) : ℕ :=
  (aliveAt (treeLife T) (treeSplit T) t).ncard

/-- The population at a fixed time is measurable for the product σ-field on trees. -/
lemma measurable_treePop (t : ℝ≥0) : Measurable fun T : Tree => treePop T t := by
  have hset : Measurable fun T : Tree => aliveAt (treeLife T) (treeSplit T) t := by
    rw [measurable_set_iff]
    intro u
    refine measurable_to_prop ?_
    rw [show (fun x : Tree => u ∈ aliveAt (treeLife x) (treeSplit x) t) ⁻¹' {True}
        = {T : Tree | u ∈ aliveAt (treeLife T) (treeSplit T) t} by ext T; simp]
    simp only [aliveAt, Set.mem_ofPred_eq]
    have hbirth : ∀ v : List Bool, Measurable fun T : Tree => birthTime (treeLife T) v := by
      intro v
      unfold birthTime
      exact Finset.measurable_sum (Finset.range v.length) fun k _ =>
        measurable_fst.comp (measurable_pi_apply (v.take k))
    have h1 : MeasurableSet {T : Tree | ∀ k < u.length, treeSplit T (u.take k) = true} := by
      rw [show {T : Tree | ∀ k < u.length, treeSplit T (u.take k) = true} =
          ⋂ k : ℕ, {T : Tree | k < u.length → treeSplit T (u.take k) = true} by
        ext T; simp]
      refine MeasurableSet.iInter fun k => ?_
      by_cases hk : k < u.length
      · simp only [hk, true_implies]
        have hfun : Measurable fun T : Tree => treeSplit T (u.take k) :=
          measurable_snd.comp (measurable_pi_apply (u.take k))
        exact hfun (measurableSet_singleton true)
      · simp only [hk, false_implies]
        exact MeasurableSet.univ
    have h2 : MeasurableSet {T : Tree | birthTime (treeLife T) u ≤ (t : ℝ)} :=
      measurableSet_le (hbirth u) measurable_const
    have h3 : MeasurableSet {T : Tree | (t : ℝ) < birthTime (treeLife T) u + treeLife T u} :=
      measurableSet_lt measurable_const
        ((hbirth u).add (measurable_fst.comp (measurable_pi_apply u)))
    exact h1.inter (h2.inter h3)
  exact measurable_ncard.comp hset

/-- The algebra of the ancestors (step 7). -/
lemma ancestor_pgf_algebra {h τ : ℝ≥0} (hh : h ≤ τ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let p : ℝ := (1 + (τ : ℝ) - h)⁻¹; let y := 1 - p + p * x; let a : ℝ := (1 + (τ : ℝ) - h) / (1 + τ)
    y ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - (1 - y) / (1 + h * (1 - y)) - (1 - (1 + (τ : ℝ))⁻¹)) * (1 + τ) = a * x / (1 - (1 - a) * x) := by
  intro p y a
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hh' : (h : ℝ) ≤ τ := by exact_mod_cast hh
  have hh0 : (0:ℝ) ≤ h := h.coe_nonneg
  have hApos : 0 < 1 + (τ : ℝ) - h := by linarith
  have h1 : 1 + (τ : ℝ) - h ≠ 0 := ne_of_gt hApos
  have hden : 1 + (τ : ℝ) ≠ 0 := by linarith
  have hD : 1 + (τ : ℝ) - h * x ≠ 0 := by nlinarith [hx.2]
  have hp0 : 0 < p := by dsimp [p]; exact inv_pos.mpr hApos
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [inv_le_one₀ hApos]; linarith
  constructor
  · constructor <;> dsimp [y] <;> nlinarith [hx.1, hx.2, hp0, hp1]
  · have hy : 1 - y = (1 - x) / (1 + (τ : ℝ) - h) := by
      dsimp [y, p]
      field_simp [h1]
      ring
    have hl : 1 - (1 - y) / (1 + h * (1 - y)) = 1 - (1 - x) / (1 + (τ:ℝ) - h*x) := by
      rw [hy]
      have hdeny' : 1 + (h:ℝ) * ((1 - x) / (1 + (τ:ℝ) - h))
          = (1 + (τ:ℝ) - h*x) / (1 + (τ:ℝ) - h) := by
        field_simp [h1]
        ring
      rw [hdeny']
      field_simp [h1, hD]
    have hr : 1 - (1 - (1 + (τ : ℝ) - h) / (1 + (τ : ℝ))) * x
        = (1 + (τ:ℝ) - h*x) / (1 + (τ:ℝ)) := by
      field_simp [hden]
      ring
    rw [hl]
    have hsub : 1 - (1 + (τ:ℝ))⁻¹ = (τ:ℝ)/(1+(τ:ℝ)) := by
      field_simp [hden]
      ring
    rw [hsub]
    rw [show a * x / (1 - (1 - a) * x) = ((1 + (τ:ℝ) - h) * x) / (1 + (τ:ℝ) - h*x) by
      dsimp [a]
      rw [hr]
      field_simp [hden, hD]]
    have hDx : 1 + (τ:ℝ) - x * h ≠ 0 := by nlinarith [hx.2]
    field_simp [h1, hden, hD, hDx]
    ring

/-- The time change (step 7). -/
lemma exp_neg_integral_inv {s s' t : ℝ≥0} (h : s ≤ s') (h' : s' ≤ t) :
    Real.exp (-(∫ r in (s : ℝ)..(s' : ℝ), (1 + (t : ℝ) - r)⁻¹)) = (1 + (t : ℝ) - s') / (1 + (t : ℝ) - s) := by
  have hs' : (s : ℝ) ≤ s' := by exact_mod_cast h
  have hs't : (s' : ℝ) ≤ t := by exact_mod_cast h'
  have hpos : ∀ r ∈ Set.Icc (s : ℝ) (s' : ℝ), 0 < 1 + (t : ℝ) - r := by
    intro r hr
    have := hr.2
    have ht : (0:ℝ) ≤ t := t.coe_nonneg
    linarith
  have hcont : ContinuousOn (fun r : ℝ => (1 + (t : ℝ) - r)⁻¹) (Set.uIcc (s:ℝ) (s':ℝ)) := by
    refine ContinuousOn.inv₀ ?_ (fun r hr => ne_of_gt (hpos r (by rwa [Set.uIcc_of_le hs'] at hr)))
    fun_prop
  have hint : IntervalIntegrable (fun r : ℝ => (1 + (t : ℝ) - r)⁻¹) volume (s : ℝ) (s' : ℝ) :=
    hcont.intervalIntegrable
  have hderiv : ∀ r ∈ Set.Ioo (s : ℝ) (s' : ℝ),
      HasDerivAt (fun r : ℝ => - Real.log (1 + (t : ℝ) - r)) (1 + (t : ℝ) - r)⁻¹ r := by
    intro r hr
    have hlin : HasDerivAt (fun r : ℝ => 1 + (t : ℝ) - r) (-1) r := by
      have := (hasDerivAt_id r).const_sub (1 + (t:ℝ))
      simpa using this
    have hposr : 0 < 1 + (t : ℝ) - r := hpos r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
    have hlog := hlin.log (ne_of_gt hposr)
    have := hlog.neg
    convert this using 1
    field_simp
  have hcontf : ContinuousOn (fun r : ℝ => - Real.log (1 + (t : ℝ) - r)) (Set.Icc (s:ℝ) (s':ℝ)) := by
    refine ContinuousOn.neg ?_
    refine ContinuousOn.log ?_ (fun r hr => ne_of_gt (hpos r hr))
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs' hcontf hderiv hint
  have hv1 : 0 < 1 + (t : ℝ) - s' := by linarith
  have hv0 : 0 < 1 + (t : ℝ) - s := by linarith
  rw [hftc]
  have hneg : -(-Real.log (1 + (t : ℝ) - s') - -Real.log (1 + (t : ℝ) - s))
      = Real.log (1 + (t : ℝ) - s') - Real.log (1 + (t : ℝ) - s) := by ring
  rw [hneg, Real.exp_sub, Real.exp_log hv1, Real.exp_log hv0]

private lemma integrable_real_pow_nat {ρ : Measure ℕ} [IsFiniteMeasure ρ] {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) : Integrable (fun n : ℕ => x ^ n) ρ := by
  refine Integrable.of_bound (measurable_of_countable (fun n : ℕ => x ^ n)).aestronglyMeasurable 1 ?_
  filter_upwards with n
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
  exact pow_le_one₀ hx.1 hx.2

private lemma integral_pow_eq_tsum {ρ : Measure ℕ} [IsFiniteMeasure ρ] {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∫ n, x ^ n ∂ρ = ∑' n, ρ.real {n} * x ^ n := by
  rw [integral_countable (integrable_real_pow_nat hx)]
  simp [smul_eq_mul]

/-- Two probability laws on `ℕ` with the same generating function on `[0, 1]` are equal. -/
lemma measure_nat_ext_of_pgf {ρ ρ' : Measure ℕ} [IsFiniteMeasure ρ] [IsFiniteMeasure ρ']
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ n, x ^ n ∂ρ = ∫ n, x ^ n ∂ρ') : ρ = ρ' := by
  set a : ℕ → ℝ := fun n => ρ.real {n} with ha
  set b : ℕ → ℝ := fun n => ρ'.real {n} with hb
  have hsum : ∀ x ∈ Set.Icc (0:ℝ) 1, ∑' n, a n * x ^ n = ∑' n, b n * x ^ n := by
    intro x hx
    have h1 := integral_pow_eq_tsum (ρ := ρ) hx
    have h2 := integral_pow_eq_tsum (ρ := ρ') hx
    rw [ha, hb]
    rw [← h1, ← h2]
    exact h x hx
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  let p' : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hpsum : p.sum = fun x => ∑' n, a n * x ^ n := by
    funext x
    rw [show p.sum = FormalMultilinearSeries.ofScalarsSum a from rfl,
      FormalMultilinearSeries.ofScalarsSum_eq_tsum a]
    simp [smul_eq_mul]
  have hp'sum : p'.sum = fun x => ∑' n, b n * x ^ n := by
    funext x
    rw [show p'.sum = FormalMultilinearSeries.ofScalarsSum b from rfl,
      FormalMultilinearSeries.ofScalarsSum_eq_tsum b]
    simp [smul_eq_mul]
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => measureReal_nonneg
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => measureReal_nonneg
  have hAle : ∀ n, a n ≤ ρ.real Set.univ := fun n =>
    measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hBle : ∀ n, b n ≤ ρ'.real Set.univ := fun n =>
    measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hp_rad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p (ρ.real Set.univ) (fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (ha_nonneg n)]
    simpa using hAle n
  have hp'_rad : ((1 : ℝ≥0) : ℝ≥0∞) ≤ p'.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p' (ρ'.real Set.univ) (fun n => ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (hb_nonneg n)]
    simpa using hBle n
  have hp_pos : 0 < p.radius := lt_of_lt_of_le zero_lt_one hp_rad
  have hp'_pos : 0 < p'.radius := lt_of_lt_of_le zero_lt_one hp'_rad
  have hp_an : AnalyticOnNhd ℝ p.sum (Metric.ball (0:ℝ) 1) := by
    have hball := (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd
    refine hball.mono ?_
    intro z hz
    have hz' : z ∈ Metric.eball (0:ℝ) ((1:ℝ≥0) : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      simpa using hz
    exact Metric.eball_subset_eball hp_rad hz'
  have hp'_an : AnalyticOnNhd ℝ p'.sum (Metric.ball (0:ℝ) 1) := by
    have hball := (p'.hasFPowerSeriesOnBall hp'_pos).analyticOnNhd
    refine hball.mono ?_
    intro z hz
    have hz' : z ∈ Metric.eball (0:ℝ) ((1:ℝ≥0) : ℝ≥0∞) := by
      rw [Metric.eball_coe]
      simpa using hz
    exact Metric.eball_subset_eball hp'_rad hz'
  have heqIoo : ∀ x ∈ Set.Ioo (0:ℝ) 1, p.sum x = p'.sum x := by
    intro x hx
    rw [hpsum, hp'sum]
    exact hsum x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℝ), p.sum z = p'.sum z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨V, hVopen, hV0, hVU⟩ := mem_nhdsWithin.1 hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVopen 0 hV0
    let z : ℝ := min (ε / 2) (1 / 2)
    have hzpos : 0 < z := lt_min (half_pos hε) (by norm_num)
    have hzlt : z < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hzε : z < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hzV : z ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hzpos]
      exact hzε
    have hzU : z ∈ U := hVU ⟨hzV, ne_of_gt hzpos⟩
    exact ⟨z, hzU, heqIoo z ⟨hzpos, hzlt⟩⟩
  have heqball : Set.EqOn p.sum p'.sum (Metric.ball (0:ℝ) 1) := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hp_an hp'_an ?_ ?_ hfreq
    · exact (convex_ball (0:ℝ) 1).isPreconnected
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      norm_num
  have heqev : p.sum =ᶠ[𝓝 (0:ℝ)] p'.sum := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with z hz
    exact heqball hz
  have hpeq : p = p' := by
    have ha1 : HasFPowerSeriesAt p.sum p 0 := (p.hasFPowerSeriesOnBall hp_pos).hasFPowerSeriesAt
    have ha2 : HasFPowerSeriesAt p'.sum p' 0 := (p'.hasFPowerSeriesOnBall hp'_pos).hasFPowerSeriesAt
    exact ha1.eq_formalMultilinearSeries_of_eventually ha2 heqev
  have hab : a = b := by
    have hiff := FormalMultilinearSeries.ofScalars_series_eq_iff (E := ℝ) (𝕜 := ℝ) a b
    exact hiff.mp hpeq
  refine Measure.ext_of_singleton (fun n => ?_)
  have hn : ρ.real {n} = ρ'.real {n} := by
    simpa [ha, hb] using congrFun hab n
  rw [measureReal_def] at hn
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ {n}) (measure_ne_top ρ' {n})).mp hn

private noncomputable def measurableEquivOptionArrowProd (α X : Type*) [MeasurableSpace X] :
    (Option α → X) ≃ᵐ X × (α → X) where
  toFun f := (f none, fun a => f (some a))
  invFun p := fun o => Option.rec p.1 p.2 o
  left_inv f := by funext o; cases o <;> rfl
  right_inv p := by rcases p with ⟨x, g⟩; rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ (measurable_pi_iff.2 fun a => ?_)
    · exact measurable_pi_apply none
    · exact measurable_pi_apply (some a)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun o => ?_
    cases o with
    | none => exact measurable_fst
    | some a => exact (measurable_pi_apply a).comp measurable_snd

private lemma infinitePi_option_map {α X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : Option α => μ)).map (measurableEquivOptionArrowProd α X) =
      μ.prod (Measure.infinitePi (fun _ : α => μ)) := by
  classical
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (measurableEquivOptionArrowProd α X).measurable (hA.prod hB)]
  have hpre : (measurableEquivOptionArrowProd α X) ⁻¹' (A ×ˢ B) =
      (fun f : Option α → X => f none) ⁻¹' A ∩
        (fun f : Option α → X => fun a => f (some a)) ⁻¹' B := by
    ext f
    simp [measurableEquivOptionArrowProd]
  rw [hpre]
  have hind : IndepFun (fun f : Option α → X => f none)
      (fun f : Option α → X => fun a => f (some a))
      (Measure.infinitePi (fun _ : Option α => μ)) := by
    have hcoord : iIndepFun (fun (o : Option α) (f : Option α → X) => f o)
        (Measure.infinitePi (fun _ : Option α => μ)) :=
      iIndepFun_infinitePi (P := fun _ : Option α => μ) (X := fun _ x => x) (fun _ => measurable_id)
    have hsep := hcoord.indepFun_set ({none} : Set (Option α))
      {o : Option α | o ≠ none} (by simp)
      (fun _ => measurable_pi_apply _)
    refine hsep.comp (φ := fun (g : ({none} : Set (Option α)) → X) => g ⟨none, by simp⟩)
      (ψ := fun (g : {o : Option α | o ≠ none} → X) (a : α) => g ⟨some a, by simp⟩) ?_ ?_
    · exact measurable_pi_apply _
    · exact measurable_pi_iff.2 fun a => measurable_pi_apply _
  rw [hind.measure_inter_preimage_eq_mul A B hA hB, Measure.prod_prod]
  congr 1
  · rw [← Measure.map_apply (measurable_pi_apply none) hA,
      Measure.infinitePi_map_eval (fun _ : Option α => μ) none]
  · rw [← Measure.map_apply (measurable_pi_iff.2 fun a => measurable_pi_apply (some a)) hB,
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option α => μ)
        (f := Option.some) (by intro a b h; exact Option.some.inj h)]

private noncomputable def measurableEquivBoolArrowProd (X : Type*) [MeasurableSpace X] :
    (Bool → X) ≃ᵐ X × X where
  toFun f := (f false, f true)
  invFun p := fun b => if b then p.2 else p.1
  left_inv f := by funext b; cases b <;> rfl
  right_inv p := by rcases p with ⟨x, y⟩; rfl
  measurable_toFun := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun b => ?_
    cases b
    · exact measurable_fst
    · exact measurable_snd

private lemma infinitePi_bool_map {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (Measure.infinitePi (fun _ : Bool => ν)).map (measurableEquivBoolArrowProd X) = ν.prod ν := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (measurableEquivBoolArrowProd X).measurable (hA.prod hB), Measure.prod_prod]
  have hpre : (measurableEquivBoolArrowProd X) ⁻¹' (A ×ˢ B) =
      Set.univ.pi (fun b : Bool => if b then B else A) := by
    ext f
    simp [measurableEquivBoolArrowProd]
  rw [hpre, Measure.infinitePi_eq_pi, Measure.pi_pi]
  simp [mul_comm]

private instance treePgf_treeLawProbability : IsProbabilityMeasure treeLaw := by
  unfold treeLaw
  infer_instance

private def listOptionEquiv : List Bool ≃ Option (Bool × List Bool) where
  toFun
    | [] => none
    | b :: w => some (b, w)
  invFun
    | none => []
    | some p => p.1 :: p.2
  left_inv l := by cases l <;> rfl
  right_inv o := by cases o with
    | none => rfl
    | some p => rcases p with ⟨b, w⟩; rfl

private noncomputable def treeToOptionEquiv :
    Tree ≃ᵐ (Option (Bool × List Bool) → (ℝ × Bool)) :=
  MeasurableEquiv.piCongrLeft (fun _ : Option (Bool × List Bool) => (ℝ × Bool)) listOptionEquiv

private lemma treeToOptionEquiv_apply (T : Tree) (o : Option (Bool × List Bool)) :
    treeToOptionEquiv T o = T (listOptionEquiv.symm o) := by
  rw [treeToOptionEquiv]
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (e := listOptionEquiv)
    (β := fun _ : Option (Bool × List Bool) => (ℝ × Bool)) T (listOptionEquiv.symm o)

private noncomputable def treeTailEquiv :
    ((Bool × List Bool) → (ℝ × Bool)) ≃ᵐ (Tree × Tree) :=
  (MeasurableEquiv.curry Bool (List Bool) (ℝ × Bool)).trans
    (measurableEquivBoolArrowProd Tree)

private noncomputable def treeDecompEquiv :
    Tree ≃ᵐ ((ℝ × Bool) × (Tree × Tree)) :=
  treeToOptionEquiv.trans
    ((measurableEquivOptionArrowProd (Bool × List Bool) (ℝ × Bool)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × Bool)) treeTailEquiv))

/-- Splitting a tree at its root: its root life and split, and its two subtrees. -/
private noncomputable def treeDecomp (T : Tree) : (ℝ × Bool) × (Tree × Tree) :=
  (T [], (subtree [false] T, subtree [true] T))

private lemma map_prodCongr_refl {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) [IsFiniteMeasure μ] (ν : Measure β) [IsFiniteMeasure ν] (e : β ≃ᵐ γ) :
    (μ.prod ν).map (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) e) = μ.prod (ν.map e) := by
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.map_apply (MeasurableEquiv.prodCongr _ _).measurable (hA.prod hB)]
  have hpre : (MeasurableEquiv.prodCongr (MeasurableEquiv.refl α) e) ⁻¹' (A ×ˢ B)
      = A ×ˢ (e ⁻¹' B) := by
    ext p; simp [MeasurableEquiv.prodCongr]
  rw [hpre, Measure.prod_prod, Measure.prod_prod]
  congr 1
  exact (MeasurableEquiv.map_apply e B).symm

private lemma map_treeTailEquiv :
    (Measure.infinitePi (fun _ : Bool × List Bool => pairLaw)).map treeTailEquiv =
      treeLaw.prod treeLaw := by
  have h1 : (Measure.infinitePi (fun _ : Bool × List Bool => pairLaw)).map
      (MeasurableEquiv.curry Bool (List Bool) (ℝ × Bool)) =
      Measure.infinitePi (fun _ : Bool => treeLaw) := by
    have := Measure.infinitePi_map_curry (fun (_ : Bool) (_ : List Bool) => pairLaw)
    simpa [treeLaw] using this
  have h2 : (Measure.infinitePi (fun _ : Bool => treeLaw)).map
      (measurableEquivBoolArrowProd Tree) = treeLaw.prod treeLaw :=
    infinitePi_bool_map treeLaw
  have ht : treeTailEquiv = (MeasurableEquiv.curry Bool (List Bool) (ℝ × Bool)).trans
      (measurableEquivBoolArrowProd Tree) := rfl
  rw [ht, MeasurableEquiv.coe_trans]
  rw [← MeasureTheory.Measure.map_map (μ := Measure.infinitePi
    (fun _ : Bool × List Bool => pairLaw))
    (measurableEquivBoolArrowProd Tree).measurable
    (MeasurableEquiv.curry Bool (List Bool) (ℝ × Bool)).measurable]
  rw [h1, h2]

private lemma treeLaw_map_treeDecomp_equiv :
    treeLaw.map treeDecompEquiv = pairLaw.prod (treeLaw.prod treeLaw) := by
  have h1 : treeLaw.map treeToOptionEquiv =
      Measure.infinitePi (fun _ : Option (Bool × List Bool) => pairLaw) := by
    have := Measure.infinitePi_map_piCongrLeft (fun _ : Option (Bool × List Bool) => pairLaw)
      listOptionEquiv
    simpa [treeLaw, treeToOptionEquiv] using this
  have h2 : (Measure.infinitePi (fun _ : Option (Bool × List Bool) => pairLaw)).map
      (measurableEquivOptionArrowProd (Bool × List Bool) (ℝ × Bool)) =
      pairLaw.prod (Measure.infinitePi (fun _ : Bool × List Bool => pairLaw)) :=
    infinitePi_option_map pairLaw
  have h3 : (pairLaw.prod (Measure.infinitePi (fun _ : Bool × List Bool => pairLaw))).map
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × Bool)) treeTailEquiv) =
      pairLaw.prod (treeLaw.prod treeLaw) := by
    rw [map_prodCongr_refl, map_treeTailEquiv]
  let eOpt := measurableEquivOptionArrowProd (Bool × List Bool) (ℝ × Bool)
  let eProd := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × Bool)) treeTailEquiv
  have hcomp : treeDecompEquiv = treeToOptionEquiv.trans (eOpt.trans eProd) := rfl
  rw [hcomp]
  have hstep1 : treeLaw.map (treeToOptionEquiv.trans (eOpt.trans eProd)) =
      (treeLaw.map treeToOptionEquiv).map (eOpt.trans eProd) :=
    (MeasureTheory.Measure.map_map (eOpt.trans eProd).measurable
      treeToOptionEquiv.measurable).symm
  rw [hstep1]
  have hstep2 : (treeLaw.map treeToOptionEquiv).map (eOpt.trans eProd) =
      ((treeLaw.map treeToOptionEquiv).map eOpt).map eProd :=
    (MeasureTheory.Measure.map_map eProd.measurable eOpt.measurable).symm
  rw [hstep2]
  change ((treeLaw.map treeToOptionEquiv).map
      (measurableEquivOptionArrowProd (Bool × List Bool) (ℝ × Bool))).map
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × Bool)) treeTailEquiv) = _
  rw [h1, h2, h3]

private lemma treeDecompEquiv_apply (T : Tree) :
    treeDecompEquiv T = treeDecomp T := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [treeDecompEquiv, treeDecomp, treeToOptionEquiv_apply, MeasurableEquiv.trans_apply,
      measurableEquivOptionArrowProd, MeasurableEquiv.prodCongr, listOptionEquiv]
  · funext w
    simp [treeDecompEquiv, treeDecomp, subtree, treeTailEquiv, treeToOptionEquiv_apply,
      MeasurableEquiv.trans_apply, measurableEquivOptionArrowProd, MeasurableEquiv.prodCongr,
      MeasurableEquiv.curry, measurableEquivBoolArrowProd, listOptionEquiv]
  · funext w
    simp [treeDecompEquiv, treeDecomp, subtree, treeTailEquiv, treeToOptionEquiv_apply,
      MeasurableEquiv.trans_apply, measurableEquivOptionArrowProd, MeasurableEquiv.prodCongr,
      MeasurableEquiv.curry, measurableEquivBoolArrowProd, listOptionEquiv]

private lemma treeLaw_map_treeDecomp :
    treeLaw.map treeDecomp = pairLaw.prod (treeLaw.prod treeLaw) := by
  rw [← treeLaw_map_treeDecomp_equiv]
  congr 1

private lemma treeLaw_ae_pos :
    ∀ᵐ T ∂treeLaw, ∀ u : List Bool, 0 < treeLife T u := by
  have hzero : ∀ u, treeLaw {T : Tree | treeLife T u ≤ 0} = 0 := by
    intro u
    have hmap : treeLaw.map (fun T : Tree => T u) = pairLaw := by
      simpa [treeLaw] using Measure.infinitePi_map_eval (fun _ : List Bool => pairLaw) u
    have hmeas : Measurable fun T : Tree => T u := measurable_pi_apply u
    have hset : {T : Tree | treeLife T u ≤ 0} =
        (fun T : Tree => T u) ⁻¹' (Set.Iic (0:ℝ) ×ˢ Set.univ) := by
      ext T; simp [treeLife, Set.mem_prod]
    rw [hset, ← Measure.map_apply hmeas (measurableSet_Iic.prod MeasurableSet.univ), hmap,
      pairLaw, Measure.prod_prod, expMeasure_two_Iic_zero, zero_mul]
  rw [ae_all_iff]
  intro u
  have h := measure_eq_zero_iff_ae_notMem.mp (hzero u)
  filter_upwards [h] with T hT
  exact lt_of_not_ge hT

private lemma aliveAt_cons_iff (T : Tree) (b : Bool) (w : List Bool) (t : ℝ≥0)
    (r : ℝ≥0) (hr : (r : ℝ) = treeLife T []) (htr : r ≤ t) (hd : treeSplit T [] = true) :
    (b :: w) ∈ aliveAt (treeLife T) (treeSplit T) t ↔
      w ∈ aliveAt (treeLife (subtree [b] T)) (treeSplit (subtree [b] T)) (t - r) := by
  have hcoe : ((t - r : ℝ≥0) : ℝ) = (t : ℝ) - treeLife T [] := by
    rw [NNReal.coe_sub htr, hr]
  have hfun : treeLife (subtree [b] T) = fun x => treeLife T (b :: x) := by
    funext x; simp [subtree, treeLife]
  have hbt : birthTime (treeLife T) (b :: w) =
      treeLife T [] + birthTime (treeLife (subtree [b] T)) w := by
    rw [hfun, birthTime_cons]
  have hlife : treeLife (subtree [b] T) w = treeLife T (b :: w) := by
    simp [subtree, treeLife]
  constructor
  · rintro ⟨hanc, hle, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have h := hanc (k + 1) (by simp [List.length_cons, hk])
      simpa [List.take_succ_cons, subtree, treeSplit] using h
    · rw [hcoe]; rw [hbt] at hle; linarith
    · rw [hcoe]
      rw [hbt, ← hlife] at hlt
      linarith
  · rintro ⟨hanc, hle, hlt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simpa using hd
      | succ k =>
        have hk' : k < w.length := by simpa using hk
        have h := hanc k hk'
        simpa [List.take_succ_cons, subtree, treeSplit] using h
    · rw [hbt]; rw [hcoe] at hle; linarith
    · rw [hbt, ← hlife]
      rw [hcoe] at hlt
      linarith

private lemma aliveAt_root_true (T : Tree) (b_pos : ∀ u, 0 < treeLife T u)
    {t : ℝ≥0} (hle : treeLife T [] ≤ (t : ℝ)) (htrue : treeSplit T [] = true) :
    aliveAt (treeLife T) (treeSplit T) t =
      (fun w => false :: w) ''
          aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T))
            (t - ⟨treeLife T [], le_of_lt (b_pos [])⟩) ∪
      (fun w => true :: w) ''
          aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T))
            (t - ⟨treeLife T [], le_of_lt (b_pos [])⟩) := by
  set r : ℝ≥0 := ⟨treeLife T [], le_of_lt (b_pos [])⟩ with hrdef
  have hr : (r : ℝ) = treeLife T [] := rfl
  have htr : r ≤ t := by
    rw [← NNReal.coe_le_coe, hr]; exact hle
  ext u
  constructor
  · intro hu
    cases u with
    | nil =>
      have := hu.2.2
      rw [birthTime_nil, zero_add] at this
      linarith
    | cons b w =>
      rcases b with _ | _
      · left
        refine ⟨w, ?_, rfl⟩
        exact (aliveAt_cons_iff T false w t r hr htr htrue).mp hu
      · right
        refine ⟨w, ?_, rfl⟩
        exact (aliveAt_cons_iff T true w t r hr htr htrue).mp hu
  · intro hu
    rcases hu with hu | hu
    · obtain ⟨w, hw, rfl⟩ := hu
      exact (aliveAt_cons_iff T false w t r hr htr htrue).mpr hw
    · obtain ⟨w, hw, rfl⟩ := hu
      exact (aliveAt_cons_iff T true w t r hr htr htrue).mpr hw

private lemma treePop_of_lt_root {T : Tree} (hpos : ∀ u, 0 < treeLife T u)
    {t : ℝ≥0} (hlt : (t : ℝ) < treeLife T []) :
    treePop T t = 1 := by
  have hset : aliveAt (treeLife T) (treeSplit T) t = {[]} := by
    ext u
    constructor
    · intro hu
      cases u with
      | nil => simp
      | cons b w =>
        exfalso
        have hbt : treeLife T [] ≤ birthTime (treeLife T) (b :: w) := by
          rw [birthTime_cons]
          have hsum : 0 ≤ birthTime (fun x => treeLife T (b :: x)) w := by
            unfold birthTime
            exact Finset.sum_nonneg fun j _ => le_of_lt (hpos _)
          linarith
        linarith [hu.2.1]
    · intro hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      refine ⟨fun k hk => by simp at hk, ?_, ?_⟩
      · simp [birthTime_nil]
      · simp only [birthTime_nil, zero_add]; exact hlt
  rw [treePop, hset, Set.ncard_singleton]

private lemma treePop_of_root_le_false {T : Tree} {t : ℝ≥0}
    (hle : treeLife T [] ≤ (t : ℝ)) (hfalse : treeSplit T [] = false) :
    treePop T t = 0 := by
  have hset : aliveAt (treeLife T) (treeSplit T) t = ∅ := by
    ext u
    constructor
    · intro hu
      cases u with
      | nil =>
        have := hu.2.2
        rw [birthTime_nil, zero_add] at this
        linarith
      | cons b w =>
        have h := hu.1 0 (Nat.zero_lt_succ w.length)
        simp [hfalse] at h
    · intro h; exact absurd h (by simp)
  rw [treePop, hset, Set.ncard_empty]

private lemma treePop_of_root_le_true {T : Tree} (hpos : ∀ u, 0 < treeLife T u)
    {t : ℝ≥0} (hle : treeLife T [] ≤ (t : ℝ)) (htrue : treeSplit T [] = true)
    (hfin0 : (aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T))
      (t - ⟨treeLife T [], le_of_lt (hpos [])⟩)).Finite)
    (hfin1 : (aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T))
      (t - ⟨treeLife T [], le_of_lt (hpos [])⟩)).Finite) :
    let r : ℝ≥0 := ⟨treeLife T [], le_of_lt (hpos [])⟩
    treePop T t = treePop (subtree [false] T) (t - r) +
      treePop (subtree [true] T) (t - r) := by
  intro r
  have hset := aliveAt_root_true T hpos hle htrue
  have hdisj : Disjoint ((fun w => false :: w) ''
        aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T)) (t - r))
      ((fun w => true :: w) ''
        aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T)) (t - r)) := by
    rw [Set.disjoint_left]
    rintro x ⟨w, _, rfl⟩ ⟨v, _, h⟩
    simp at h
  have hfinf : ((fun w => false :: w) ''
      aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T)) (t - r)).Finite :=
    hfin0.image _
  have hfint : ((fun w => true :: w) ''
      aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T)) (t - r)).Finite :=
    hfin1.image _
  rw [treePop, hset, Set.ncard_union_eq hdisj hfinf hfint,
    Set.ncard_image_of_injective _ (List.cons_injective (a := false)),
    Set.ncard_image_of_injective _ (List.cons_injective (a := true))]
  rfl

private lemma measurable_treePop_joint :
    Measurable fun p : Tree × ℝ≥0 => treePop p.1 p.2 := by
  have hset : Measurable fun p : Tree × ℝ≥0 => aliveAt (treeLife p.1) (treeSplit p.1) p.2 := by
    rw [measurable_set_iff]
    intro u
    refine measurable_to_prop ?_
    rw [show (fun x : Tree × ℝ≥0 => u ∈ aliveAt (treeLife x.1) (treeSplit x.1) x.2) ⁻¹' {True}
        = {p : Tree × ℝ≥0 | u ∈ aliveAt (treeLife p.1) (treeSplit p.1) p.2} by ext p; simp]
    simp only [aliveAt, Set.mem_ofPred_eq]
    have hbirth : ∀ v : List Bool, Measurable fun p : Tree × ℝ≥0 => birthTime (treeLife p.1) v := by
      intro v
      unfold birthTime
      exact Finset.measurable_sum (Finset.range v.length) fun k _ =>
        measurable_fst.comp ((measurable_pi_apply (v.take k)).comp measurable_fst)
    have htmeas : Measurable fun p : Tree × ℝ≥0 => (p.2 : ℝ) :=
      Measurable.coe_nnreal_real measurable_snd
    have h1 : MeasurableSet {p : Tree × ℝ≥0 | ∀ k < u.length, treeSplit p.1 (u.take k) = true} := by
      rw [show {p : Tree × ℝ≥0 | ∀ k < u.length, treeSplit p.1 (u.take k) = true} =
          ⋂ k : ℕ, {p : Tree × ℝ≥0 | k < u.length → treeSplit p.1 (u.take k) = true} by
        ext p; simp]
      refine MeasurableSet.iInter fun k => ?_
      by_cases hk : k < u.length
      · simp only [hk, true_implies]
        have hfun : Measurable fun p : Tree × ℝ≥0 => treeSplit p.1 (u.take k) :=
          measurable_snd.comp ((measurable_pi_apply (u.take k)).comp measurable_fst)
        exact hfun (measurableSet_singleton true)
      · simp only [hk, false_implies]
        exact MeasurableSet.univ
    have h2 : MeasurableSet {p : Tree × ℝ≥0 | birthTime (treeLife p.1) u ≤ (p.2 : ℝ)} :=
      measurableSet_le (hbirth u) htmeas
    have h3 : MeasurableSet {p : Tree × ℝ≥0 | (p.2 : ℝ) < birthTime (treeLife p.1) u + treeLife p.1 u} :=
      measurableSet_lt htmeas ((hbirth u).add (measurable_fst.comp ((measurable_pi_apply u).comp measurable_fst)))
    exact h1.inter (h2.inter h3)
  exact measurable_ncard.comp hset

private noncomputable def rootIntegrand (x : ℝ) (t : ℝ≥0)
    (q : (ℝ × Bool) × (Tree × Tree)) : ℝ :=
  if (t : ℝ) < q.1.1 then x
  else if q.1.2 = false then 1
  else
    x ^ (treePop q.2.1 (Real.toNNReal ((t : ℝ) - q.1.1)) +
         treePop q.2.2 (Real.toNNReal ((t : ℝ) - q.1.1)))

set_option maxHeartbeats 400000 in
-- This proof exceeds the default heartbeat limit.
private lemma measurable_rootIntegrand (x : ℝ) (t : ℝ≥0) :
    Measurable (rootIntegrand x t) := by
  unfold rootIntegrand
  have h1 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) => q.1.1 :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) => q.1.2 :=
    measurable_snd.comp measurable_fst
  have htime : Measurable fun q : (ℝ × Bool) × (Tree × Tree) =>
      (Real.toNNReal ((t : ℝ) - q.1.1) : ℝ≥0) :=
    (measurable_const.sub h1).real_toNNReal
  have hTree1 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hTree2 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) => q.2.2 :=
    measurable_snd.comp measurable_snd
  have hp1 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) =>
      treePop q.2.1 (Real.toNNReal ((t : ℝ) - q.1.1)) :=
    measurable_treePop_joint.comp (hTree1.prodMk htime)
  have hp2 : Measurable fun q : (ℝ × Bool) × (Tree × Tree) =>
      treePop q.2.2 (Real.toNNReal ((t : ℝ) - q.1.1)) :=
    measurable_treePop_joint.comp (hTree2.prodMk htime)
  have hpow : Measurable fun q : (ℝ × Bool) × (Tree × Tree) =>
      x ^ (treePop q.2.1 (Real.toNNReal ((t : ℝ) - q.1.1)) +
           treePop q.2.2 (Real.toNNReal ((t : ℝ) - q.1.1))) :=
    measurable_const.pow (hp1.add hp2)
  exact measurable_const.ite (measurableSet_lt measurable_const h1)
    (measurable_const.ite (h2 (measurableSet_singleton false)) hpow)

private lemma abs_rootIntegrand_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ≥0) (q : (ℝ × Bool) × (Tree × Tree)) :
    |rootIntegrand x t q| ≤ 1 := by
  unfold rootIntegrand
  split_ifs with hlt hfalse
  · rw [abs_of_nonneg hx.1]; exact hx.2
  · simp
  · rw [abs_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_one₀ hx.1 hx.2

private lemma rootIntegrand_treeDecomp {T : Tree}
    (hpos : ∀ u, 0 < treeLife T u)
    (hfin : ∀ s : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) s).Finite)
    (t : ℝ≥0) {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    rootIntegrand x t (treeDecomp T) = x ^ treePop T t := by
  have hp : (treeDecomp T).1.1 = treeLife T [] := rfl
  have hs : (treeDecomp T).1.2 = treeSplit T [] := rfl
  have hfst : (treeDecomp T).2.1 = subtree [false] T := rfl
  have hsnd : (treeDecomp T).2.2 = subtree [true] T := rfl
  by_cases hlt : (t : ℝ) < treeLife T []
  · rw [rootIntegrand, hp, ite_eq_left hlt, treePop_of_lt_root hpos hlt]
    simp
  · have hle : treeLife T [] ≤ (t : ℝ) := by linarith
    by_cases hb : treeSplit T [] = false
    · rw [rootIntegrand, hp, hs, ite_eq_right hlt, ite_eq_left hb, treePop_of_root_le_false hle hb]
      simp
    · have hbt : treeSplit T [] = true := by cases h : treeSplit T [] <;> simp_all
      set r : ℝ≥0 := ⟨treeLife T [], le_of_lt (hpos [])⟩ with hrdef
      have htr : r ≤ t := by
        rw [← NNReal.coe_le_coe]; exact hle
      have hcoe : Real.toNNReal ((t : ℝ) - treeLife T []) = t - r := by
        refine NNReal.eq ?_
        rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_sub htr]
        rfl
      have hsub0fin : (aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T)) (t - r)).Finite := by
        have hsubset : (fun w => false :: w) ''
            aliveAt (treeLife (subtree [false] T)) (treeSplit (subtree [false] T)) (t - r) ⊆
            aliveAt (treeLife T) (treeSplit T) t := by
          rintro u ⟨w, hw, rfl⟩
          exact (aliveAt_cons_iff T false w t r rfl htr hbt).mpr hw
        have himgfin := (hfin t).subset hsubset
        exact himgfin.of_finite_image (List.cons_injective (a := false)).injOn
      have hsub1fin : (aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T)) (t - r)).Finite := by
        have hsubset : (fun w => true :: w) ''
            aliveAt (treeLife (subtree [true] T)) (treeSplit (subtree [true] T)) (t - r) ⊆
            aliveAt (treeLife T) (treeSplit T) t := by
          rintro u ⟨w, hw, rfl⟩
          exact (aliveAt_cons_iff T true w t r rfl htr hbt).mpr hw
        have himgfin := (hfin t).subset hsubset
        exact himgfin.of_finite_image (List.cons_injective (a := true)).injOn
      have hpop0 := treePop_of_root_le_true (T := T) hpos hle hbt hsub0fin hsub1fin
      have hpop : treePop T t = treePop (subtree [false] T) (t - r) +
          treePop (subtree [true] T) (t - r) := by simpa [r] using hpop0
      rw [rootIntegrand, hp, hs, ite_eq_right hlt, ite_eq_right (by simp [hbt]), hfst, hsnd, hcoe, hpop]

private lemma integrable_of_abs_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    (h : ∀ x, |f x| ≤ 1) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using h x

private lemma abs_pow_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : |x ^ n| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hx.1 n)]
  exact pow_le_one₀ hx.1 hx.2

/-- The generating function of the population, for the tree law. -/
private noncomputable def treePgf (x : ℝ) (t : ℝ≥0) : ℝ :=
  ∫ T, x ^ treePop T t ∂treeLaw

private noncomputable def rootInner (x : ℝ) (t : ℝ≥0) (p : ℝ × Bool) : ℝ :=
  ∫ q : Tree × Tree, rootIntegrand x t (p, q) ∂(treeLaw.prod treeLaw)

private lemma rootInner_eq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) (p : ℝ × Bool) :
    rootInner x t p =
      if (t : ℝ) < p.1 then x else if p.2 = false then 1 else
        (treePgf x (Real.toNNReal ((t : ℝ) - p.1))) ^ 2 := by
  unfold rootInner
  by_cases hlt : (t : ℝ) < p.1
  · have hval : ∀ q : Tree × Tree, rootIntegrand x t (p, q) = x := fun q => by
      unfold rootIntegrand
      exact ite_eq_left hlt
    simp_rw [hval]
    rw [integral_const]
    rw [ite_eq_left hlt]
    simp [measureReal_def]
  · by_cases hb : p.2 = false
    · have hval : ∀ q : Tree × Tree, rootIntegrand x t (p, q) = 1 := fun q => by
        unfold rootIntegrand
        rw [ite_eq_right hlt, ite_eq_left hb]
      simp_rw [hval]
      rw [integral_const]
      rw [ite_eq_right hlt, ite_eq_left hb]
      simp [measureReal_def]
    · let s : ℝ≥0 := Real.toNNReal ((t : ℝ) - p.1)
      let f : Tree → ℝ := fun T => x ^ treePop T s
      have hfmeas : Measurable f := by
        exact measurable_const.pow (measurable_treePop s)
      have hfb : ∀ T, |f T| ≤ 1 := fun T => abs_pow_le_one hx _
      have hfint : Integrable f treeLaw := integrable_of_abs_le_one hfmeas hfb
      have hprod_int : Integrable (fun q : Tree × Tree => f q.1 * f q.2)
          (treeLaw.prod treeLaw) := by
        refine integrable_of_abs_le_one
          ((hfmeas.comp measurable_fst).mul (hfmeas.comp measurable_snd)) ?_
        intro q
        rw [abs_mul]
        calc |f q.1| * |f q.2| ≤ 1 * |f q.2| :=
              mul_le_mul_of_nonneg_right (hfb q.1) (abs_nonneg _)
          _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left (hfb q.2) zero_le_one
          _ = 1 := by ring
      have hval : ∀ q : Tree × Tree, rootIntegrand x t (p, q) = f q.1 * f q.2 := fun q => by
        unfold rootIntegrand
        rw [ite_eq_right hlt, ite_eq_right hb]
        dsimp [f, s]
        exact pow_add x _ _
      simp_rw [hval]
      rw [integral_prod _ hprod_int]
      have hinner : ∀ a : Tree, ∫ b : Tree, f a * f b ∂treeLaw = f a * ∫ b, f b ∂treeLaw :=
        fun a => integral_const_mul (f a) f
      simp_rw [hinner]
      rw [integral_mul_const (∫ b, f b ∂treeLaw) f]
      rw [ite_eq_right hlt, ite_eq_right hb]
      rw [show treePgf x s = ∫ b, f b ∂treeLaw from rfl, sq]

private lemma hpos_and {P : Measure Tree} (h1 : ∀ᵐ T ∂P, ∀ u : List Bool, 0 < treeLife T u)
    (h2 : ∀ᵐ T ∂P, ∀ s : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) s).Finite) :
    ∀ᵐ T ∂P, (∀ u : List Bool, 0 < treeLife T u) ∧
      ∀ s : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) s).Finite := by
  filter_upwards [h1, h2] with T hT1 hT2
  exact ⟨hT1, hT2⟩

private lemma integral_treePgf_eq_prod (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    treePgf x t = ∫ q : (ℝ × Bool) × (Tree × Tree), rootIntegrand x t q
      ∂(pairLaw.prod (treeLaw.prod treeLaw)) := by
  unfold treePgf
  have hae : ∀ᵐ T ∂treeLaw, (∀ u, 0 < treeLife T u) ∧
      ∀ s : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) s).Finite :=
    hpos_and treeLaw_ae_pos hfin
  have hcongr : (fun T => rootIntegrand x t (treeDecomp T)) =ᵐ[treeLaw]
      (fun T => x ^ treePop T t) := by
    filter_upwards [hae] with T hT
    exact rootIntegrand_treeDecomp hT.1 hT.2 t hx
  have hmeasDecomp : Measurable treeDecomp := by
    have heq : treeDecomp = treeDecompEquiv := by
      funext T; exact (treeDecompEquiv_apply T).symm
    rw [heq]
    exact treeDecompEquiv.measurable
  rw [← integral_congr_ae hcongr]
  rw [← integral_map hmeasDecomp.aemeasurable
    (measurable_rootIntegrand x t).aestronglyMeasurable]
  rw [treeLaw_map_treeDecomp]

private lemma integral_fairCoin (g : Bool → ℝ) :
    ∫ b, g b ∂fairCoin = (g true + g false) / 2 := by
  rw [integral_fintype Integrable.of_finite]
  simp [Measure.real, fairCoin]
  ring

private lemma treePgf_eq_exp_integral (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    treePgf x t =
      ∫ l, (if (t : ℝ) < l then x
        else (1 + (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2) / 2) ∂expMeasure 2 := by
  rw [integral_treePgf_eq_prod hfin t hx]
  have hInt : Integrable (rootIntegrand x t) (pairLaw.prod (treeLaw.prod treeLaw)) :=
    integrable_of_abs_le_one (measurable_rootIntegrand x t) (abs_rootIntegrand_le_one hx t)
  rw [integral_prod (rootIntegrand x t) hInt]
  change ∫ p : ℝ × Bool, rootInner x t p ∂pairLaw = _
  have hInnerInt : Integrable (rootInner x t) pairLaw := hInt.integral_prod_left
  rw [pairLaw]
  rw [integral_prod (rootInner x t) hInnerInt]
  have hinnerfair : ∀ l : ℝ, ∫ b : Bool, rootInner x t (l, b) ∂fairCoin =
      (rootInner x t (l, true) + rootInner x t (l, false)) / 2 :=
    fun l => integral_fairCoin (fun b => rootInner x t (l, b))
  simp_rw [hinnerfair]
  have hpoint : ∀ l : ℝ, (rootInner x t (l, true) + rootInner x t (l, false)) / 2 =
      if (t : ℝ) < l then x
        else (1 + (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2) / 2 := by
    intro l
    rw [rootInner_eq hx t (l, true), rootInner_eq hx t (l, false)]
    by_cases hlt : (t : ℝ) < l
    · simp [hlt]
    · simp [hlt]
      ring
  simp_rw [hpoint]

private lemma measurable_treePgf (x : ℝ) : Measurable (treePgf x) := by
  have hjoint : Measurable fun p : Tree × ℝ≥0 => x ^ treePop p.1 p.2 :=
    measurable_const.pow measurable_treePop_joint
  exact (hjoint.stronglyMeasurable.integral_prod_left' (μ := treeLaw)).measurable

private lemma treePgf_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (t : ℝ≥0) :
    treePgf x t ∈ Set.Icc (0 : ℝ) 1 := by
  have hfmeas : Measurable fun T : Tree => x ^ treePop T t :=
    measurable_const.pow (measurable_treePop t)
  have hfb : ∀ T, |x ^ treePop T t| ≤ 1 := fun T => abs_pow_le_one hx _
  have hint : Integrable (fun T : Tree => x ^ treePop T t) treeLaw :=
    integrable_of_abs_le_one hfmeas hfb
  have hconst : Integrable (fun _ : Tree => (1 : ℝ)) treeLaw := integrable_const 1
  constructor
  · unfold treePgf
    exact integral_nonneg fun T => pow_nonneg hx.1 _
  · unfold treePgf
    calc ∫ T, x ^ treePop T t ∂treeLaw ≤ ∫ _ : Tree, (1 : ℝ) ∂treeLaw := by
          refine integral_mono hint hconst fun T => ?_
          have := hfb T
          rw [abs_le] at this
          exact this.2
      _ = 1 := by simp [measureReal_def]

set_option maxHeartbeats 400000 in
-- This proof exceeds the default heartbeat limit.
private lemma expMeasure_Iic_integral {H : ℝ → ℝ} (_hHmeas : Measurable H)
    (_hHbounded : ∀ l, |H l| ≤ 1) (t : ℝ≥0) :
    ∫ l in Set.Iic (t : ℝ), H l ∂expMeasure 2 =
      ∫ r in (0 : ℝ)..(t : ℝ), Real.exp (-(2 * r)) * (2 * H r) := by
  let density : ℝ → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (if 0 ≤ y then 2 * Real.exp (-(2 * y)) else 0)
  have hpdf : Measurable density := by
    unfold density
    refine Measurable.ennreal_ofReal ?_
    exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
  have hae_top : ∀ᵐ y ∂volume, density y < ⊤ := by
    filter_upwards with y
    exact ENNReal.ofReal_lt_top
  have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
  have hsub : ∫ l in Set.Iic (t : ℝ), H l ∂expMeasure 2 =
      ∫ l in Set.Iic (t : ℝ), (density l).toReal * H l ∂volume := by
    rw [expMeasure_two_eq_withDensity,
      restrict_withDensity (μ := volume) measurableSet_Iic density]
    have hae_top' : ∀ᵐ y ∂(volume.restrict (Set.Iic (t : ℝ))), density y < ⊤ := by
      filter_upwards with y
      exact ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul
      (μ := volume.restrict (Set.Iic (t : ℝ))) hpdf hae_top']
    simp [smul_eq_mul]
  rw [hsub]
  have hcongr : ∫ l in Set.Iic (t : ℝ), (density l).toReal * H l ∂volume =
      ∫ l in Set.Icc (0 : ℝ) (t : ℝ), (density l).toReal * H l ∂volume := by
    have hind_eq : Set.EqOn (fun l => (density l).toReal * H l)
        ((Set.Icc (0 : ℝ) (t : ℝ)).indicator (fun l => (density l).toReal * H l))
        (Set.Iic (t : ℝ)) := by
      intro l hl
      by_cases hmem : l ∈ Set.Icc (0 : ℝ) (t : ℝ)
      · simp [hmem]
      · have hneg : l < 0 := by
          have hl' : l ≤ (t : ℝ) := hl
          by_contra h
          exact hmem ⟨le_of_not_gt h, hl'⟩
        have hd0 : (density l).toReal = 0 := by
          have : density l = 0 := by
            unfold density
            rw [ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ l)]
            simp
          rw [this]
          simp
        simp [hmem, hd0]
    rw [setIntegral_congr_fun measurableSet_Iic hind_eq]
    rw [setIntegral_indicator measurableSet_Icc]
    have hset : Set.Iic (t : ℝ) ∩ Set.Icc (0 : ℝ) (t : ℝ) = Set.Icc (0 : ℝ) (t : ℝ) := by
      ext l
      simp
    rw [hset]
  rw [hcongr]
  have hdensity_toReal : Set.EqOn (fun l => (density l).toReal * H l)
      (fun l => (2 * Real.exp (-(2 * l))) * H l) (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro l hl
    dsimp only
    have hd : (density l).toReal = 2 * Real.exp (-(2 * l)) := by
      unfold density
      rw [ite_eq_left hl.1, ENNReal.toReal_ofReal (by positivity)]
    rw [hd]
  rw [setIntegral_congr_fun measurableSet_Icc hdensity_toReal]
  have hring : Set.EqOn (fun l => (2 * Real.exp (-(2 * l))) * H l)
      (fun l => Real.exp (-(2 * l)) * (2 * H l)) (Set.Icc (0 : ℝ) (t : ℝ)) := by
    intro l _; ring
  rw [setIntegral_congr_fun measurableSet_Icc hring]
  rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  rw [← intervalIntegral.integral_of_le ht0]

private lemma treePgf_integral_eq (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    treePgf x t = x * Real.exp (-(2 * (t : ℝ))) +
      ∫ r in (0 : ℝ)..(t : ℝ),
        Real.exp (-(2 * r)) * (1 + (treePgf x (Real.toNNReal ((t : ℝ) - r))) ^ 2) := by
  rw [treePgf_eq_exp_integral hfin t hx]
  let H : ℝ → ℝ := fun l => (1 + (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2) / 2
  let h : ℝ → ℝ := fun l => if (t : ℝ) < l then x else H l
  have hFmeas : Measurable fun l : ℝ => treePgf x (Real.toNNReal ((t : ℝ) - l)) :=
    (measurable_treePgf x).comp ((measurable_const.sub measurable_id).real_toNNReal)
  have hHmeas : Measurable H := by
    have hF2 : Measurable fun l : ℝ => (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2 :=
      hFmeas.pow_const 2
    dsimp [H]
    exact (measurable_const.add hF2).div_const 2
  have hHbounded : ∀ l, |H l| ≤ 1 := by
    intro l
    have hF := treePgf_mem_Icc hx (Real.toNNReal ((t : ℝ) - l))
    have hsq0 : 0 ≤ (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2 := sq_nonneg _
    have hsq1 : (treePgf x (Real.toNNReal ((t : ℝ) - l))) ^ 2 ≤ 1 := by nlinarith [hF.1, hF.2]
    rw [abs_le]
    constructor <;> dsimp [H] <;> linarith
  have hhmeas : Measurable h := by
    dsimp [h]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const hHmeas
  have hhbounded : ∀ l, |h l| ≤ 1 := by
    intro l
    dsimp [h]
    by_cases hlt : (t : ℝ) < l
    · rw [ite_eq_left hlt, abs_of_nonneg hx.1]; exact hx.2
    · rw [ite_eq_right hlt]; exact hHbounded l
  have hint : Integrable h (expMeasure 2) := integrable_of_abs_le_one hhmeas hhbounded
  have hsplit := integral_add_compl (μ := expMeasure 2) (f := h)
    (s := Set.Iic (t : ℝ)) measurableSet_Iic hint
  rw [← hsplit]
  have hcompl : ∫ l in (Set.Iic (t : ℝ))ᶜ, h l ∂expMeasure 2 = x * Real.exp (-(2 * (t : ℝ))) := by
    rw [show (Set.Iic (t : ℝ))ᶜ = Set.Ioi (t : ℝ) by ext; simp]
    have hcongr : Set.EqOn h (fun _ => x) (Set.Ioi (t : ℝ)) := by
      intro l hl
      dsimp [h]
      exact ite_eq_left hl
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_const]
    have hrealIoi : (expMeasure 2).real (Set.Ioi (t : ℝ)) = Real.exp (-(2 * (t : ℝ))) := by
      rw [measureReal_def, expMeasure_two_Ioi (t : ℝ) t.coe_nonneg,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      congr 1
      ring
    rw [hrealIoi, smul_eq_mul, mul_comm]
  have hIic : ∫ l in Set.Iic (t : ℝ), h l ∂expMeasure 2 = ∫ l in Set.Iic (t : ℝ), H l ∂expMeasure 2 := by
    refine setIntegral_congr_fun measurableSet_Iic fun l hl => ?_
    dsimp [h]
    exact ite_eq_right (not_lt_of_ge hl)
  rw [hcompl, hIic]
  have hIic2 := expMeasure_Iic_integral hHmeas hHbounded t
  rw [hIic2]
  have h2H : ∀ r : ℝ, 2 * H r = 1 + (treePgf x (Real.toNNReal ((t : ℝ) - r))) ^ 2 := by
    intro r; dsimp [H]; ring
  simp_rw [h2H]
  rw [add_comm]

private noncomputable def Freal (x : ℝ) (s : ℝ) : ℝ := treePgf x (Real.toNNReal s)

private lemma Freal_integral_eq (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (2 * t) * Freal x t =
      x + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2) := by
  have htco : (Real.toNNReal t : ℝ) = t := Real.coe_toNNReal t ht
  have hmain : Freal x t = x * Real.exp (-(2 * t)) +
      ∫ r in (0 : ℝ)..t, Real.exp (-(2 * r)) * (1 + (Freal x (t - r)) ^ 2) := by
    have h := treePgf_integral_eq hfin (Real.toNNReal t) hx
    simpa [Freal, Real.coe_toNNReal t ht] using h
  have hsub : ∫ r in (0 : ℝ)..t, Real.exp (-(2 * r)) * (1 + (Freal x (t - r)) ^ 2) =
      Real.exp (-(2 * t)) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2) := by
    have hcongr : (fun r : ℝ => Real.exp (-(2 * r)) * (1 + (Freal x (t - r)) ^ 2))
        = fun r : ℝ => Real.exp (-(2 * t)) *
            (Real.exp (2 * (t - r)) * (1 + (Freal x (t - r)) ^ 2)) := by
      funext r
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring_nf
    rw [hcongr, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ => Real.exp (2 * s) * (1 + (Freal x s) ^ 2)) (a := (0 : ℝ)) (b := t) t]
    simp
  have he : Real.exp (2 * t) * Real.exp (-(2 * t)) = 1 := by
    rw [← Real.exp_add, show 2 * t + -(2 * t) = 0 by ring, Real.exp_zero]
  rw [hmain, hsub]
  calc Real.exp (2 * t) * (x * Real.exp (-(2 * t)) +
        Real.exp (-(2 * t)) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2))
      = (Real.exp (2 * t) * Real.exp (-(2 * t))) *
          (x + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2)) := by ring
    _ = x + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2) := by
        rw [he, one_mul]

private lemma Freal_zero (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Freal x 0 = x := by
  have h := Freal_integral_eq hfin hx le_rfl
  simpa using h

private lemma Freal_measurable (x : ℝ) : Measurable (Freal x) := by
  unfold Freal
  exact (measurable_treePgf x).comp measurable_id.real_toNNReal

private lemma Freal_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    Freal x s ∈ Set.Icc (0 : ℝ) 1 :=
  treePgf_mem_Icc hx (Real.toNNReal s)

private lemma Freal_eq_formula (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Freal x t = Real.exp (-(2 * t)) *
      (x + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2)) := by
  have he : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -(2 * t) + 2 * t = 0 by ring, Real.exp_zero]
  calc Freal x t = 1 * Freal x t := (one_mul _).symm
    _ = (Real.exp (-(2 * t)) * Real.exp (2 * t)) * Freal x t := by rw [he]
    _ = Real.exp (-(2 * t)) * (Real.exp (2 * t) * Freal x t) := by ring
    _ = Real.exp (-(2 * t)) *
        (x + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * (1 + (Freal x s) ^ 2)) := by
      rw [Freal_integral_eq hfin hx ht]

set_option maxHeartbeats 400000 in
-- This proof exceeds the default heartbeat limit.
private lemma Freal_continuous (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : Continuous (Freal x) := by
  let g : ℝ → ℝ := fun s => Real.exp (2 * s) * (1 + (Freal x s) ^ 2)
  have hgmeas : Measurable g := by
    have hF2 : Measurable fun s : ℝ => (Freal x s) ^ 2 := (Freal_measurable x).pow_const 2
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_const.add hF2)
  have hgbound : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have hvol : volume (Set.uIoc a b) < ⊤ := by
      rw [Real.volume_uIoc]
      exact ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hvol hgmeas.aestronglyMeasurable
      (2 * Real.exp (2 * max a b)) ?_
    filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (Set.uIoc a b))] with s hs
    have hsle : s ≤ max a b := by
      rw [Set.mem_uIoc] at hs
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.trans (le_max_right _ _)
      · exact h2.trans (le_max_left _ _)
    have hF := Freal_mem_Icc hx s
    have h1F : 0 ≤ 1 + (Freal x s) ^ 2 := by positivity
    have h1F2 : 1 + (Freal x s) ^ 2 ≤ 2 := by nlinarith [hF.1, hF.2]
    have hexp : Real.exp (2 * s) ≤ Real.exp (2 * max a b) :=
      Real.exp_le_exp_of_le (by nlinarith [hsle])
    have hg_nonneg : 0 ≤ g s := by dsimp [g]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
    dsimp [g]
    calc Real.exp (2 * s) * (1 + (Freal x s) ^ 2)
        ≤ Real.exp (2 * max a b) * (1 + (Freal x s) ^ 2) := by gcongr
      _ ≤ Real.exp (2 * max a b) * 2 := by gcongr
      _ = 2 * Real.exp (2 * max a b) := by ring
  have hprimcont : Continuous fun t : ℝ => ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.continuous_primitive hgbound 0
  have hexpcont : Continuous fun t : ℝ => Real.exp (-(2 * t)) := by
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id |>.neg)
  have hcont_expr : Continuous fun t : ℝ =>
      Real.exp (-(2 * t)) * (x + ∫ s in (0 : ℝ)..t, g s) :=
    hexpcont.mul (continuous_const.add hprimcont)
  have hcontIci : ContinuousOn (Freal x) (Set.Ici (0 : ℝ)) := by
    refine hcont_expr.continuousOn.congr ?_
    intro t ht
    dsimp [g]
    exact Freal_eq_formula hfin hx ht
  have h0 : treePgf x 0 = x := by
    simpa [Freal] using Freal_zero hfin hx
  have hcontIio : ContinuousOn (Freal x) (Set.Iio (0 : ℝ)) := by
    have hconst : ContinuousOn (fun _ : ℝ => x) (Set.Iio (0 : ℝ)) := continuousOn_const
    refine hconst.congr ?_
    intro s hs
    unfold Freal
    rw [Real.toNNReal_of_nonpos (le_of_lt hs)]
    exact h0
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t < 0
  · exact hcontIio.continuousAt (Iio_mem_nhds ht)
  · by_cases ht0 : t = 0
    · subst t
      have hc : ContinuousWithinAt (fun _ : ℝ => x) (Set.Iio (0 : ℝ)) 0 :=
        continuousWithinAt_const
      have hleft : ContinuousWithinAt (Freal x) (Set.Iio (0 : ℝ)) 0 := by
        refine hc.congr ?_ ?_
        · intro s hs
          unfold Freal
          rw [Real.toNNReal_of_nonpos (le_of_lt hs)]
          exact h0
        · exact Freal_zero hfin hx
      have hright : ContinuousWithinAt (Freal x) (Set.Ici (0 : ℝ)) 0 :=
        hcontIci.continuousWithinAt (Set.mem_Ici.mpr le_rfl)
      have hunion := hleft.union hright
      rw [Set.Iio_union_Ici] at hunion
      exact hunion.continuousAt Filter.univ_mem
    · have hpos : 0 < t := lt_of_le_of_ne (not_lt.mp ht) (Ne.symm ht0)
      exact hcontIci.continuousAt (Ici_mem_nhds hpos)

set_option maxHeartbeats 400000 in
-- This proof exceeds the default heartbeat limit.
private lemma Freal_hasDerivWithinAt (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Freal x) ((1 - Freal x t) ^ 2) (Set.Ici t) t := by
  let g : ℝ → ℝ := fun s => Real.exp (2 * s) * (1 + (Freal x s) ^ 2)
  have hgcont : Continuous g := by
    have hF2 : Continuous fun s : ℝ => (Freal x s) ^ 2 :=
      (Freal_continuous hfin hx).pow 2
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add hF2)
  have hPderiv : ∀ s : ℝ, HasDerivAt (fun u => x + ∫ r in (0 : ℝ)..u, g r) (g s) s := by
    intro s
    have h := intervalIntegral.integral_hasDerivAt_right
      (f := g) (a := (0 : ℝ)) (b := s)
      (hgcont.intervalIntegrable 0 s)
      (hgcont.stronglyMeasurable.stronglyMeasurableAtFilter)
      hgcont.continuousAt
    simpa using h.const_add x
  have hexpderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => Real.exp (-(2 * u)))
        (Real.exp (-(2 * s)) * (-2)) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ => -(2 * u)) (-2) s := by
      have h := (hasDerivAt_id s).const_mul (-2 : ℝ)
      have hfun : (fun y : ℝ => (-2) * id y) = fun u : ℝ => -(2 * u) := by
        funext u; simp only [id_eq]; ring
      rw [hfun] at h
      exact h.congr_deriv (by norm_num)
    exact (Real.hasDerivAt_exp (-(2 * s))).comp s hlin
  let Hexpr : ℝ → ℝ := fun u => Real.exp (-(2 * u)) * (x + ∫ r in (0 : ℝ)..u, g r)
  have hHderiv : HasDerivAt Hexpr
      (Real.exp (-(2 * t)) * (-2) * (x + ∫ r in (0 : ℝ)..t, g r) +
        Real.exp (-(2 * t)) * g t) t := by
    have hmul := (hexpderiv t).mul (hPderiv t)
    convert hmul using 1
  have he : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, show -(2 * t) + 2 * t = 0 by ring, Real.exp_zero]
  have hval : Real.exp (-(2 * t)) * (-2) * (x + ∫ r in (0 : ℝ)..t, g r) +
      Real.exp (-(2 * t)) * g t = (1 - Freal x t) ^ 2 := by
    have hF := Freal_eq_formula hfin hx ht
    have hF' : Freal x t = Real.exp (-(2 * t)) * (x + ∫ r in (0 : ℝ)..t, g r) := by
      simpa [g] using hF
    have hg' : g t = Real.exp (2 * t) * (1 + (Freal x t) ^ 2) := rfl
    have hterm : Real.exp (-(2 * t)) * (Real.exp (2 * t) * (1 + (Freal x t) ^ 2)) =
        1 + (Freal x t) ^ 2 := by
      rw [← mul_assoc, he, one_mul]
    calc Real.exp (-(2 * t)) * (-2) * (x + ∫ r in (0 : ℝ)..t, g r) +
          Real.exp (-(2 * t)) * g t
        = (-2) * (Real.exp (-(2 * t)) * (x + ∫ r in (0 : ℝ)..t, g r)) +
          Real.exp (-(2 * t)) * (Real.exp (2 * t) * (1 + (Freal x t) ^ 2)) := by
            rw [hg']; ring
      _ = (-2) * Freal x t + (1 + (Freal x t) ^ 2) := by rw [← hF', hterm]
      _ = (1 - Freal x t) ^ 2 := by ring
  have heq : Freal x =ᶠ[𝓝[Set.Ici t] t] Hexpr := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 ≤ s := le_trans ht hs
    dsimp [Hexpr, g]
    exact Freal_eq_formula hfin hx hs0
  have hval_t : Freal x t = Hexpr t := by
    dsimp [Hexpr, g]
    exact Freal_eq_formula hfin hx ht
  exact (hHderiv.congr_deriv hval).hasDerivWithinAt.congr_of_eventuallyEq heq hval_t

private noncomputable def candidate (x t : ℝ) : ℝ := 1 - (1 - x) / (1 + t * (1 - x))

private lemma candidate_zero (x : ℝ) : candidate x 0 = x := by
  unfold candidate
  field_simp
  ring

private lemma candidate_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    candidate x t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < 1 + t * (1 - x) := by nlinarith [hx.1, hx.2]
  have hfrac0 : 0 ≤ (1 - x) / (1 + t * (1 - x)) :=
    div_nonneg (by linarith [hx.2]) hden.le
  have hfrac1 : (1 - x) / (1 + t * (1 - x)) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith [hx.1, hx.2, ht]
  unfold candidate
  constructor <;> linarith

private lemma candidate_continuousOn {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (_ht : 0 ≤ t) :
    ContinuousOn (candidate x) (Set.Icc (0 : ℝ) t) := by
  have hdencont : Continuous fun s : ℝ => 1 + s * (1 - x) := by fun_prop
  have hdenne : ∀ s ∈ Set.Icc (0 : ℝ) t, 1 + s * (1 - x) ≠ 0 := by
    intro s hs
    nlinarith [hs.1, hx.1, hx.2]
  have hdiv : ContinuousOn (fun s : ℝ => (1 - x) / (1 + s * (1 - x))) (Set.Icc (0 : ℝ) t) :=
    (continuousOn_const (c := 1 - x)).div hdencont.continuousOn hdenne
  exact continuousOn_const.sub hdiv

private lemma candidate_one_sub (x t : ℝ) :
    1 - candidate x t = (1 - x) / (1 + t * (1 - x)) := by
  unfold candidate
  ring

private lemma candidate_hasDerivAt (x t : ℝ) (hden : 1 + t * (1 - x) ≠ 0) :
    HasDerivAt (candidate x) ((1 - candidate x t) ^ 2) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1 + u * (1 - x)) (1 - x) t := by
    have h2 : HasDerivAt (fun u : ℝ => u * (1 - x)) (1 - x) t := by
      simpa using (hasDerivAt_id t).mul_const (1 - x)
    simpa using h2.const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun u : ℝ => (1 - x) / (1 + u * (1 - x)))
      (-(1 - x) * (1 - x) / (1 + t * (1 - x)) ^ 2) t := by
    have h := (hasDerivAt_const t (1 - x)).div hlin hden
    refine h.congr_deriv ?_
    field_simp
    ring
  have h := (hasDerivAt_const t (1 : ℝ)).sub hdiv
  refine h.congr_deriv ?_
  rw [candidate_one_sub x t]
  field_simp
  ring

private lemma lipschitzOnWith_one_sub_sq :
    LipschitzOnWith 2 (fun y : ℝ => (1 - y) ^ 2) (Set.Icc (0 : ℝ) 1) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy z hz
  rw [Real.dist_eq, Real.dist_eq]
  have hfac : (1 - y) ^ 2 - (1 - z) ^ 2 = (y - z) * (y + z - 2) := by ring
  rw [hfac, abs_mul]
  have h1 : |y + z - 2| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
  have h2 : |y - z| * |y + z - 2| ≤ |y - z| * 2 := by
    gcongr
  calc |y - z| * |y + z - 2| ≤ |y - z| * 2 := h2
    _ = 2 * |y - z| := by ring

set_option maxHeartbeats 400000 in
-- This proof exceeds the default heartbeat limit.
private lemma Freal_eq_candidate (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0,
      (aliveAt (treeLife T) (treeSplit T) t).Finite)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    Freal x t = 1 - (1 - x) / (1 + t * (1 - x)) := by
  let v : ℝ → ℝ → ℝ := fun _ y => (1 - y) ^ 2
  let s : ℝ → Set ℝ := fun _ => Set.Icc (0 : ℝ) 1
  have hEqOn : Set.EqOn (Freal x) (candidate x) (Set.Icc (0 : ℝ) t) := by
    refine ODE_solution_unique_of_mem_Icc_right (v := v) (s := s) (K := 2)
      (f := Freal x) (g := candidate x) (a := 0) (b := t) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro u _
      exact lipschitzOnWith_one_sub_sq
    · exact (Freal_continuous hfin hx).continuousOn
    · intro u hu
      exact Freal_hasDerivWithinAt hfin hx hu.1
    · intro u _
      exact Freal_mem_Icc hx u
    · exact candidate_continuousOn hx ht
    · intro u hu
      have hden : 1 + u * (1 - x) ≠ 0 := by
        nlinarith [hu.1, hx.1, hx.2]
      exact (candidate_hasDerivAt x u hden).hasDerivWithinAt
    · intro u hu
      exact candidate_mem_Icc hx hu.1
    · rw [Freal_zero hfin hx, candidate_zero]
  have := hEqOn (Set.mem_Icc.mpr ⟨ht, le_rfl⟩)
  simpa [candidate] using this

/-- The generating function of the population, for the tree law. The almost sure finiteness `hfin`
is `ae_finite_born`. -/
theorem integral_pow_treePop
    (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite)
    (t : ℝ≥0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ T, x ^ treePop T t ∂treeLaw = 1 - (1 - x) / (1 + t * (1 - x)) := by
  have h := Freal_eq_candidate hfin hx t.coe_nonneg
  have hL : Freal x (t : ℝ) = ∫ T, x ^ treePop T t ∂treeLaw := by
    unfold Freal treePgf
    rw [Real.toNNReal_coe]
  rw [← hL]
  simpa using h

/-- The probability of survival. -/
theorem treeLaw_treePop_pos
    (hfin : ∀ᵐ T ∂treeLaw, ∀ t : ℝ≥0, (aliveAt (treeLife T) (treeSplit T) t).Finite)
    (t : ℝ≥0) : treeLaw {T | 0 < treePop T t} = ENNReal.ofReal (1 + t)⁻¹ := by
  have h0 := integral_pow_treePop hfin t (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
  have hmeas0 : MeasurableSet {T : Tree | treePop T t = 0} :=
    measurable_treePop t (measurableSet_singleton 0)
  have hmeaspos : MeasurableSet {T : Tree | 0 < treePop T t} :=
    measurable_treePop t measurableSet_Ioi
  have hfun : (fun T : Tree => (0 : ℝ) ^ treePop T t) =
      Set.indicator {T : Tree | treePop T t = 0} (fun _ => (1 : ℝ)) := by
    funext T
    by_cases hT : treePop T t = 0
    · simp [hT]
    · have hpos : 0 < treePop T t := Nat.pos_of_ne_zero hT
      simp [hT, Set.indicator, zero_pow hT]
  have hL : ∫ T, (0 : ℝ) ^ treePop T t ∂treeLaw =
      treeLaw.real {T : Tree | treePop T t = 0} := by
    rw [hfun, integral_indicator hmeas0, setIntegral_const]
    simp
  have hreal0 : treeLaw.real {T : Tree | treePop T t = 0} = 1 - (1 + (t : ℝ))⁻¹ := by
    have hcalc : (1 : ℝ) - (1 - 0) / (1 + (t : ℝ) * (1 - 0)) = 1 - (1 + (t : ℝ))⁻¹ := by
      field_simp
      ring
    rw [← hL, ← hcalc]
    exact h0
  have hsub : {T : Tree | 0 < treePop T t} = {T : Tree | treePop T t = 0}ᶜ := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact Nat.pos_iff_ne_zero
  have hrealpos : treeLaw.real {T : Tree | 0 < treePop T t} = (1 + (t : ℝ))⁻¹ := by
    rw [hsub, probReal_compl_eq_one_sub hmeas0, hreal0]
    ring
  rw [measureReal_def] at hrealpos
  rw [← ENNReal.ofReal_toReal (measure_ne_top treeLaw _), hrealpos]

end Kallenberg.Internal.JumpProcess
