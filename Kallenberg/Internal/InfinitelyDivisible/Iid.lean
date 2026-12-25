/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Exponents

/-! # Auxiliary results ([kallenberg2021], 7.3)

Lemmas for the proofs of the statements of `Kallenberg.InfinitelyDivisible.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Kallenberg.Internal.InfinitelyDivisible

/-- The image of a preconnected set in a T1 space under a map into a finite set is a singleton. -/
private lemma subsingleton_of_isPreconnected_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    {s : Set X} (hs : IsPreconnected s) (hf : s.Finite) : s.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h1 : IsOpen ({x} : Set X)ᶜ := isClosed_singleton.isOpen_compl
  have h2 : IsOpen (s \ {x})ᶜ := (hf.subset Set.sdiff_subset).isClosed.isOpen_compl
  have hcov : s ⊆ ({x} : Set X)ᶜ ∪ (s \ {x})ᶜ := by
    intro z hz
    by_cases hzx : z = x
    · exact Or.inr (by simp [hzx])
    · exact Or.inl (by simp [hzx])
  have hxu : (s ∩ ({x} : Set X)ᶜ).Nonempty :=
    ⟨y, hy, by simp [show y ≠ x from Ne.symm hxy]⟩
  have hyv : (s ∩ (s \ {x})ᶜ).Nonempty := ⟨x, hx, by simp⟩
  obtain ⟨z, hzs, hzu, hzv⟩ := hs _ _ h1 h2 hcov hxu hyv
  exact hzv ⟨hzs, hzu⟩

/-- A continuous function on a convex set taking values in the `N`-th roots of unity with `N ≠ 0`
is constant, hence equal to `1` if it equals `1` at one point. -/
private lemma eq_one_of_convex_of_continuousOn_of_pow_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : Convex ℝ U) {q : E → ℂ} (hq : ContinuousOn q U)
    {N : ℕ} (hN : N ≠ 0) (hpow : ∀ x ∈ U, q x ^ N = 1)
    {x₀ : E} (hx₀ : x₀ ∈ U) (hq₀ : q x₀ = 1) :
    ∀ x ∈ U, q x = 1 := by
  have hne : NeZero N := ⟨hN⟩
  have hsub : q '' U ⊆ (fun x : rootsOfUnity N ℂ ↦ ((x : ℂˣ) : ℂ)) '' Set.univ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨@rootsOfUnity.mkOfPowEq ℂ _ (q x) N hne (hpow x hx), Set.mem_univ _, by simp⟩
  have hfin : (q '' U).Finite :=
    (Set.finite_univ.image (fun x : rootsOfUnity N ℂ ↦ ((x : ℂˣ) : ℂ))).subset hsub
  have hpre : IsPreconnected (q '' U) := hU.isPreconnected.image q hq
  have hsubsing := subsingleton_of_isPreconnected_of_finite hpre hfin
  intro x hx
  exact hsubsing ⟨x, hx, rfl⟩ ⟨x₀, hx₀, hq₀⟩

/-- The characteristic function of a coordinate equals the vector characteristic function at the
corresponding multiple of the basis vector. -/
private lemma charFun_map_coord_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (i : Fin d) (a : ℝ) :
    charFun (P.map fun ω ↦ X ω i) a =
      charFun (P.map X) (a • EuclideanSpace.single i (1 : ℝ)) := by
  have hXi : Measurable fun ω ↦ X ω i :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i).measurable.comp hX
  rw [charFun_apply_real, charFun_apply]
  have hL : ∫ x : ℝ, cexp (↑a * ↑x * I) ∂(P.map fun ω ↦ X ω i) =
      ∫ ω, cexp (↑a * ↑(X ω i) * I) ∂P :=
    integral_map hXi.aemeasurable (by fun_prop)
  have hR : ∫ x : EuclideanSpace ℝ (Fin d),
        cexp (⟪x, a • EuclideanSpace.single i (1 : ℝ)⟫ * I) ∂(P.map X) =
      ∫ ω, cexp (⟪X ω, a • EuclideanSpace.single i (1 : ℝ)⟫ * I) ∂P :=
    integral_map hX.aemeasurable (by fun_prop)
  rw [hL, hR]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp

/-- For an i.i.d. array, the characteristic function of a row sum is the `m n`-th power of each
one-term characteristic function. -/
private lemma charFun_rowSum_eq_pow_of_iid {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDArray ξ P) (n : ℕ) {j₀ : Fin (m n)} :
    charFun (P.map fun ω ↦ ∑ j, ξ n j ω) =
      fun t ↦ (charFun (P.map (ξ n j₀)) t) ^ (m n) := by
  ext t
  rw [(hiid.iIndepFun_row n).charFun_map_fun_sum_eq_prod
    (fun j ↦ (hiid.measurable n j).aemeasurable), Finset.prod_apply]
  calc ∏ j : Fin (m n), charFun (P.map (ξ n j)) t
      = ∏ _ : Fin (m n), charFun (P.map (ξ n j₀)) t := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [(hiid.identDistrib n j j₀).map_eq]
    _ = (charFun (P.map (ξ n j₀)) t) ^ (m n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Tightness of the row sums of an i.i.d. array yields a neighborhood of `0` on which each
one-term characteristic function is the exponential of `1 / m n` times the logarithm of the row-sum
characteristic function, and that logarithm is uniformly bounded there. -/
private lemma exists_eventually_charFun_eq_exp_log_div {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDArray ξ P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map fun ω ↦ ∑ j, ξ n j ω)) :
    ∃ δ > 0, ∀ᶠ n in atTop, 0 < m n ∧
      ∀ (j₀ : Fin (m n)) (t : EuclideanSpace ℝ (Fin d)), ‖t‖ < δ →
        charFun (P.map (ξ n j₀)) t =
          cexp (Complex.log (charFun (P.map fun ω ↦ ∑ j, ξ n j ω) t) / (m n : ℂ)) ∧
        ‖Complex.log (charFun (P.map fun ω ↦ ∑ j, ξ n j ω) t)‖ ≤ 3 / 4 := by
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ ⟨P.map fun ω ↦ ∑ j, ξ n j ω, inferInstance⟩
  have hμt : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (EuclideanSpace ℝ (Fin d)))) := by
    simpa [μ, Set.range] using htight
  have hU := Kallenberg.uniformEquicontinuous_charFun_of_tight μ hμt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.equicontinuousAt_iff.mp (hU.equicontinuous 0) (1 / 2)
    (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hiid.tendsto_length.eventually (Ici_mem_atTop 1)] with n hn
  have hm : 0 < m n := by omega
  refine ⟨hm, fun j₀ t ht ↦ ?_⟩
  let Φ : EuclideanSpace ℝ (Fin d) → ℂ := charFun (P.map fun ω ↦ ∑ j, ξ n j ω)
  let φ : EuclideanSpace ℝ (Fin d) → ℂ := charFun (P.map (ξ n j₀))
  let U := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ
  have hclose_of_norm : ∀ s, ‖s‖ < δ → ‖Φ s - 1‖ < 1 / 2 := by
    intro s hs
    have h := hδ' s (by simpa [Metric.mem_ball, dist_zero_right] using hs) n
    have h0 : charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) 0 = 1 := by
      simp [μ, charFun_zero]
    rw [h0] at h
    simpa [Φ, μ, Complex.dist_eq, norm_sub_rev] using h
  have hΦ_slit : ∀ s ∈ U, Φ s ∈ Complex.slitPlane := by
    intro s hs
    have hs' : ‖s‖ < δ := by simpa [U, Metric.mem_ball, dist_zero_right] using hs
    have hclose : ‖Φ s - 1‖ < 1 / 2 := hclose_of_norm s hs'
    have h1 : 1 + (Φ s - 1) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by linarith)
    simpa using h1
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ Complex.log (Φ s)
  have hψ_cont : ContinuousOn ψ U := continuous_charFun.continuousOn.clog hΦ_slit
  have hψ_norm : ∀ s ∈ U, ‖ψ s‖ ≤ 3 / 4 := by
    intro s hs
    have hs' : ‖s‖ < δ := by simpa [U, Metric.mem_ball, dist_zero_right] using hs
    have hclose : ‖Φ s - 1‖ ≤ 1 / 2 := (hclose_of_norm s hs').le
    have hlog := Complex.norm_log_one_add_half_le_self (z := Φ s - 1) hclose
    have heq : (1 : ℂ) + (Φ s - 1) = Φ s := by ring
    rw [heq] at hlog
    have hψs : ψ s = Complex.log (Φ s) := rfl
    rw [hψs]
    linarith [hlog, hclose]
  have hΦ_pow : ∀ s, Φ s = (φ s) ^ (m n) := by
    have h := congrFun (charFun_rowSum_eq_pow_of_iid hiid n (j₀ := j₀))
    intro s
    exact h s
  have hΦ_zero : Φ 0 = 1 := by simp [Φ, charFun_zero]
  have hφ_zero : φ 0 = 1 := by simp [φ, charFun_zero]
  have hψ_zero : ψ 0 = 0 := by simp [ψ, hΦ_zero, Complex.log_one]
  let q : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦ φ s / cexp (ψ s / (m n : ℂ))
  have hden_ne : ∀ s, cexp (ψ s / (m n : ℂ)) ≠ 0 := fun s ↦ Complex.exp_ne_zero _
  have hq_cont : ContinuousOn q U := by
    have hφ_cont : ContinuousOn φ U := continuous_charFun.continuousOn
    have hcexp_cont : ContinuousOn (fun s ↦ cexp (ψ s / (m n : ℂ))) U :=
      Complex.continuous_exp.comp_continuousOn (hψ_cont.div_const _)
    exact hφ_cont.div hcexp_cont (fun s _ ↦ hden_ne s)
  have hq_pow : ∀ s ∈ U, q s ^ (m n) = 1 := by
    intro s hs
    have hΦ_ne : Φ s ≠ 0 := Complex.slitPlane_ne_zero (hΦ_slit s hs)
    have hden_pow : (cexp (ψ s / (m n : ℂ))) ^ (m n) = Φ s := by
      rw [← Complex.exp_nat_mul]
      have hN : (m n : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [mul_div_cancel₀ _ hN]
      exact Complex.exp_log hΦ_ne
    calc q s ^ (m n) = (φ s) ^ (m n) / (cexp (ψ s / (m n : ℂ))) ^ (m n) := by
          simp [q, div_pow]
      _ = (φ s) ^ (m n) / Φ s := by rw [hden_pow]
      _ = Φ s / Φ s := by rw [← hΦ_pow s]
      _ = 1 := div_self hΦ_ne
  have hq_zero : q 0 = 1 := by
    simp [q, hφ_zero, hψ_zero]
  have hq1 : ∀ s ∈ U, q s = 1 :=
    eq_one_of_convex_of_continuousOn_of_pow_eq_one (convex_ball 0 δ) hq_cont hm.ne' hq_pow
      (Metric.mem_ball_self hδ) hq_zero
  have htU : t ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using ht
  have hφ_exp : φ t = cexp (ψ t / (m n : ℂ)) :=
    (div_eq_one_iff_eq (hden_ne t)).mp (hq1 t htU)
  refine ⟨by simpa [φ, ψ] using hφ_exp, ?_⟩
  simpa [ψ] using hψ_norm t htU

private lemma tendsto_measureReal_abs_lt_of_charFun_eventually_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    {δ : ℝ} (hδ : 0 < δ)
    {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hbound : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < δ → ‖charFun (P.map (X n)) s - 1‖ ≤ η n) :
    ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω|}) atTop (𝓝 0) := by
  have hInt : ∀ {R : ℝ}, 0 < R → R < δ →
      Tendsto (fun n ↦ ∫ s in -R..R, (1 - (charFun (P.map (X n)) s).re)) atTop (𝓝 0) := by
    intro R hR hRδ
    have hcont : ∀ n, Continuous fun s : ℝ ↦ 1 - (charFun (P.map (X n)) s).re :=
      fun n ↦ continuous_const.sub (Complex.continuous_re.comp continuous_charFun)
    have hint : ∀ n, IntervalIntegrable (fun s : ℝ ↦ 1 - (charFun (P.map (X n)) s).re) volume (-R) R :=
      fun n ↦ (hcont n).intervalIntegrable _ _
    have hnonneg : ∀ᶠ n in atTop,
        0 ≤ ∫ s in -R..R, (1 - (charFun (P.map (X n)) s).re) := by
      refine Eventually.of_forall fun n ↦
        intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ ?_
      have h1 : ‖charFun (P.map (X n)) s‖ ≤ 1 := norm_charFun_le_one s
      have h2 : (charFun (P.map (X n)) s).re ≤ 1 := (Complex.re_le_norm _).trans h1
      linarith
    have hle : ∀ᶠ n in atTop,
        ∫ s in -R..R, (1 - (charFun (P.map (X n)) s).re) ≤ 2 * R * η n := by
      filter_upwards [hbound] with n hn
      calc ∫ s in -R..R, (1 - (charFun (P.map (X n)) s).re)
          ≤ ∫ s in -R..R, η n := by
            refine intervalIntegral.integral_mono_on (by linarith) (hint n) intervalIntegrable_const ?_
            intro s hs
            have hsabs : |s| < δ := lt_of_le_of_lt (abs_le.mpr hs) hRδ
            have hclose : ‖charFun (P.map (X n)) s - 1‖ ≤ η n := hn s hsabs
            have hre := Complex.abs_re_le_norm (1 - charFun (P.map (X n)) s)
            rw [Complex.sub_re, Complex.one_re, ← norm_sub_rev] at hre
            exact (le_abs_self _).trans (hre.trans hclose)
        _ = 2 * R * η n := by
            rw [intervalIntegral.integral_const]
            simp only [smul_eq_mul]
            ring
    have hlim : Tendsto (fun n ↦ 2 * R * η n) atTop (𝓝 0) := by
      simpa [mul_zero] using hη.const_mul (2 * R)
    exact squeeze_zero' hnonneg hle hlim
  have hA : ∀ {R : ℝ}, 0 < R → R < δ →
      Tendsto (fun n ↦ ∫ ω, (1 - Real.sinc (R * X n ω)) ∂P) atTop (𝓝 0) := by
    intro R hR hRδ
    have hI := hInt hR hRδ
    have heq : ∀ n, ∫ s in -R..R, (1 - (charFun (P.map (X n)) s).re)
        = 2 * R * ∫ ω, (1 - Real.sinc (R * X n ω)) ∂P := by
      intro n
      rw [← Kallenberg.Internal.LimitTheorems.SymmetricArray.intervalIntegral_integral_one_sub_cos (hX n) hR]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Kallenberg.Internal.LimitTheorems.SymmetricArray.integral_one_sub_cos_eq (hX n) s]
    have hI' : Tendsto (fun n ↦ 2 * R * ∫ ω, (1 - Real.sinc (R * X n ω)) ∂P) atTop (𝓝 0) :=
      hI.congr' (Eventually.of_forall fun n ↦ heq n)
    have h2R : (2 * R) ≠ 0 := by positivity
    have h := hI'.const_mul (2 * R)⁻¹
    have hEq : (fun n ↦ (2 * R)⁻¹ * (2 * R * ∫ ω, (1 - Real.sinc (R * X n ω)) ∂P)) =
        fun n ↦ ∫ ω, (1 - Real.sinc (R * X n ω)) ∂P := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ h2R, one_mul]
    rw [hEq] at h
    simpa using h
  let a := δ / 4
  have ha : 0 < a := by positivity
  have h2a : 0 < 2 * a := by positivity
  have haδ : a < δ := by dsimp [a]; linarith
  have h2aδ : 2 * a < δ := by dsimp [a]; linarith
  intro ε hε
  obtain ⟨κ, hκpos, hκle⟩ :=
    Kallenberg.Internal.LimitTheorems.SymmetricArray.exists_pos_le_sincComb (mul_pos ha hε)
  let F : ℝ → ℝ := fun x ↦ 3 - 4 * Real.sinc (a * x) + Real.sinc (2 * (a * x))
  have hFmeas : Measurable F := by
    refine (measurable_const.sub (measurable_const.mul ?_)).add ?_
    · exact (Real.continuous_sinc.comp (continuous_const_mul a)).measurable
    · exact (Real.continuous_sinc.comp ((continuous_const_mul a).const_mul 2)).measurable
  have hFK : ∀ x, |F x| ≤ 8 := by
    intro x
    rw [abs_le]
    constructor <;> linarith [Real.sinc_le_one (a * x), Real.neg_one_le_sinc (a * x),
      Real.sinc_le_one (2 * (a * x)), Real.neg_one_le_sinc (2 * (a * x))]
  have hF0 : ∀ x, 0 ≤ F x := fun x ↦
    Kallenberg.Internal.LimitTheorems.SymmetricArray.sincComb_nonneg (a * x)
  have hκF : ∀ x, ε < |x| → κ ≤ F x := by
    intro x hx
    have hx' : a * ε < |a * x| := by
      rw [abs_mul, abs_of_pos ha]
      exact mul_lt_mul_of_pos_left hx ha
    exact hκle (a * x) hx'
  have hMarkov : ∀ n, κ * P.real {ω | ε < |X n ω|} ≤ ∫ ω, F (X n ω) ∂P :=
    fun n ↦ Kallenberg.Internal.LimitTheorems.SymmetricArray.mul_measureReal_lt_abs_le_integral
      (hX n) hFmeas hFK hF0 hκF
  have hIntF : Tendsto (fun n ↦ ∫ ω, F (X n ω) ∂P) atTop (𝓝 0) := by
    have hA1 := hA ha haδ
    have hA2 := hA h2a h2aδ
    have hcomb : Tendsto (fun n ↦ 4 * ∫ ω, (1 - Real.sinc (a * X n ω)) ∂P -
        ∫ ω, (1 - Real.sinc ((2 * a) * X n ω)) ∂P) atTop (𝓝 0) := by
      simpa using (hA1.const_mul 4).sub hA2
    refine hcomb.congr' (Eventually.of_forall fun n ↦ ?_)
    have h1 : Integrable (fun ω ↦ 1 - Real.sinc (a * X n ω)) P :=
      (integrable_const 1).sub (Kallenberg.Internal.LimitTheorems.SymmetricArray.integrable_sinc_mul (hX n) a)
    have h2 : Integrable (fun ω ↦ 1 - Real.sinc ((2 * a) * X n ω)) P :=
      (integrable_const 1).sub
        (Kallenberg.Internal.LimitTheorems.SymmetricArray.integrable_sinc_mul (hX n) (2 * a))
    have hpoint : ∀ ω, F (X n ω) =
        4 * (1 - Real.sinc (a * X n ω)) - (1 - Real.sinc ((2 * a) * X n ω)) := by
      intro ω
      simp only [F]
      rw [show 2 * (a * X n ω) = (2 * a) * X n ω by ring]
      ring
    symm
    calc ∫ ω, F (X n ω) ∂P
        = ∫ ω, (4 * (1 - Real.sinc (a * X n ω)) -
            (1 - Real.sinc ((2 * a) * X n ω))) ∂P := by
          rw [integral_congr_ae (ae_of_all _ hpoint)]
      _ = 4 * ∫ ω, (1 - Real.sinc (a * X n ω)) ∂P -
            ∫ ω, (1 - Real.sinc ((2 * a) * X n ω)) ∂P := by
          rw [integral_sub (h1.const_mul 4) h2, integral_const_mul]
  have hκP : Tendsto (fun n ↦ κ * P.real {ω | ε < |X n ω|}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg hκpos.le measureReal_nonneg)
      (Eventually.of_forall hMarkov) hIntF
  have hdiv := hκP.div_const κ
  simpa [mul_div_cancel_left₀ _ hκpos.ne'] using hdiv

private lemma exists_abs_coord_gt_div_sqrt {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ε < ‖x‖) :
    ∃ i : Fin d, ε / Real.sqrt (d : ℝ) < |x i| := by
  by_contra h
  push Not at h
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum_le : ∑ i : Fin d, x i ^ 2 ≤ (d : ℝ) * (ε / Real.sqrt (d : ℝ)) ^ 2 := by
    calc ∑ i : Fin d, x i ^ 2
        ≤ ∑ _i : Fin d, (ε / Real.sqrt (d : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs (x i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (d : ℝ) * (ε / Real.sqrt (d : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : (d : ℝ) * (ε / Real.sqrt (d : ℝ)) ^ 2 = ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hdR.le]
    field_simp
  have hnorm_sq : ‖x‖ ^ 2 ≤ ε ^ 2 := by
    have hsq := EuclideanSpace.real_norm_sq_eq x
    rw [hsq]
    exact hsum_le.trans_eq hsum_eq
  have hnorm_le : ‖x‖ ≤ ε := by
    have h1 : |‖x‖| ≤ |ε| := sq_le_sq.mp hnorm_sq
    simpa [abs_of_nonneg (norm_nonneg x), abs_of_pos hε] using h1
  linarith

private lemma norm_single_smul_eq_abs {d : ℕ} (i : Fin d) (s : ℝ) :
    ‖s • EuclideanSpace.single i (1 : ℝ)‖ = |s| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    simp
  rw [h1, mul_one]

private lemma norm_cexp_div_sub_one_le {ψ : ℂ} {N : ℕ} (hN : 0 < N) (hψ : ‖ψ‖ ≤ 3 / 4) :
    ‖cexp (ψ / (N : ℂ)) - 1‖ ≤ (3 / 2) / (N : ℝ) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnormN : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  have hz_le_one : ‖ψ / (N : ℂ)‖ ≤ 1 := by
    rw [norm_div, hnormN]
    calc ‖ψ‖ / (N : ℝ) ≤ (3 / 4) / (N : ℝ) := by gcongr
      _ ≤ (3 / 4) / 1 := by
          gcongr
      _ ≤ 1 := by norm_num
  have hexp := Complex.norm_exp_sub_one_le hz_le_one
  calc ‖cexp (ψ / (N : ℂ)) - 1‖ ≤ 2 * ‖ψ / (N : ℂ)‖ := hexp
    _ = 2 * (‖ψ‖ / (N : ℝ)) := by rw [norm_div, hnormN]
    _ ≤ 2 * ((3 / 4) / (N : ℝ)) := by gcongr
    _ = (3 / 2) / (N : ℝ) := by ring

private lemma lintegral_min_norm_eq_of_identDistrib {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → E} (h : IdentDistrib X Y P P) :
    ∫⁻ ω, min ‖X ω‖ₑ 1 ∂P = ∫⁻ ω, min ‖Y ω‖ₑ 1 ∂P := by
  have hf : Measurable fun x : E ↦ min ‖x‖ₑ 1 := by fun_prop
  exact (h.comp hf).lintegral_eq

private lemma tendsto_lintegral_min_norm_of_tail {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} (hY : ∀ n, Measurable (Y n))
    (htail : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < ‖Y n ω‖}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ ω, min ‖Y n ω‖ₑ 1 ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ∞
  · simp [hδtop]
  have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  let ε : ℝ := δ.toReal / 2
  have hε : 0 < ε := half_pos hδreal
  have hev : ∀ᶠ n in atTop, P.real {ω | ε < ‖Y n ω‖} < ε := by
    have h := (htail ε hε).eventually (Iio_mem_nhds hε)
    exact h
  filter_upwards [hev] with n hn
  have hs_meas : MeasurableSet {ω | ε < ‖Y n ω‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (hY n))
  have hpt : ∀ ω, min ‖Y n ω‖ₑ 1 ≤
      ENNReal.ofReal ε + ({ω | ε < ‖Y n ω‖}.indicator (1 : Ω → ℝ≥0∞) ω) := by
    intro ω
    by_cases h : ε < ‖Y n ω‖
    · rw [Set.indicator_of_mem (by exact h) _]
      exact (min_le_right _ _).trans (le_add_left le_rfl)
    · rw [Set.indicator_of_notMem (by exact h) _]
      have hle : ‖Y n ω‖ ≤ ε := le_of_not_gt h
      have hx : ‖Y n ω‖ₑ ≤ ENNReal.ofReal ε := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hle
      calc min ‖Y n ω‖ₑ 1 ≤ ‖Y n ω‖ₑ := min_le_left _ _
        _ ≤ ENNReal.ofReal ε := hx
        _ ≤ ENNReal.ofReal ε + 0 := by simp
  calc ∫⁻ ω, min ‖Y n ω‖ₑ 1 ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal ε + {ω | ε < ‖Y n ω‖}.indicator (1 : Ω → ℝ≥0∞) ω) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ε + P {ω | ε < ‖Y n ω‖} := by
        rw [lintegral_add_left measurable_const, lintegral_indicator_one hs_meas]
        simp
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
        gcongr
        have hPs : P {ω | ε < ‖Y n ω‖} = ENNReal.ofReal (P.real {ω | ε < ‖Y n ω‖}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        rw [hPs]
        exact ENNReal.ofReal_le_ofReal hn.le
    _ = δ := by
        rw [← ENNReal.ofReal_add hε.le hε.le]
        have hsum : ε + ε = δ.toReal := by dsimp [ε]; ring
        rw [hsum, ENNReal.ofReal_toReal hδtop]

/-- [kallenberg2021], Lemma 7.3: an i.i.d. array with tight row sums is a null array. -/
theorem IsIIDArray.isNullArray_of_isTightMeasureSet {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → ℕ}
    {ξ : (n : ℕ) → Fin (m n) → Ω → EuclideanSpace ℝ (Fin d)}
    (hiid : IsIIDArray ξ P)
    (htight : IsTightMeasureSet (Set.range fun n ↦ P.map fun ω ↦ ∑ j, ξ n j ω)) :
    IsNullArray ξ P := by
  obtain ⟨δ, hδ, hmain⟩ := exists_eventually_charFun_eq_exp_log_div hiid htight
  let ξ₀ : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n ω ↦ if hm : 0 < m n then ξ n ⟨0, hm⟩ ω else 0
  have hξ₀_meas : ∀ n, Measurable (ξ₀ n) := by
    intro n
    by_cases hm : 0 < m n
    · simpa [ξ₀, hm] using hiid.measurable n ⟨0, hm⟩
    · simp [ξ₀, hm]
  let X : Fin d → ℕ → Ω → ℝ := fun i n ω ↦ (ξ₀ n ω) i
  have hX_meas : ∀ i n, Measurable (X i n) := by
    intro i n
    exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin d ↦ ℝ) i).measurable.comp (hξ₀_meas n)
  have hm_cast : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hiid.tendsto_length
  have hη : Tendsto (fun n ↦ (3 / 2 : ℝ) / (m n : ℝ)) atTop (𝓝 0) :=
    hm_cast.const_div_atTop (3 / 2 : ℝ)
  have hcoord_bound : ∀ i : Fin d, ∀ᶠ n in atTop, ∀ s : ℝ, |s| < δ →
      ‖charFun (P.map (X i n)) s - 1‖ ≤ (3 / 2 : ℝ) / (m n : ℝ) := by
    intro i
    filter_upwards [hmain] with n hn
    obtain ⟨hm, hprop⟩ := hn
    intro s hs
    have hξ₀ : ξ₀ n = ξ n ⟨0, hm⟩ := by simp [ξ₀, hm]
    have hcoord : charFun (P.map (X i n)) s =
        charFun (P.map (ξ n ⟨0, hm⟩)) (s • EuclideanSpace.single i (1 : ℝ)) := by
      have := charFun_map_coord_eq (P := P) (hξ₀_meas n) i s
      simpa [X, hξ₀] using this
    rw [hcoord]
    have hnorm_e : ‖s • EuclideanSpace.single i (1 : ℝ)‖ = |s| := norm_single_smul_eq_abs i s
    obtain ⟨hφ_eq, hψ_le⟩ := hprop ⟨0, hm⟩ (s • EuclideanSpace.single i (1 : ℝ)) (by rwa [hnorm_e])
    rw [hφ_eq]
    exact norm_cexp_div_sub_one_le hm hψ_le
  have hcoord_tail : ∀ i : Fin d, ∀ ε > 0,
      Tendsto (fun n ↦ P.real {ω | ε < |X i n ω|}) atTop (𝓝 0) :=
    fun i ↦ tendsto_measureReal_abs_lt_of_charFun_eventually_le (hX_meas i) hδ hη (hcoord_bound i)
  have htail : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < ‖ξ₀ n ω‖}) atTop (𝓝 0) := by
    intro ε hε
    by_cases hd : d = 0
    · subst hd
      have hempty : ∀ n, {ω | ε < ‖ξ₀ n ω‖} = ∅ := by
        intro n
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        have hsq := EuclideanSpace.real_norm_sq_eq (ξ₀ n ω)
        have hsum0 : ∑ i : Fin 0, (ξ₀ n ω) i ^ 2 = 0 := by simp
        rw [hsum0] at hsq
        have hnorm0 : ‖ξ₀ n ω‖ = 0 := by nlinarith [norm_nonneg (ξ₀ n ω)]
        linarith
      simp [hempty]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
      have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
      have hsqrtpos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
      have hε' : 0 < ε / Real.sqrt (d : ℝ) := div_pos hε hsqrtpos
      have hsum : Tendsto (fun n ↦ ∑ i : Fin d,
          P.real {ω | ε / Real.sqrt (d : ℝ) < |X i n ω|}) atTop (𝓝 0) := by
        have := tendsto_finsetSum Finset.univ
          (fun i _ ↦ hcoord_tail i (ε / Real.sqrt (d : ℝ)) hε')
        simpa using this
      refine squeeze_zero' (Eventually.of_forall fun n ↦ measureReal_nonneg) ?_ hsum
      refine Eventually.of_forall fun n ↦ ?_
      calc P.real {ω | ε < ‖ξ₀ n ω‖}
          ≤ P.real (⋃ i : Fin d, {ω | ε / Real.sqrt (d : ℝ) < |X i n ω|}) := by
            refine measureReal_mono ?_
            intro ω hω
            rw [Set.mem_iUnion]
            exact exists_abs_coord_gt_div_sqrt hdpos hε hω
        _ ≤ ∑ i : Fin d, P.real {ω | ε / Real.sqrt (d : ℝ) < |X i n ω|} :=
            measureReal_iUnion_fintype_le _
  have hlintegral : Tendsto (fun n ↦ ∫⁻ ω, min ‖ξ₀ n ω‖ₑ 1 ∂P) atTop (𝓝 0) :=
    tendsto_lintegral_min_norm_of_tail hξ₀_meas htail
  refine ⟨hiid.measurable, hiid.iIndepFun_row, ?_⟩
  refine hlintegral.congr' ?_
  filter_upwards [hmain] with n hn
  obtain ⟨hm, _⟩ := hn
  have hξ₀ : ξ₀ n = ξ n ⟨0, hm⟩ := by simp [ξ₀, hm]
  have hconst : ∀ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P =
      ∫⁻ ω, min ‖ξ n ⟨0, hm⟩ ω‖ₑ 1 ∂P := fun j ↦
    lintegral_min_norm_eq_of_identDistrib (hiid.identDistrib n j ⟨0, hm⟩)
  have hsup : (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P) =
      ∫⁻ ω, min ‖ξ n ⟨0, hm⟩ ω‖ₑ 1 ∂P := by
    calc (⨆ j : Fin (m n), ∫⁻ ω, min ‖ξ n j ω‖ₑ 1 ∂P)
        = ⨆ _j : Fin (m n), ∫⁻ ω, min ‖ξ n ⟨0, hm⟩ ω‖ₑ 1 ∂P := iSup_congr hconst
      _ = ∫⁻ ω, min ‖ξ n ⟨0, hm⟩ ω‖ₑ 1 ∂P := by
          have : Nonempty (Fin (m n)) := ⟨⟨0, hm⟩⟩
          exact iSup_const
  rw [hξ₀, ← hsup]

end Kallenberg.Internal.InfinitelyDivisible
