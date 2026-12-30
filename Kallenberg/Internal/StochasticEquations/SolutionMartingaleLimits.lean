/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.FunctionalConvergence.ContinuousLimitTheorems
public import Kallenberg.LimitTheorems.StrongLaws
public import Mathlib.MeasureTheory.Constructions.Cylinders

/-! # Weak limits of solutions of martingale problems

The martingale property of the processes `M^f` passes to weak limits of laws on the path space, when
the processes are uniformly bounded and converge continuously. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-- A bounded continuous function with zero integral against all bounded continuous cylinder
functions measurable at time `s` has zero conditional expectation at time `s`. -/
private lemma condExp_eq_zero_of_cylinder_integral_eq_zero {d : ℕ}
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {g : C(ℝ≥0, Fin d → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) {s : ℝ≥0}
    (hcyl : ∀ (I : Finset (Set.Iic s)) (φ : (∀ _ : I, Fin d → ℝ) →ᵇ ℝ),
      ∫ x, g x * φ (fun i => x i.1) ∂Q = 0) :
    Q[g | evalFiltration (Fin d → ℝ) s] =ᵐ[Q] 0 := by
  classical
  obtain ⟨C, hC0, hC⟩ := hg_bdd
  let Xall : C(ℝ≥0, (Fin d → ℝ)) → (Set.Iic s → (Fin d → ℝ)) := fun x r => x r.1
  have hmeas_eval_T (r : Set.Iic s) : Measurable[evalFiltration (Fin d → ℝ) s]
      fun x : C(ℝ≥0, (Fin d → ℝ)) => x r.1 := by
    have hr : Measurable[evalFiltration (Fin d → ℝ) (r : ℝ≥0)]
        fun x : C(ℝ≥0, (Fin d → ℝ)) => x r :=
      measurable_eval_evalFiltration (d := d) (r : ℝ≥0)
    exact hr.mono ((evalFiltration (Fin d → ℝ)).mono r.2) le_rfl
  have hXall_meas : Measurable[evalFiltration (Fin d → ℝ) s, MeasurableSpace.pi] Xall := by
    rw [measurable_iff_comap_le]
    change (⨆ r : Set.Iic s, MeasurableSpace.comap (fun f : Set.Iic s → (Fin d → ℝ) => f r) inferInstance).comap Xall ≤
      evalFiltration (Fin d → ℝ) s
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun r => ?_
    rw [MeasurableSpace.comap_comp]
    exact (hmeas_eval_T r).comap_le
  have hcomap : MeasurableSpace.comap Xall inferInstance = evalFiltration (Fin d → ℝ) s := by
    apply le_antisymm
    · exact hXall_meas.comap_le
    · refine iSup₂_le fun r hr => ?_
      have hproj : Measurable[MeasurableSpace.pi] (fun f : Set.Iic s → (Fin d → ℝ) => f ⟨r, hr⟩) :=
        measurable_pi_apply _
      have h1 : MeasurableSpace.comap (fun x : C(ℝ≥0, (Fin d → ℝ)) => x r) inferInstance =
          MeasurableSpace.comap Xall
            (MeasurableSpace.comap (fun f : Set.Iic s → (Fin d → ℝ) => f ⟨r, hr⟩) inferInstance) := by
        rw [MeasurableSpace.comap_comp]
        rfl
      rw [h1]
      exact MeasurableSpace.comap_mono hproj.comap_le
  let Cyl : Set (Set C(ℝ≥0, (Fin d → ℝ))) :=
    Set.preimage Xall '' measurableCylinders (fun _ : Set.Iic s => (Fin d → ℝ))
  have hCpi : IsPiSystem Cyl := by
    rintro _ ⟨S, hS, rfl⟩ _ ⟨R, hR, rfl⟩ ⟨x, hx⟩
    refine ⟨S ∩ R, ?_, ?_⟩
    · exact isPiSystem_measurableCylinders (α := fun _ : Set.Iic s => (Fin d → ℝ)) S hS R hR ⟨Xall x, hx⟩
    · rw [Set.preimage_inter]
  have hCgen : MeasurableSpace.generateFrom Cyl = evalFiltration (Fin d → ℝ) s := by
    rw [← hcomap]
    have hg : MeasurableSpace.generateFrom (measurableCylinders (fun _ : Set.Iic s => (Fin d → ℝ))) =
        (inferInstance : MeasurableSpace (Set.Iic s → (Fin d → ℝ))) := generateFrom_measurableCylinders
    rw [← hg, MeasurableSpace.comap_generateFrom]
  let gp : C(ℝ≥0, (Fin d → ℝ)) → ℝ := fun x => max (g x) 0
  let gn : C(ℝ≥0, (Fin d → ℝ)) → ℝ := fun x => max (-g x) 0
  have hgp_meas : Measurable gp := hg_meas.max measurable_const
  have hgn_meas : Measurable gn := hg_meas.neg.max measurable_const
  have hgp_le : ∀ x, gp x ≤ C := fun x =>
    max_le (le_trans (le_abs_self _) (hC x)) hC0
  have hgn_le : ∀ x, gn x ≤ C := fun x =>
    max_le (le_trans (neg_le_abs _) (by simpa using hC x)) hC0
  let fp : C(ℝ≥0, (Fin d → ℝ)) → ℝ≥0∞ := fun x => ENNReal.ofReal (gp x)
  let fn : C(ℝ≥0, (Fin d → ℝ)) → ℝ≥0∞ := fun x => ENNReal.ofReal (gn x)
  have hfp_meas : Measurable fp := ENNReal.measurable_ofReal.comp hgp_meas
  have hfn_meas : Measurable fn := ENNReal.measurable_ofReal.comp hgn_meas
  have hfp_lin : ∫⁻ x, fp x ∂Q < ∞ := by
    calc ∫⁻ x, fp x ∂Q ≤ ∫⁻ _, ENNReal.ofReal C ∂Q :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hgp_le x)
      _ = ENNReal.ofReal C := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hfn_lin : ∫⁻ x, fn x ∂Q < ∞ := by
    calc ∫⁻ x, fn x ∂Q ≤ ∫⁻ _, ENNReal.ofReal C ∂Q :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hgn_le x)
      _ = ENNReal.ofReal C := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  let νp : Measure C(ℝ≥0, (Fin d → ℝ)) := Q.withDensity fp
  let νn : Measure C(ℝ≥0, (Fin d → ℝ)) := Q.withDensity fn
  have hνp_inst : IsFiniteMeasure νp := isFiniteMeasure_withDensity hfp_lin.ne
  have hνn_inst : IsFiniteMeasure νn := isFiniteMeasure_withDensity hfn_lin.ne
  have hcyl_eq : ∀ S ∈ Cyl, νp S = νn S := by
    intro S hS
    obtain ⟨D, hD, rfl⟩ := hS
    obtain ⟨I, B, hB, rfl⟩ := (mem_measurableCylinders D).mp hD
    let F : C(ℝ≥0, (Fin d → ℝ)) → (∀ i : I, (Fin d → ℝ)) := fun x i => x i.1
    have hF_cont : Continuous F := by
      refine continuous_pi fun i => ?_
      exact (continuous_eval (F := C(ℝ≥0, (Fin d → ℝ))) (X := ℝ≥0) (Y := (Fin d → ℝ))).comp
        (continuous_id.prodMk continuous_const)
    have hF_meas : Measurable F := hF_cont.measurable
    have hpre : Xall ⁻¹' cylinder I B = F ⁻¹' B := rfl
    rw [hpre]
    have hmap_eq : νp.map F = νn.map F := by
      refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := νp.map F) (ν := νn.map F) ?_
      intro φ
      have hφ_cont : Continuous fun x : C(ℝ≥0, (Fin d → ℝ)) => (φ : (∀ i : I, (Fin d → ℝ)) → ℝ) (F x) :=
        φ.continuous.comp hF_cont
      have hφ_bdd : ∀ x : C(ℝ≥0, (Fin d → ℝ)), |φ (F x)| ≤ ‖φ‖ := fun x =>
        φ.norm_coe_le_norm (F x)
      have hint_gp : Integrable (fun x : C(ℝ≥0, (Fin d → ℝ)) => φ (F x) * gp x) Q :=
        Integrable.of_bound (hφ_cont.measurable.mul hgp_meas).aestronglyMeasurable (‖φ‖ * C)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (hφ_bdd x) ?_ (abs_nonneg _) (norm_nonneg φ)
            rw [abs_of_nonneg (le_max_right _ _)]
            exact hgp_le x)
      have hint_gn : Integrable (fun x : C(ℝ≥0, (Fin d → ℝ)) => φ (F x) * gn x) Q :=
        Integrable.of_bound (hφ_cont.measurable.mul hgn_meas).aestronglyMeasurable (‖φ‖ * C)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (hφ_bdd x) ?_ (abs_nonneg _) (norm_nonneg φ)
            rw [abs_of_nonneg (le_max_right _ _)]
            exact hgn_le x)
      have hgdecomp : ∀ x, g x = gp x - gn x := by
        intro x
        dsimp [gp, gn]
        rcases le_total (g x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
          ring
        · have hneg : -g x ≤ 0 := neg_nonpos.mpr h
          rw [max_eq_left h, max_eq_right hneg]
          ring
      have hint_g : Integrable (fun x : C(ℝ≥0, (Fin d → ℝ)) => φ (F x) * g x) Q := by
        have hmeas_prod : Measurable fun x : C(ℝ≥0, (Fin d → ℝ)) => φ (F x) * g x :=
          hφ_cont.measurable.mul hg_meas
        refine Integrable.of_bound hmeas_prod.aestronglyMeasurable (‖φ‖ * C)
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul (hφ_bdd x) (hC x) (abs_nonneg _) (norm_nonneg φ))
      have hint_diff : ∫ x, φ (F x) * g x ∂Q =
          ∫ x, φ (F x) * gp x ∂Q - ∫ x, φ (F x) * gn x ∂Q := by
        rw [← integral_sub hint_gp hint_gn]
        apply integral_congr_ae
        filter_upwards with x
        rw [hgdecomp x, mul_sub]
      have hzero_g : ∫ x, φ (F x) * g x ∂Q = 0 := by
        have h := hcyl I φ
        have heq : (fun x : C(ℝ≥0, (Fin d → ℝ)) => g x * φ (fun i => x i.1)) =
            fun x => φ (F x) * g x := by
          funext x
          rw [mul_comm]
        rwa [heq] at h
      have hint_eq : ∫ x, φ (F x) * gp x ∂Q = ∫ x, φ (F x) * gn x ∂Q := by
        have h0 := hzero_g
        rw [hint_diff] at h0
        linarith
      calc ∫ y, (φ : (∀ i : I, (Fin d → ℝ)) → ℝ) y ∂(νp.map F)
          = ∫ x, φ (F x) ∂νp := by
            exact integral_map hF_meas.aemeasurable φ.continuous.aestronglyMeasurable
        _ = ∫ x, (fp x).toReal • φ (F x) ∂Q := by
            rw [integral_withDensity_eq_integral_toReal_smul hfp_meas
              (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
        _ = ∫ x, φ (F x) * gp x ∂Q := by
            apply integral_congr_ae
            filter_upwards with x
            rw [smul_eq_mul]
            have : (fp x).toReal = gp x := by
              dsimp [fp]
              exact ENNReal.toReal_ofReal (le_max_right _ _)
            rw [this, mul_comm]
        _ = ∫ x, φ (F x) * gn x ∂Q := hint_eq
        _ = ∫ x, (fn x).toReal • φ (F x) ∂Q := by
            apply integral_congr_ae
            filter_upwards with x
            rw [smul_eq_mul]
            have : (fn x).toReal = gn x := by
              dsimp [fn]
              exact ENNReal.toReal_ofReal (le_max_right _ _)
            rw [this, mul_comm]
        _ = ∫ x, φ (F x) ∂νn := by
            rw [integral_withDensity_eq_integral_toReal_smul hfn_meas
              (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
        _ = ∫ y, (φ : (∀ i : I, (Fin d → ℝ)) → ℝ) y ∂(νn.map F) := by
            exact (integral_map hF_meas.aemeasurable φ.continuous.aestronglyMeasurable).symm
    rw [← Measure.map_apply hF_meas hB, ← Measure.map_apply hF_meas hB, hmap_eq]
  have huniv : νp Set.univ = νn Set.univ := by
    have hmem : (Set.univ : Set C(ℝ≥0, (Fin d → ℝ))) ∈ Cyl := by
      refine ⟨Set.univ, ?_, ?_⟩
      · exact univ_mem_measurableCylinders (fun _ : Set.Iic s => (Fin d → ℝ))
      · rfl
    simpa using hcyl_eq Set.univ hmem
  have hforall : ∀ A, MeasurableSet[evalFiltration (Fin d → ℝ) s] A → νp A = νn A := by
    intro A hA
    exact ext_on_measurableSpace_of_generate_finite (μ := νp) (ν := νn)
      (m := evalFiltration (Fin d → ℝ) s) (inferInstance : MeasurableSpace C(ℝ≥0, (Fin d → ℝ))) Cyl hcyl_eq
      ((evalFiltration (Fin d → ℝ)).le s) hCgen.symm hCpi huniv hA
  have hg_int_glob : Integrable g Q :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hgp_int_glob : Integrable gp Q :=
    Integrable.of_bound hgp_meas.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hgp_le x)
  have hgn_int_glob : Integrable gn Q :=
    Integrable.of_bound hgn_meas.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]; exact hgn_le x)
  have hgdecomp : ∀ x, g x = gp x - gn x := by
    intro x
    dsimp [gp, gn]
    rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · have hneg : -g x ≤ 0 := neg_nonpos.mpr h
      rw [max_eq_left h, max_eq_right hneg]; ring
  have hg_eq_sets : ∀ A, MeasurableSet[evalFiltration (Fin d → ℝ) s] A → ∫ x in A, g x ∂Q = 0 := by
    intro A hA
    have hAm : MeasurableSet A := (evalFiltration (Fin d → ℝ)).le s A hA
    have hνeq : νp A = νn A := hforall A hA
    have hgp_int : Integrable gp (Q.restrict A) := hgp_int_glob.integrableOn
    have hgn_int : Integrable gn (Q.restrict A) := hgn_int_glob.integrableOn
    have hvνp : νp A = ENNReal.ofReal (∫ x in A, gp x ∂Q) := by
      change (Q.withDensity fp) A = _
      rw [withDensity_apply _ hAm]
      exact (ofReal_integral_eq_lintegral_ofReal (μ := Q.restrict A) hgp_int
        (ae_of_all _ fun x => le_max_right _ _)).symm
    have hvνn : νn A = ENNReal.ofReal (∫ x in A, gn x ∂Q) := by
      change (Q.withDensity fn) A = _
      rw [withDensity_apply _ hAm]
      exact (ofReal_integral_eq_lintegral_ofReal (μ := Q.restrict A) hgn_int
        (ae_of_all _ fun x => le_max_right _ _)).symm
    have hgp_nn : 0 ≤ ∫ x in A, gp x ∂Q :=
      setIntegral_nonneg hAm fun x _ => le_max_right _ _
    have hgn_nn : 0 ≤ ∫ x in A, gn x ∂Q :=
      setIntegral_nonneg hAm fun x _ => le_max_right _ _
    have hint_eq : ∫ x in A, gp x ∂Q = ∫ x in A, gn x ∂Q := by
      have h := congrArg ENNReal.toReal hνeq
      rw [hvνp, hvνn, ENNReal.toReal_ofReal hgp_nn, ENNReal.toReal_ofReal hgn_nn] at h
      exact h
    calc ∫ x in A, g x ∂Q
        = ∫ x in A, (gp x - gn x) ∂Q := by
          apply setIntegral_congr_fun hAm
          intro x _
          exact hgdecomp x
      _ = ∫ x in A, gp x ∂Q - ∫ x in A, gn x ∂Q := integral_sub hgp_int hgn_int
      _ = 0 := sub_eq_zero.mpr hint_eq
  have hm : evalFiltration (Fin d → ℝ) s ≤ (inferInstance : MeasurableSpace C(ℝ≥0, (Fin d → ℝ))) :=
    (evalFiltration (Fin d → ℝ)).le s
  have h0 := ae_eq_condExp_of_forall_setIntegral_eq (μ := Q) hm
    (f := g) (g := fun _ : C(ℝ≥0, (Fin d → ℝ)) => (0 : ℝ)) hg_int_glob
    (fun A _ _ => integrableOn_zero)
    (fun A hA _ => by rw [hg_eq_sets A hA]; simp)
    aestronglyMeasurable_const
  exact h0.symm

/-- If a sequence of real random variables converges in distribution and is uniformly bounded, its
expectations converge. -/
private lemma tendsto_integral_of_tendstoInDistribution_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {Qn : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (Qn n)]
    {Gseq : ℕ → Ω → ℝ} {G : Ω → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hconv : TendstoInDistribution Gseq atTop G Qn Q)
    (hbound : ∀ n x, |Gseq n x| ≤ M) (hboundG : ∀ x, |G x| ≤ M) :
    Tendsto (fun n => ∫ x, Gseq n x ∂Qn n) atTop (𝓝 (∫ x, G x ∂Q)) := by
  let g : ℝ → ℝ := fun x => max (-M) (min x M)
  have hgc : Continuous g := (continuous_const : Continuous fun _ : ℝ => -M).max (continuous_id.min continuous_const)
  have hgb : ∀ x, |g x| ≤ M := by
    intro x
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  let G0 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc M hgb
  have hconv_int := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hconv.forall_aemeasurable hconv.aemeasurable_limit).1 hconv G0
  have hg_eq : ∀ y : ℝ, |y| ≤ M → g y = y := by
    intro y hy
    rw [abs_le] at hy
    dsimp [g]
    rw [min_eq_left hy.2, max_eq_right hy.1]
  have h1 : (fun n => ∫ x, Gseq n x ∂Qn n) =
      fun n => ∫ x, G0 (Gseq n x) ∂Qn n := by
    funext n
    apply integral_congr_ae
    filter_upwards with x
    exact (hg_eq (Gseq n x) (hbound n x)).symm
  have h2 : ∫ x, G x ∂Q = ∫ x, G0 (G x) ∂Q := by
    apply integral_congr_ae
    filter_upwards with x
    exact (hg_eq (G x) (hboundG x)).symm
  rw [h1, h2]
  exact hconv_int

/-- A weak limit of martingales solving bounded martingale problems solves the limit martingale
problem. -/
theorem martingale_of_tendsto {d : ℕ}
    {a : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℕ → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    {a₀ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b₀ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (ha : IsProgressiveFunctional a₀) (hb : IsProgressiveFunctional b₀)
    (han : ∀ n, IsProgressiveFunctional (a n)) (hbn : ∀ n, IsProgressiveFunctional (b n))
    {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    {Qn : ℕ → Measure C(ℝ≥0, Fin d → ℝ)} [∀ n, IsProbabilityMeasure (Qn n)]
    (hconv : TendstoInDistribution (fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x) atTop
      (fun x : C(ℝ≥0, Fin d → ℝ) => x) Qn Q)
    (hmart : ∀ n, ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      Martingale (martingaleProblemProcess (a n) (b n) f) (evalFiltration (Fin d → ℝ)) (Qn n))
    (hMlim : ∀ f ∈ smoothCompactSupport (Fin d → ℝ), ∀ t : ℝ≥0,
      ∀ (xn : ℕ → C(ℝ≥0, Fin d → ℝ)) (x : C(ℝ≥0, Fin d → ℝ)),
        Tendsto xn atTop (𝓝 x) →
          Tendsto (fun n => martingaleProblemProcess (a n) (b n) f t (xn n)) atTop
            (𝓝 (martingaleProblemProcess a₀ b₀ f t x)))
    (hMbound : ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (t : ℝ≥0) (x : C(ℝ≥0, Fin d → ℝ)),
        |martingaleProblemProcess (a n) (b n) f t x| ≤ C * (1 + (t : ℝ)) ∧
          |martingaleProblemProcess a₀ b₀ f t x| ≤ C * (1 + (t : ℝ))) :
    ∀ f ∈ smoothCompactSupport (Fin d → ℝ),
      Martingale (martingaleProblemProcess a₀ b₀ f) (evalFiltration (Fin d → ℝ)) Q := by
  intro f hf
  have hf2 : ContDiff ℝ 2 (f : (Fin d → ℝ) → ℝ) := contDiff_two_of_mem_smoothCompactSupport hf
  have hMs : ∀ (t : ℝ≥0), StronglyMeasurable[evalFiltration (Fin d → ℝ) t]
      (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f t x) := fun t =>
    (isStronglyProgressive_martingaleProblemProcess ha hb hf2).stronglyAdapted t
  have hMmeas : ∀ (t : ℝ≥0), Measurable
      (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f t x) := fun t =>
    (hMs t).measurable.mono ((evalFiltration (Fin d → ℝ)).le t) le_rfl
  have hMn_prog : ∀ (n : ℕ) (t : ℝ≥0), StronglyMeasurable[evalFiltration (Fin d → ℝ) t]
      (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess (a n) (b n) f t x) := fun n t =>
    (isStronglyProgressive_martingaleProblemProcess (han n) (hbn n) hf2).stronglyAdapted t
  have hMn_meas : ∀ (n : ℕ) (t : ℝ≥0), Measurable
      (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess (a n) (b n) f t x) := fun n t =>
    (hMn_prog n t).measurable.mono ((evalFiltration (Fin d → ℝ)).le t) le_rfl
  refine ⟨(isStronglyProgressive_martingaleProblemProcess ha hb hf2).stronglyAdapted, ?_⟩
  intro s t hst
  obtain ⟨C, hC0, hCbdd⟩ := hMbound f hf
  have hmQ : evalFiltration (Fin d → ℝ) s ≤ (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) :=
    (evalFiltration (Fin d → ℝ)).le s
  have hMt_int : Integrable (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f t x) Q :=
    Integrable.of_bound (hMmeas t).aestronglyMeasurable (C * (1 + (t : ℝ)))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (hCbdd 0 t x).2)
  have hMs_int : Integrable (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f s x) Q :=
    Integrable.of_bound (hMmeas s).aestronglyMeasurable (C * (1 + (s : ℝ)))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact (hCbdd 0 s x).2)
  have hzero_cond : Q[(fun x : C(ℝ≥0, Fin d → ℝ) =>
      martingaleProblemProcess a₀ b₀ f t x - martingaleProblemProcess a₀ b₀ f s x) |
        evalFiltration (Fin d → ℝ) s] =ᵐ[Q] 0 := by
    refine condExp_eq_zero_of_cylinder_integral_eq_zero
      (g := fun x : C(ℝ≥0, Fin d → ℝ) =>
        martingaleProblemProcess a₀ b₀ f t x - martingaleProblemProcess a₀ b₀ f s x)
      ((hMmeas t).sub (hMmeas s))
      ⟨2 * C * (1 + (t : ℝ)), by nlinarith [hC0, NNReal.coe_nonneg t],
        fun x => by
          rw [abs_le]
          have h1 := abs_le.mp ((hCbdd 0 t x).2)
          have h2 := abs_le.mp ((hCbdd 0 s x).2)
          have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
          have hCs : C * (1 + (s : ℝ)) ≤ C * (1 + (t : ℝ)) := by
            nlinarith [hC0, hstR]
          constructor <;> linarith⟩ ?_
    intro I φ
    let F : C(ℝ≥0, Fin d → ℝ) → (∀ i : I, Fin d → ℝ) := fun x i => x i.1
    have hF_cont : Continuous F := by
      refine continuous_pi fun i => ?_
      exact (continuous_eval (F := C(ℝ≥0, Fin d → ℝ)) (X := ℝ≥0) (Y := Fin d → ℝ)).comp
        (continuous_id.prodMk continuous_const)
    let h : C(ℝ≥0, Fin d → ℝ) → ℝ := fun x => φ (F x)
    have hh_cont : Continuous h := φ.continuous.comp hF_cont
    have hh_bdd : ∀ x, |h x| ≤ ‖φ‖ := fun x => φ.norm_coe_le_norm (F x)
    have hh_meas_ex : Measurable[evalFiltration (Fin d → ℝ) s] h := by
      have hF_meas : Measurable[evalFiltration (Fin d → ℝ) s, MeasurableSpace.pi] F := by
        rw [measurable_iff_comap_le]
        change (⨆ i : I, MeasurableSpace.comap (fun g : (∀ i : I, Fin d → ℝ) => g i) inferInstance).comap F ≤
          evalFiltration (Fin d → ℝ) s
        rw [MeasurableSpace.comap_iSup]
        refine iSup_le fun i => ?_
        rw [MeasurableSpace.comap_comp]
        have hri : Measurable[evalFiltration (Fin d → ℝ) s]
            fun x : C(ℝ≥0, Fin d → ℝ) => x i.1 := by
          have h1 := measurable_eval_evalFiltration (d := d)
            ((i.1 : Set.Iic s) : ℝ≥0)
          exact h1.mono ((evalFiltration (Fin d → ℝ)).mono (i.1 : Set.Iic s).2) le_rfl
        exact hri.comap_le
      exact φ.continuous.measurable.comp hF_meas
    have hh_meas : Measurable h := (hh_meas_ex.mono ((evalFiltration (Fin d → ℝ)).le s) le_rfl)
    let Fseq : ℕ → C(ℝ≥0, Fin d → ℝ) → ℝ := fun n x =>
      (martingaleProblemProcess (a n) (b n) f t x -
        martingaleProblemProcess (a n) (b n) f s x) * h x
    let Flim : C(ℝ≥0, Fin d → ℝ) → ℝ := fun x =>
      (martingaleProblemProcess a₀ b₀ f t x -
        martingaleProblemProcess a₀ b₀ f s x) * h x
    have hFseq_meas : ∀ n, Measurable (Fseq n) := fun n =>
      (((hMn_meas n t).sub (hMn_meas n s)).mul hh_meas)
    have hFlim_meas : Measurable Flim := ((hMmeas t).sub (hMmeas s)).mul hh_meas
    have hbound_seq : ∀ n x, |Fseq n x| ≤ 2 * C * (1 + (t : ℝ)) * ‖φ‖ := by
      intro n x
      dsimp [Fseq]
      rw [abs_mul]
      have h1 := abs_le.mp ((hCbdd n t x).1)
      have h2 := abs_le.mp ((hCbdd n s x).1)
      have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      have hCs : C * (1 + (s : ℝ)) ≤ C * (1 + (t : ℝ)) := by
        nlinarith [hC0, hstR]
      have hdiff : |martingaleProblemProcess (a n) (b n) f t x -
          martingaleProblemProcess (a n) (b n) f s x| ≤ 2 * C * (1 + (t : ℝ)) := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul hdiff (hh_bdd x) (abs_nonneg _) (by nlinarith [hC0, NNReal.coe_nonneg t])
    have hbound_lim : ∀ x, |Flim x| ≤ 2 * C * (1 + (t : ℝ)) * ‖φ‖ := by
      intro x
      dsimp [Flim]
      rw [abs_mul]
      have h1 := abs_le.mp ((hCbdd 0 t x).2)
      have h2 := abs_le.mp ((hCbdd 0 s x).2)
      have hstR : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
      have hCs : C * (1 + (s : ℝ)) ≤ C * (1 + (t : ℝ)) := by
        nlinarith [hC0, hstR]
      have hdiff : |martingaleProblemProcess a₀ b₀ f t x -
          martingaleProblemProcess a₀ b₀ f s x| ≤ 2 * C * (1 + (t : ℝ)) := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul hdiff (hh_bdd x) (abs_nonneg _) (by nlinarith [hC0, NNReal.coe_nonneg t])
    have hseq : ∀ (xn : ℕ → C(ℝ≥0, Fin d → ℝ)) (z : C(ℝ≥0, Fin d → ℝ)),
        z ∈ Set.univ → Tendsto xn atTop (𝓝 z) →
          Tendsto (fun n => Fseq n (xn n)) atTop (𝓝 (Flim z)) := by
      intro xn z _ hx
      have h1 := hMlim f hf t xn z hx
      have h2 := hMlim f hf s xn z hx
      have hφseq : Tendsto (fun n => h (xn n)) atTop (𝓝 (h z)) :=
        hh_cont.continuousAt.tendsto.comp hx
      simpa [Fseq, Flim] using (h1.sub h2).mul hφseq
    have hdist : TendstoInDistribution Fseq atTop Flim Qn Q := by
      let _ : MetricSpace C(ℝ≥0, Fin d → ℝ) := TopologicalSpace.metrizableSpaceMetric _
      have h := Kallenberg.continuousMapping_varying
        (X := fun (_ : ℕ) (x : C(ℝ≥0, Fin d → ℝ)) => x)
        (Z := fun x : C(ℝ≥0, Fin d → ℝ) => x)
        (fun _ => measurable_id) measurable_id Fseq Flim hFseq_meas hFlim_meas
        Set.univ MeasurableSet.univ hseq hconv (ae_of_all _ fun _ => Set.mem_univ _)
      simpa [Function.comp_def] using h
    have hint_lim := tendsto_integral_of_tendstoInDistribution_of_abs_le
      (Q := Q) (Qn := Qn) (Gseq := Fseq) (G := Flim)
      (M := 2 * C * (1 + (t : ℝ)) * ‖φ‖) (by positivity) hdist hbound_seq hbound_lim
    have hzero_n : ∀ n, ∫ x, Fseq n x ∂Qn n = 0 := by
      intro n
      let Mn : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → ℝ := fun u x => martingaleProblemProcess (a n) (b n) f u x
      have hm := hmart n f hf
      have hint_t : Integrable (fun x => Mn t x) (Qn n) := hm.integrable t
      have hint_s : Integrable (fun x => Mn s x) (Qn n) := hm.integrable s
      have hprod_t : Integrable (fun x => Mn t x * h x) (Qn n) := by
        refine Integrable.of_bound ((hMn_meas n t).mul hh_meas).aestronglyMeasurable
          (C * (1 + (t : ℝ)) * ‖φ‖) (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            have hb := abs_le.mpr (abs_le.mp ((hCbdd n t x).1))
            refine mul_le_mul hb (hh_bdd x) (abs_nonneg _) (by nlinarith [hC0, NNReal.coe_nonneg t])
            )
      have hprod_s : Integrable (fun x => Mn s x * h x) (Qn n) := by
        refine Integrable.of_bound ((hMn_meas n s).mul hh_meas).aestronglyMeasurable
          (C * (1 + (s : ℝ)) * ‖φ‖) (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_mul]
            have hb := abs_le.mpr (abs_le.mp ((hCbdd n s x).1))
            refine mul_le_mul hb (hh_bdd x) (abs_nonneg _) (by nlinarith [hC0, NNReal.coe_nonneg s])
            )
      have hpull := condExp_mul_of_aestronglyMeasurable_right (μ := Qn n)
        (m := evalFiltration (Fin d → ℝ) s)
        (f := fun x => Mn t x) (g := h)
        (hh_meas_ex.aestronglyMeasurable) ?_ hint_t
      · -- hpull
        have hMt_eq : ∫ x, Mn t x * h x ∂Qn n = ∫ x, Mn s x * h x ∂Qn n := by
          calc ∫ x, Mn t x * h x ∂Qn n
              = ∫ x, (Qn n)[fun x => Mn t x * h x | evalFiltration (Fin d → ℝ) s] x ∂Qn n := by
                rw [integral_condExp hmQ]
            _ = ∫ x, ((Qn n)[fun x => Mn t x | evalFiltration (Fin d → ℝ) s] x * h x) ∂Qn n := by
                apply integral_congr_ae
                filter_upwards [hpull] with x hx
                have hpi : ((fun x : C(ℝ≥0, Fin d → ℝ) => Mn t x) * h) =
                    (fun x => Mn t x * h x) := rfl
                simpa only [Pi.mul_apply, hpi] using hx
            _ = ∫ x, Mn s x * h x ∂Qn n := by
                apply integral_congr_ae
                filter_upwards [hm.condExp_ae_eq hst] with x hx
                rw [hx]
        change ∫ x, (Mn t x - Mn s x) * h x ∂Qn n = 0
        calc ∫ x, (Mn t x - Mn s x) * h x ∂Qn n
            = ∫ x, (Mn t x * h x - Mn s x * h x) ∂Qn n := by
              apply integral_congr_ae
              filter_upwards with x
              ring
          _ = ∫ x, Mn t x * h x ∂Qn n - ∫ x, Mn s x * h x ∂Qn n := integral_sub hprod_t hprod_s
          _ = 0 := by rw [hMt_eq, sub_self]
      · exact hprod_t
    have hzero_lim : ∫ x, Flim x ∂Q = 0 := by
      have hT := hint_lim
      have hconst : (fun n => (0 : ℝ)) = fun n => ∫ x, Fseq n x ∂Qn n := by
        funext n; exact (hzero_n n).symm
      rw [← hconst] at hT
      exact tendsto_nhds_unique hT tendsto_const_nhds
    have hcyl_lim : ∫ x, (martingaleProblemProcess a₀ b₀ f t x -
        martingaleProblemProcess a₀ b₀ f s x) * φ (fun i => x i.1) ∂Q = 0 := by
      have : ∫ x, Flim x ∂Q = ∫ x, (martingaleProblemProcess a₀ b₀ f t x -
          martingaleProblemProcess a₀ b₀ f s x) * φ (fun i => x i.1) ∂Q := rfl
      rwa [this] at hzero_lim
    exact hcyl_lim
  have hsubae := condExp_sub hMt_int hMs_int (evalFiltration (Fin d → ℝ) s)
  have hMs_cond := condExp_of_stronglyMeasurable hmQ (hMs s) hMs_int
  have hzero_cond' : Q[(fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f t x) -
      (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f s x) |
        evalFiltration (Fin d → ℝ) s] =ᵐ[Q] 0 := by
    have hpi : ((fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f t x) -
        (fun x : C(ℝ≥0, Fin d → ℝ) => martingaleProblemProcess a₀ b₀ f s x)) =
        (fun x => martingaleProblemProcess a₀ b₀ f t x - martingaleProblemProcess a₀ b₀ f s x) := rfl
    simpa only [hpi] using hzero_cond
  filter_upwards [hzero_cond', hsubae] with x h1 h2
  rw [h2] at h1
  rw [hMs_cond] at h1
  exact sub_eq_zero.mp h1

end Kallenberg.Internal.StochasticEquations
