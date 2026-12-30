/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.StableProcessCharacteristics
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.LevyProcesses.StableLevyMeasures
public import Kallenberg.Internal.JumpProcess.Points

/-! # Stable subordinators, and the drift of weakly stable processes

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex Kallenberg.Internal.InfinitelyDivisible
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction

namespace Kallenberg.Internal.LevyProcesses

private lemma multivariateGaussian_zero_eq_dirac :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ) =
      Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext u
  rw [ProbabilityTheory.charFun_multivariateGaussian (Matrix.PosSemidef.zero (n := Fin 1)),
    charFun_dirac]
  simp

private lemma integrableOn_id_unit_ball_of_lintegral {ν : Measure (EuclideanSpace ℝ (Fin 1))}
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      {x | ‖x‖ ≤ 1} ν := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 1}
  have hSmeas : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hmin := (Kallenberg.Internal.InfinitelyDivisible.node_integrable_min_norm_one hνint).mono_measure
    (Measure.restrict_le_self (μ := ν) (s := S))
  have hnorm : Integrable (fun x : EuclideanSpace ℝ (Fin 1) => ‖x‖) (ν.restrict S) := by
    refine Integrable.congr hmin ?_
    filter_upwards [ae_restrict_mem hSmeas] with x hx
    simp only [S, Set.mem_ofPred_eq] at hx
    exact min_eq_left hx
  have hmeas : AEStronglyMeasurable (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ν.restrict S) := continuous_id.aestronglyMeasurable
  exact (integrable_norm_iff hmeas).mp (by simpa [Function.comp_def] using hnorm)

private lemma setIntegral_coord_nonneg_of_support
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} {A : Set (EuclideanSpace ℝ (Fin 1))}
    (hμ : μ (nonnegOrthant 1)ᶜ = 0)
    (hf : IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) A μ) :
    0 ≤ (∫ x in A, x ∂μ) 0 := by
  have hcoord : (∫ x in A, x ∂μ) 0 = ∫ x in A, x 0 ∂μ := by
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj (0 : Fin 1)) hf
    simpa [EuclideanSpace.coe_proj] using h.symm
  rw [hcoord]
  refine integral_nonneg_of_ae ?_
  have hsupp : ∀ᵐ x ∂μ, x ∈ nonnegOrthant 1 := by
    rw [ae_iff]
    change μ (nonnegOrthant 1)ᶜ = 0
    exact hμ
  filter_upwards [ae_restrict_of_ae hsupp] with x hx
  exact hx 0

private lemma inner_coordinate_one (u x : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ u x = u 0 * x 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  ring

private lemma laplaceTransform_eq_and_support_of_hasCharacteristics
    {μ : Measure (EuclideanSpace ℝ (Fin 1))}
    {T : LevyTriple 1} (hT : HasCharacteristics μ T)
    (hcov : T.cov = 0) (hlevy_compl : T.levy (nonnegOrthant 1)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂T.levy < ∞)
    {dE : EuclideanSpace ℝ (Fin 1)} (hdE : dE ∈ nonnegOrthant 1)
    (hdrift : T.drift = dE + ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ nonnegOrthant 1) :
    laplaceTransform μ u =
        Real.exp (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) ∧
      μ (nonnegOrthant 1)ᶜ = 0 := by
  classical
  rcases hT with ⟨Ω, mΩ, P, ζ, Z, η, hP, hζlaw, hη, _hindep, hZcomp, hLaw⟩
  have hζ0 : ∀ᵐ ω ∂P, ζ ω = 0 := by
    have hlaw' : HasLaw ζ (Measure.dirac 0) P := by
      simpa [hcov, multivariateGaussian_zero_eq_dirac] using hζlaw
    exact hlaw'.ae_eq_of_dirac
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | (1 : ℝ) < ‖x‖}
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 1}
  let e : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
  let A : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n => {x | e n < ‖x‖ ∧ ‖x‖ ≤ 1}
  let C : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n => A n ∪ B
  let Sm : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun n => {x | ‖x‖ ≤ e n}
  have hBmeas : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hSmeas : MeasurableSet S :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hCmeas : ∀ n, MeasurableSet (C n) := fun n => (hAmeas n).union hBmeas
  have hSmmeas : ∀ n, MeasurableSet (Sm n) := fun n =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  have he_pos : ∀ n : ℕ, 0 < e n := fun n => by
    dsimp [e]
    positivity
  have he_le_one : ∀ n : ℕ, e n ≤ 1 := fun n => by
    dsimp [e]
    rw [div_le_iff₀ (by positivity)]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hBfin : T.levy B ≠ ∞ := levy_measure_gt_one_ne_top T.isLevyMeasure
  have hAfin : ∀ n, T.levy (A n) ≠ ∞ := fun n =>
    levy_measure_annulus_ne_top T.isLevyMeasure (he_pos n)
  have hCfin : ∀ n, T.levy (C n) ≠ ∞ := fun n => by
    have hle : T.levy (C n) ≤ T.levy (A n) + T.levy B := measure_union_le _ _
    have hlt : T.levy (C n) < ∞ :=
      lt_of_le_of_lt hle
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (hAfin n), lt_top_iff_ne_top.mpr hBfin⟩)
    exact hlt.ne
  let L : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => ∫ x in B, x ∂η ω
  have hLint : ∀ᵐ ω ∂P, IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      B (η ω) :=
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hBmeas hBfin measurable_id 0).2.1
  have hLmeas : AEMeasurable L P :=
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hBmeas hBfin measurable_id 0).1
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω =>
    (∫ x in A n, x ∂η ω) - (∫ x in A n, x ∂T.levy)
  let YC : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω => ∫ x in C n, x ∂η ω
  let W : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => T.drift + Z ω + L ω
  let Wn : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun n ω => T.drift + Y n ω + L ω
  have hCint : ∀ n, ∀ᵐ ω ∂P,
      IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (C n) (η ω) :=
    fun n => (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη (hCmeas n) (hCfin n)
      measurable_id 0).2.1
  have hCmeas_eta : ∀ n, AEMeasurable (YC n) P := fun n =>
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη (hCmeas n) (hCfin n) measurable_id 0).1
  have hAint : ∀ n, ∀ᵐ ω ∂P,
      IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (A n) (η ω) :=
    fun n => (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη (hAmeas n) (hAfin n)
      measurable_id 0).2.1
  have hAmeas_eta : ∀ n, AEMeasurable (fun ω => ∫ x in A n, x ∂η ω) P := fun n =>
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη (hAmeas n) (hAfin n) measurable_id 0).1
  have hWn_meas : ∀ n, AEMeasurable (Wn n) P := by
    intro n
    have hconstA : AEMeasurable (fun _ : Ω => ∫ x in A n, x ∂T.levy) P := aemeasurable_const
    have hdiff : AEMeasurable (fun ω => (∫ x in A n, x ∂η ω) -
        (∫ x in A n, x ∂T.levy)) P := (hAmeas_eta n).sub hconstA
    have hconstDrift : AEMeasurable (fun _ : Ω => T.drift) P := aemeasurable_const
    exact (hconstDrift.add hdiff).add hLmeas
  have hZ_aemeas : AEMeasurable Z P := hZcomp.1.aestronglyMeasurable.aemeasurable
  have hW_meas : AEMeasurable W P := (aemeasurable_const.add hZ_aemeas).add hLmeas
  -- convergence of the annulus compensated integrals to `Z`
  have he_tendsto : Tendsto e atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall he_pos⟩
    have h : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact h
  have hY_eLp : Tendsto (fun n => eLpNorm (Y n - Z) 2 P) atTop (𝓝 0) := by
    have h := hZcomp.2.comp he_tendsto
    refine h.congr' (Eventually.of_forall fun n => ?_)
    apply eLpNorm_congr_ae
    filter_upwards with ω
    dsimp [Y, A, e]
  have hTIMY : TendstoInMeasure P Y atTop Z :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hY_eLp
  have hTIMW : TendstoInMeasure P Wn atTop W := by
    refine fun ε hε => ?_
    have h := hTIMY ε hε
    refine h.congr' (Eventually.of_forall fun n => ?_)
    apply measure_congr
    filter_upwards with ω
    have hdiff : Wn n ω - W ω = Y n ω - Z ω := by
      dsimp [Wn, W]
      abel
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hdiff]
  -- decomposition of `Wn`
  have hηsupp : ∀ᵐ ω ∂P, η ω (nonnegOrthant 1)ᶜ = 0 :=
    Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hη
      ((Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl)
      hlevy_compl
  have hABdisj : ∀ n, Disjoint (A n) B := by
    intro n
    rw [Set.disjoint_left]
    intro x hxA hxB
    exact (not_lt_of_ge hxA.2) hxB
  have hSmAdisj : ∀ n, Disjoint (Sm n) (A n) := by
    intro n
    rw [Set.disjoint_left]
    intro x hxS hxA
    exact (not_lt_of_ge hxS) hxA.1
  have hSmAunion : ∀ n, Sm n ∪ A n = S := by
    intro n
    ext x
    simp only [Sm, A, S, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact le_trans h (he_le_one n)
      · exact h
    · intro hx
      by_cases hle : ‖x‖ ≤ e n
      · exact Or.inl hle
      · exact Or.inr ⟨lt_of_not_ge hle, hx⟩
  have hS_int : IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) S T.levy :=
    integrableOn_id_unit_ball_of_lintegral hνint
  have hSm_int : ∀ n, IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Sm n) T.levy := fun n => hS_int.mono_set (by
    intro x hx
    exact le_trans hx (he_le_one n))
  have hA_int : ∀ n, IntegrableOn (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (A n) T.levy := fun n => hS_int.mono_set (fun x hx => hx.2)
  have hWn_decomp : ∀ n, ∀ᵐ ω ∂P,
      Wn n ω = (dE + ∫ x in Sm n, x ∂T.levy) + YC n ω := by
    intro n
    filter_upwards [hAint n, hLint] with ω hAω hBω
    have hηunion : YC n ω = (∫ x in A n, x ∂η ω) + L ω := by
      dsimp [YC, L, C]
      exact setIntegral_union (hABdisj n) hBmeas hAω hBω
    have hνunion : ∫ x in S, x ∂T.levy =
        (∫ x in Sm n, x ∂T.levy) + (∫ x in A n, x ∂T.levy) := by
      rw [← hSmAunion n]
      exact setIntegral_union (hSmAdisj n) (hAmeas n) (hSm_int n) (hA_int n)
    dsimp [Wn, Y]
    rw [hηunion, hdrift, hνunion]
    abel
  -- nonnegativity of `Wn` and `W`
  have hWn_mem : ∀ n, ∀ᵐ ω ∂P, Wn n ω ∈ nonnegOrthant 1 := by
    intro n
    filter_upwards [hWn_decomp n, hηsupp, hCint n] with ω hdecomp hηω hCω
    rw [hdecomp]
    have h1 : (∫ x in Sm n, x ∂T.levy) ∈ nonnegOrthant 1 := by
      intro i
      fin_cases i
      exact setIntegral_coord_nonneg_of_support hlevy_compl (hSm_int n)
    have h2 : YC n ω ∈ nonnegOrthant 1 := by
      intro i
      fin_cases i
      dsimp [YC]
      exact setIntegral_coord_nonneg_of_support hηω hCω
    exact add_mem_nonnegOrthant (add_mem_nonnegOrthant hdE h1) h2
  have hW_mem : ∀ᵐ ω ∂P, W ω ∈ nonnegOrthant 1 := by
    obtain ⟨ns, hns, hconv⟩ := hTIMW.exists_seq_tendsto_ae
    have hall : ∀ᵐ ω ∂P, ∀ n, Wn n ω ∈ nonnegOrthant 1 := ae_all_iff.mpr hWn_mem
    have hclosed : IsClosed (nonnegOrthant 1) :=
      Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)
    filter_upwards [hall, hconv] with ω hω hconvω
    exact hclosed.mem_of_tendsto hconvω (Eventually.of_forall fun i => hω (ns i))
  have hLawW : HasLaw W μ P := by
    refine hLaw.congr ?_
    filter_upwards [hζ0] with ω hζ
    simp [W, L, B, hζ]
  have hμsupp : μ (nonnegOrthant 1)ᶜ = 0 := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x ∉ nonnegOrthant 1} := by
      change MeasurableSet (nonnegOrthant 1)ᶜ
      exact (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
    have hmeas_eq := hLawW.measure_eq (p := fun x => x ∉ nonnegOrthant 1) hset
    have hzero : P {ω | W ω ∉ nonnegOrthant 1} = 0 := by
      rw [ae_iff] at hW_mem
      exact hW_mem
    change μ {x | x ∉ nonnegOrthant 1} = 0
    rw [← hmeas_eq]
    exact hzero
  -- bounded continuous test equal to the Laplace integrand on the orthant
  have hu0 : 0 ≤ u 0 := hu 0
  let g : EuclideanSpace ℝ (Fin 1) →ᵇ ℝ :=
    { toFun := fun x => Real.exp (-(u 0) * max (x 0) 0)
      continuous_toFun := by fun_prop
      map_bounded' := ⟨2, fun x y => by
        have hxpos : 0 < Real.exp (-(u 0) * max (x 0) 0) := Real.exp_pos _
        have hypos : 0 < Real.exp (-(u 0) * max (y 0) 0) := Real.exp_pos _
        have hxle : Real.exp (-(u 0) * max (x 0) 0) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hmx : 0 ≤ max (x 0) 0 := le_max_right _ _
          nlinarith
        have hyle : Real.exp (-(u 0) * max (y 0) 0) ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have hmy : 0 ≤ max (y 0) 0 := le_max_right _ _
          nlinarith
        rw [Real.dist_eq]
        calc |Real.exp (-(u 0) * max (x 0) 0) - Real.exp (-(u 0) * max (y 0) 0)|
            ≤ |Real.exp (-(u 0) * max (x 0) 0)| +
                |Real.exp (-(u 0) * max (y 0) 0)| := abs_sub _ _
          _ = Real.exp (-(u 0) * max (x 0) 0) +
                Real.exp (-(u 0) * max (y 0) 0) := by
              rw [abs_of_pos hxpos, abs_of_pos hypos]
          _ ≤ 2 := by linarith
        ⟩ }
  have hg_eq (x : EuclideanSpace ℝ (Fin 1)) (hx : x ∈ nonnegOrthant 1) :
      g x = Real.exp (-inner ℝ u x) := by
    have hx0 : 0 ≤ x 0 := hx 0
    have hmax : max (x 0) 0 = x 0 := max_eq_left hx0
    simp only [g, BoundedContinuousFunction.coe_mk]
    rw [hmax, inner_coordinate_one]
    congr 1
    ring
  have hg_eq_W : ∀ᵐ ω ∂P, g (W ω) = Real.exp (-inner ℝ u (W ω)) := by
    filter_upwards [hW_mem] with ω hω
    exact hg_eq (W ω) hω
  have hg_eq_Wn : ∀ n, ∀ᵐ ω ∂P, g (Wn n ω) = Real.exp (-inner ℝ u (Wn n ω)) := by
    intro n
    filter_upwards [hWn_mem n] with ω hω
    exact hg_eq (Wn n ω) hω
  -- convergence of integrals of `g`
  have hTID := hTIMW.tendstoInDistribution hWn_meas
  have hTendG : Tendsto (fun n => ∫ ω, g (Wn n ω) ∂P) atTop
      (𝓝 (∫ ω, g (W ω) ∂P)) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hWn_meas hW_meas).mp hTID g
  -- compute the Laplace transform of `Wn`
  have hLaplaceWn : ∀ n, ∫ ω, Real.exp (-inner ℝ u (Wn n ω)) ∂P =
      Real.exp (-inner ℝ u dE - ∫ x in Sm n, inner ℝ u x ∂T.levy +
        ∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) := by
    intro n
    let ρ : Measure (EuclideanSpace ℝ (Fin 1)) := T.levy.restrict (C n)
    let instFiniteMeasureRestrict : IsFiniteMeasure ρ := ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_top_iff_ne_top.mpr (hCfin n)⟩
    have hρsupp : ∀ᵐ x ∂ρ, x ∈ nonnegOrthant 1 := by
      have hνsupp_ae : ∀ᵐ x ∂T.levy, x ∈ nonnegOrthant 1 := by
        rw [ae_iff]
        change T.levy (nonnegOrthant 1)ᶜ = 0
        exact hlevy_compl
      exact ae_restrict_of_ae hνsupp_ae
    have hLawYC : HasLaw (YC n) ρ.compoundPoisson P := by
      have h := Kallenberg.Internal.InfinitelyDivisible.hasLaw_poissonIntegral_compoundPoisson
        Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη (hCmeas n) (hCfin n) measurable_id
      simpa [YC, ρ] using h
    have hLaplaceYC : ∫ ω, Real.exp (-inner ℝ u (YC n ω)) ∂P =
        Real.exp (∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) := by
      calc ∫ ω, Real.exp (-inner ℝ u (YC n ω)) ∂P
          = ∫ z, Real.exp (-inner ℝ u z) ∂ρ.compoundPoisson :=
            hLawYC.integral_comp (f := fun z : EuclideanSpace ℝ (Fin 1) =>
              Real.exp (-inner ℝ u z)) (by fun_prop)
        _ = laplaceTransform ρ.compoundPoisson u := rfl
        _ = Real.exp (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂ρ) :=
            Kallenberg.Internal.InfinitelyDivisible.laplaceTransform_compoundPoisson_orthant hρsupp hu
        _ = Real.exp (∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) := rfl
    have hinnerc : inner ℝ u (dE + ∫ x in Sm n, x ∂T.levy) =
        inner ℝ u dE + ∫ x in Sm n, inner ℝ u x ∂T.levy := by
      rw [inner_add_right]
      congr 1
      have h := ContinuousLinearMap.integral_comp_comm (L := innerSL ℝ u) (hSm_int n)
      simpa [real_inner_comm] using h.symm
    calc ∫ ω, Real.exp (-inner ℝ u (Wn n ω)) ∂P
        = ∫ ω, Real.exp (-(inner ℝ u dE + ∫ x in Sm n, inner ℝ u x ∂T.levy) -
              inner ℝ u (YC n ω)) ∂P := by
            apply integral_congr_ae
            filter_upwards [hWn_decomp n] with ω hω
            rw [hω, inner_add_right, hinnerc]
            congr 1
            ring
        _ = ∫ ω, Real.exp (-(inner ℝ u dE + ∫ x in Sm n, inner ℝ u x ∂T.levy)) *
              Real.exp (-inner ℝ u (YC n ω)) ∂P := by
            apply integral_congr_ae
            filter_upwards with ω
            rw [sub_eq_add_neg, Real.exp_add]
        _ = Real.exp (-(inner ℝ u dE + ∫ x in Sm n, inner ℝ u x ∂T.levy)) *
              ∫ ω, Real.exp (-inner ℝ u (YC n ω)) ∂P := by
            rw [integral_const_mul]
        _ = Real.exp (-(inner ℝ u dE + ∫ x in Sm n, inner ℝ u x ∂T.levy)) *
              Real.exp (∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) := by
            rw [hLaplaceYC]
        _ = Real.exp (-inner ℝ u dE - ∫ x in Sm n, inner ℝ u x ∂T.levy +
              ∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) := by
            rw [← Real.exp_add]
            congr 1
            ring
  -- limit of the exponent
  have hinner_sm_int : ∀ n, IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) => inner ℝ u x)
      (Sm n) T.levy := by
    intro n
    have hmin := (Kallenberg.Internal.InfinitelyDivisible.node_integrable_min_norm_one hνint).mono_measure
      (Measure.restrict_le_self (μ := T.levy) (s := Sm n))
    have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin 1) => ‖u‖ * min ‖x‖ 1)
        (T.levy.restrict (Sm n)) := hmin.const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem (hSmmeas n)] with x hx
    have hxle1 : ‖x‖ ≤ 1 := le_trans hx (he_le_one n)
    have hle : |inner ℝ u x| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
    calc ‖inner ℝ u x‖ = |inner ℝ u x| := by rw [Real.norm_eq_abs]
      _ ≤ ‖u‖ * ‖x‖ := hle
      _ = ‖u‖ * min ‖x‖ 1 := by rw [min_eq_left hxle1]
  have he_tend_int_small : Tendsto (fun n => ∫ x in Sm n, inner ℝ u x ∂T.levy) atTop (𝓝 0) := by
    have hanti : Antitone Sm := by
      intro n m hnm x hx
      dsimp [Sm] at hx ⊢
      have he : e m ≤ e n := by
        dsimp [e]
        exact one_div_le_one_div_of_le (a := (n : ℝ) + 1) (by positivity)
          (by exact_mod_cast Nat.succ_le_succ hnm)
      exact le_trans hx he
    have h := tendsto_setIntegral_of_antitone (f := fun x : EuclideanSpace ℝ (Fin 1) =>
      inner ℝ u x) hSmmeas hanti ⟨0, hinner_sm_int 0⟩
    have hInter : (⋂ n, Sm n) = {0} := by
      ext x
      simp only [Sm, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hx
        have hle : ‖x‖ ≤ 0 := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          have hev : ∀ᶠ n : ℕ in atTop, e n < ε :=
            he_tendsto.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hε))
          obtain ⟨n, hn⟩ := hev.exists
          exact le_trans (hx n) (le_of_lt (by simpa using hn))
        have hnorm : ‖x‖ = 0 := le_antisymm hle (norm_nonneg x)
        exact norm_eq_zero.mp hnorm
      · rintro rfl n
        simpa using (he_pos n).le
    rw [hInter] at h
    have hzero : ∫ x in ({0} : Set (EuclideanSpace ℝ (Fin 1))), inner ℝ u x ∂T.levy = 0 := by
      simp
    simpa [hInter, hzero] using h
  have hGint : Integrable (fun x : EuclideanSpace ℝ (Fin 1) =>
      Real.exp (-inner ℝ u x) - 1) T.levy :=
    integrable_exp_neg_sub_one_orthant hlevy_compl hνint hu
  have he_tend_int_large : Tendsto (fun n =>
      ∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) atTop
      (𝓝 (∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy)) := by
    have hmono : Monotone C := by
      intro n m hnm x hx
      rcases hx with hxA | hxB
      · left
        refine ⟨?_, hxA.2⟩
        have he : e m ≤ e n := by
          dsimp [e]
          exact one_div_le_one_div_of_le (a := (n : ℝ) + 1) (by positivity)
            (by exact_mod_cast Nat.succ_le_succ hnm)
        exact lt_of_le_of_lt he hxA.1
      · exact Or.inr hxB
    have hunion : (⋃ n, C n) = {x | x ≠ 0} := by
      ext x
      simp only [C, A, B, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨n, ⟨hxn, _⟩ | hxB⟩
        · intro hx0
          rw [hx0, norm_zero] at hxn
          have hpos := he_pos n
          linarith
        · intro hx0
          rw [hx0, norm_zero] at hxB
          linarith
      · intro hx
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hev : ∀ᶠ n : ℕ in atTop, e n < ‖x‖ :=
          he_tendsto.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hpos))
        obtain ⟨n, hn⟩ := hev.exists
        by_cases hx1 : ‖x‖ ≤ 1
        · exact ⟨n, Or.inl ⟨hn, hx1⟩⟩
        · exact ⟨n, Or.inr (lt_of_not_ge hx1)⟩
    have hfi : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) =>
        Real.exp (-inner ℝ u x) - 1) (⋃ n, C n) T.levy := by
      rw [hunion]
      exact hGint.mono_measure (Measure.restrict_le_self (μ := T.levy) (s := {x | x ≠ 0}))
    have h := tendsto_setIntegral_of_monotone hCmeas hmono hfi
    have hset_ae : ({x : EuclideanSpace ℝ (Fin 1) | x ≠ 0}) =ᵐ[T.levy] Set.univ := by
      rw [ae_eq_univ]
      convert T.isLevyMeasure.zero using 2
      ext x
      simp
    have hEq : ∫ x in (⋃ n, C n), (Real.exp (-inner ℝ u x) - 1) ∂T.levy =
        ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy := by
      rw [hunion, setIntegral_congr_set hset_ae, setIntegral_univ]
    simpa [hEq] using h
  have hExpTend : Tendsto (fun n =>
      -inner ℝ u dE - ∫ x in Sm n, inner ℝ u x ∂T.levy +
        ∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) atTop
      (𝓝 (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy)) := by
    have hsub : Tendsto (fun n => -inner ℝ u dE - ∫ x in Sm n, inner ℝ u x ∂T.levy)
        atTop (𝓝 (-inner ℝ u dE)) := by
      simpa using (tendsto_const_nhds (x := -inner ℝ u dE)).sub he_tend_int_small
    simpa using hsub.add he_tend_int_large
  have hExpExpTend : Tendsto (fun n =>
      Real.exp (-inner ℝ u dE - ∫ x in Sm n, inner ℝ u x ∂T.levy +
        ∫ x in C n, (Real.exp (-inner ℝ u x) - 1) ∂T.levy)) atTop
      (𝓝 (Real.exp (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy))) :=
    (Real.continuous_exp.tendsto _).comp hExpTend
  have hTendG' : Tendsto (fun n => ∫ ω, g (Wn n ω) ∂P) atTop
      (𝓝 (Real.exp (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy))) := by
    refine hExpExpTend.congr' (Eventually.of_forall fun n => ?_)
    rw [← hLaplaceWn n]
    exact (integral_congr_ae (hg_eq_Wn n)).symm
  have hGW : ∫ ω, g (W ω) ∂P =
      Real.exp (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) :=
    tendsto_nhds_unique hTendG hTendG'
  have hLaplace_mu : laplaceTransform μ u = ∫ ω, Real.exp (-inner ℝ u (W ω)) ∂P := by
    rw [laplaceTransform, ← hLawW.map_eq, integral_map hLawW.aemeasurable (by fun_prop)]
  have hLaplace_mu_g : ∫ ω, Real.exp (-inner ℝ u (W ω)) ∂P = ∫ ω, g (W ω) ∂P :=
    (integral_congr_ae hg_eq_W).symm
  refine ⟨?_, hμsupp⟩
  rw [hLaplace_mu, hLaplace_mu_g, hGW]

private lemma hasRealCharacteristics_data_of_hasNonnegCharacteristics
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics μ a ν) :
    ∃ (T : LevyTriple 1) (b : ℝ),
      T.cov = 0 ∧ T.drift = toEuclideanOne b ∧ T.levy = ν.map toEuclideanOne ∧
      T.drift = toEuclideanOne a + ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy ∧
      HasCharacteristics (μ.map toEuclideanOne) T := by
  classical
  rcases hchar with ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩
  have hTorth_char : HasOrthantCharacteristics (μ.map toEuclideanOne) Torth := hTorth
  rcases hTorth with ⟨Ω, mΩ, P, η, hP, hη, _hLawOrth⟩
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin 1)) := {x | (1 : ℝ) < ‖x‖}
  let dE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne a
  let T : LevyTriple 1 :=
    { cov := 0
      drift := dE + ∫ x in S, x ∂Torth.levy
      levy := Torth.levy
      posSemidef := Matrix.PosSemidef.zero
      isLevyMeasure := Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair Torth }
  have hdE : dE ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [dE, toEuclideanOne_apply, a.coe_nonneg]
  have hSmeas : MeasurableSet S :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hBmeas : MeasurableSet B :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hBfin : Torth.levy B ≠ ∞ := levy_measure_gt_one_ne_top T.isLevyMeasure
  let L : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => ∫ x in B, x ∂η ω
  have hLmeas : AEMeasurable L P :=
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hBmeas hBfin measurable_id 0).1
  obtain ⟨Z, hZ⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_compensatedIntegral
    Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη T.isLevyMeasure
  have hZmeas : AEMeasurable Z P := hZ.1.aestronglyMeasurable.aemeasurable
  let ζ : Ω → EuclideanSpace ℝ (Fin 1) := fun _ => 0
  let W : Ω → EuclideanSpace ℝ (Fin 1) := fun ω => T.drift + ζ ω + Z ω + L ω
  have hWmeas : AEMeasurable W P := by
    have h1 : AEMeasurable (fun ω => T.drift + ζ ω + Z ω) P :=
      (aemeasurable_const.add aemeasurable_const).add hZmeas
    exact h1.add hLmeas
  have hζlaw : HasLaw ζ (multivariateGaussian 0 T.cov) P := by
    have hconst : HasLaw ζ (Measure.dirac 0) P :=
      hasLaw_dirac_of_ae_eq (P := P) (X := ζ) (x := 0) (ae_of_all _ fun _ => rfl)
    simpa [T, multivariateGaussian_zero_eq_dirac] using hconst
  have hindep : IndepFun ζ η P := indepFun_const_left 0 η
  have hLawWmap : HasLaw W (P.map W) P := hasLaw_map hWmeas
  have hProbW : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hWmeas).2 inferInstance
  let instProbabilityMapW : IsProbabilityMeasure (P.map W) := hProbW
  have hcharW : HasCharacteristics (P.map W) T :=
    ⟨Ω, mΩ, P, ζ, Z, η, hP, hζlaw, hη, hindep, hZ, hLawWmap⟩
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp
  have hμEprob : IsProbabilityMeasure (μ.map toEuclideanOne) :=
    (Measure.isProbabilityMeasure_map_iff continuous_toEuclideanOne.measurable.aemeasurable).2
      inferInstance
  let instProbabilityMapE : IsProbabilityMeasure (μ.map toEuclideanOne) := hμEprob
  have hLaplaceE : ∀ u ∈ nonnegOrthant 1,
      laplaceTransform (μ.map toEuclideanOne) u = laplaceTransform (P.map W) u := by
    intro u hu
    have hLaplaceW : laplaceTransform (P.map W) u =
        Real.exp (-inner ℝ u dE + ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂T.levy) :=
      (laplaceTransform_eq_and_support_of_hasCharacteristics hcharW (by rfl)
        Torth.levy_compl Torth.lintegral_lt_top hdE (by rfl) hu).1
    rw [HasOrthantCharacteristics.laplaceTransform_eq hTorth_char hu, hLaplaceW]
    congr 1
    rw [hdriftOrth]
    have hneg : ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂Torth.levy =
        -(∫ x, (1 - Real.exp (-inner ℝ u x)) ∂Torth.levy) := by
      rw [← integral_neg]
      congr 1
      funext x
      ring
    rw [hneg]
    ring
  have hE_supp : (μ.map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0 :=
    measure_compl_nonnegOrthant_of_hasOrthantCharacteristics hTorth_char
  have hW_supp : (P.map W) (nonnegOrthant 1)ᶜ = 0 :=
    (laplaceTransform_eq_and_support_of_hasCharacteristics hcharW
      (by rfl) Torth.levy_compl Torth.lintegral_lt_top hdE (by rfl) hzero_mem).2
  have hEqMeas : P.map W = μ.map toEuclideanOne :=
    Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hW_supp hE_supp
      (fun u hu => (hLaplaceE u hu).symm)
  have hLawW : HasLaw W (μ.map toEuclideanOne) P := by
    refine ⟨hWmeas, ?_⟩
    exact hLawWmap.map_eq.trans hEqMeas
  have hcharT : HasCharacteristics (μ.map toEuclideanOne) T :=
    ⟨Ω, mΩ, P, ζ, Z, η, hP, hζlaw, hη, hindep, hZ, hLawW⟩
  refine ⟨T, T.drift 0, ?_, ?_, ?_, ?_, hcharT⟩
  · rfl
  · exact (toEuclideanOne_coordinate T.drift).symm
  · exact hlevyOrth
  · rfl

private lemma exists_hasRealCharacteristics_of_hasNonnegCharacteristics
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics μ a ν) :
    ∃ b : ℝ, HasRealCharacteristics μ 0 b ν := by
  obtain ⟨T, b, hcov, hdriftT, hlevyT, _hdriftOrth, hcharT⟩ :=
    hasRealCharacteristics_data_of_hasNonnegCharacteristics hchar
  refine ⟨b, T, ?_, hdriftT, hlevyT, hcharT⟩
  ext i j
  simpa using congrFun (congrFun hcov i) j

private lemma exists_const_of_hasNonnegCharacteristics_levy_eq_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics μ a ν) (hν0 : ν = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂μ, x = c := by
  rcases hchar with ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩
  let cE : EuclideanSpace ℝ (Fin 1) := toEuclideanOne a
  have hcE : cE ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [cE, toEuclideanOne_apply, a.coe_nonneg]
  have hμE_prob : IsProbabilityMeasure (μ.map toEuclideanOne) :=
    (Measure.isProbabilityMeasure_map_iff continuous_toEuclideanOne.measurable.aemeasurable).2
      inferInstance
  let instProbabilityMapE : IsProbabilityMeasure (μ.map toEuclideanOne) := hμE_prob
  have hμE_supp : (μ.map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0 :=
    measure_compl_nonnegOrthant_of_hasOrthantCharacteristics hTorth
  have hdirac_supp : (Measure.dirac cE) (nonnegOrthant 1)ᶜ = 0 := by
    rw [Measure.dirac_apply, Set.indicator_of_notMem]
    intro h
    exact h hcE
  have hlap_eq : ∀ u ∈ nonnegOrthant 1,
      laplaceTransform (μ.map toEuclideanOne) u = laplaceTransform (Measure.dirac cE) u := by
    intro u hu
    rw [HasOrthantCharacteristics.laplaceTransform_eq hTorth hu, hdriftOrth]
    have hlevy_zero : Torth.levy = 0 := by
      rw [hlevyOrth, hν0]
      simp
    rw [hlevy_zero]
    simp [laplaceTransform, cE]
  have hμE_dirac : μ.map toEuclideanOne = Measure.dirac cE :=
    Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hμE_supp hdirac_supp hlap_eq
  have hμ_dirac : μ = Measure.dirac (a : ℝ) := by
    refine measurableEmbedding_toEuclideanOne.map_injective ?_
    simpa [cE, Measure.map_dirac] using hμE_dirac
  refine ⟨(a : ℝ), ?_⟩
  rw [hμ_dirac]
  exact (ae_dirac_iff (measurableSet_singleton (a : ℝ))).mpr rfl

private lemma toEuclideanOne_preimage_nonnegOrthant_compl :
    toEuclideanOne ⁻¹' (nonnegOrthant 1)ᶜ = Set.Iio (0 : ℝ) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Iio, nonnegOrthant,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    by_contra hx
    exact h (fun i => by fin_cases i; simp [toEuclideanOne_apply, le_of_not_gt hx])
  · intro hx hmem
    have h0 := hmem 0
    simp [toEuclideanOne_apply] at h0
    linarith

private lemma toEuclideanOne_preimage_zero :
    toEuclideanOne ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin 1))) = {0} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) => u 0) h
    simpa [toEuclideanOne_apply] using hc
  · intro h
    rw [h, toEuclideanOne_zero]

private lemma support_and_lintegral_of_hasNonnegCharacteristics
    {μ : Measure ℝ} {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics μ a ν) :
    ν (Set.Iio (0 : ℝ)) = 0 ∧ ν {0} = 0 ∧ ∫⁻ x : ℝ, min ‖x‖ₑ 1 ∂ν < ∞ := by
  rcases hchar with ⟨Torth, _hdriftOrth, hlevyOrth, _hTorth⟩
  have horth_meas : MeasurableSet (nonnegOrthant 1)ᶜ :=
    (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
  have hIio : ν (Set.Iio (0 : ℝ)) = 0 := by
    have hsuppE : (ν.map toEuclideanOne) (nonnegOrthant 1)ᶜ = 0 := by
      rw [← hlevyOrth]
      exact Torth.levy_compl
    have hmap := Measure.map_apply continuous_toEuclideanOne.measurable horth_meas (μ := ν)
    rw [toEuclideanOne_preimage_nonnegOrthant_compl] at hmap
    rw [← hmap]
    exact hsuppE
  have hzero : ν {0} = 0 := by
    have hsuppE : (ν.map toEuclideanOne) {0} = 0 := by
      rw [← hlevyOrth]
      exact Torth.levy_zero
    have hmap := Measure.map_apply continuous_toEuclideanOne.measurable
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 1))) (μ := ν)
    rw [toEuclideanOne_preimage_zero] at hmap
    rw [← hmap]
    exact hsuppE
  have hlin : ∫⁻ x : ℝ, min ‖x‖ₑ 1 ∂ν < ∞ := by
    have h := Torth.lintegral_lt_top
    rw [hlevyOrth] at h
    rw [lintegral_map (by fun_prop) continuous_toEuclideanOne.measurable] at h
    have hfun : (fun x : ℝ => min ‖toEuclideanOne x‖ₑ 1) = fun x => min ‖x‖ₑ 1 := by
      funext x
      have hnorm : ‖toEuclideanOne x‖ₑ = ‖x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, norm_toEuclideanOne]
      rw [hnorm]
    rwa [hfun] at h
  exact ⟨hIio, hzero, hlin⟩

private lemma cneg_eq_zero_of_stableLevyMeasure_Iio_zero
    {p : ℝ} (hp : 0 < p) {cpos cneg : ℝ≥0}
    (h : stableLevyMeasure p cpos cneg (Set.Iio (0 : ℝ)) = 0) : cneg = 0 := by
  have hsub : Set.Iio (-1 : ℝ) ⊆ Set.Iio (0 : ℝ) := by
    intro x hx
    exact lt_trans hx (by norm_num)
  have h1 : stableLevyMeasure p cpos cneg (Set.Iio (-1 : ℝ)) = 0 :=
    measure_mono_null hsub h
  rw [stableLevyMeasure_Iio hp cpos cneg (by norm_num : (-1 : ℝ) < 0)] at h1
  have hnonneg : 0 ≤ (cneg : ℝ) * |(-1 : ℝ)| ^ (-p) / p := by positivity
  have hzero : (cneg : ℝ) * |(-1 : ℝ)| ^ (-p) / p = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp h1) hnonneg
  have h' : (cneg : ℝ) / p = 0 := by
    simpa [abs_of_neg (by norm_num : (-1 : ℝ) < 0), Real.one_rpow] using hzero
  have hcR : (cneg : ℝ) = 0 := by
    field_simp [hp.ne'] at h'
    simpa using h'
  exact_mod_cast hcR

private lemma lt_one_of_stableLevyMeasure_lintegral_lt_top
    {p : ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hlin : ∫⁻ x : ℝ, min ‖x‖ₑ 1 ∂(stableLevyMeasure p c 0) < ∞) : p < 1 := by
  let g : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((if 0 < x then (c : ℝ) else (0 : ℝ)) * |x| ^ (-p - 1))
  have hg_meas : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul (by fun_prop)
  have hset : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hlin_univ : ∫⁻ x in Set.univ, min ‖x‖ₑ 1 ∂(stableLevyMeasure p c 0) < ∞ := by
    simpa using hlin
  have hlin_set : ∫⁻ x in Set.Ioo (0 : ℝ) 1, min ‖x‖ₑ 1 ∂(stableLevyMeasure p c 0) < ∞ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.subset_univ _)) hlin_univ
  have hEq1 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, min ‖x‖ₑ 1 ∂(stableLevyMeasure p c 0) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(stableLevyMeasure p c 0) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hset] with x hx
    have hxpos : 0 < x := hx.1
    have hxlt : x < 1 := hx.2
    have hnorm : ‖x‖ₑ = ENNReal.ofReal x := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos hxpos]
    rw [hnorm, min_eq_left]
    simpa using ENNReal.ofReal_le_ofReal hxlt.le
  have hEq2 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(stableLevyMeasure p c 0) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((c : ℝ) * x ^ (-p)) ∂volume := by
    rw [stableLevyMeasure]
    change ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂(volume.withDensity g) = _
    rw [setLIntegral_withDensity_eq_setLIntegral_mul (μ := volume) (f := g)
      (g := fun x : ℝ => ENNReal.ofReal x) hg_meas
      (ENNReal.measurable_ofReal.comp measurable_id) hset]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hset] with x hx
    have hxpos : 0 < x := hx.1
    have hif : (if 0 < x then (c : ℝ) else (0 : ℝ)) = (c : ℝ) := by simp [hxpos]
    simp only [Pi.mul_apply, g]
    rw [hif, abs_of_pos hxpos]
    have hA_nonneg : 0 ≤ (c : ℝ) * x ^ (-p - 1) :=
      mul_nonneg c.coe_nonneg (Real.rpow_nonneg hxpos.le _)
    rw [← ENNReal.ofReal_mul hA_nonneg]
    congr 1
    have hpow : x ^ (-p - 1) * x = x ^ (-p) := by
      calc x ^ (-p - 1) * x = x ^ (-p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((-p - 1) + 1) := by rw [← Real.rpow_add hxpos]
        _ = x ^ (-p) := by ring_nf
    calc ((c : ℝ) * x ^ (-p - 1)) * x = (c : ℝ) * (x ^ (-p - 1) * x) := by ring
      _ = (c : ℝ) * x ^ (-p) := by rw [hpow]
  have hlin2 : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((c : ℝ) * x ^ (-p)) ∂volume < ∞ := by
    rw [← hEq2, ← hEq1]
    exact hlin_set
  have hInt : IntegrableOn (fun x : ℝ => (c : ℝ) * x ^ (-p)) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp hlin2.ne
    · fun_prop
    · filter_upwards [ae_restrict_mem hset] with x hx
      exact mul_nonneg c.coe_nonneg (Real.rpow_nonneg hx.1.le _)
  have hIntp : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [IntegrableOn] at hInt ⊢
    have hcR : (c : ℝ) ≠ 0 := by
      exact_mod_cast ne_of_gt hc
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hcR)
      (fun x : ℝ => x ^ (-p))).mp hInt
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -p) zero_lt_one).mp hIntp
  linarith

/-- [kallenberg2021], Corollary 16.11 (iii): let `X` be a subordinator with characteristics
`(a, ν)`, where `a` is the drift, such that `X_1` is not almost surely constant, and let `p > 0`.
Then `X` is weakly `p`-stable iff `p < 1` and `ν` has the density `c x^{-p-1}` on `(0, ∞)`, for some
`c > 0`. -/
theorem isWeaklyStable_iff_of_isSubordinator {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsSubordinator X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics (P.map (X 1)) a ν) {p : ℝ}
    (hp : 0 < p) :
    IsWeaklyStable X p P ↔ p < 1 ∧ ∃ c : ℝ≥0, 0 < c ∧ ν = stableLevyMeasure p c 0 := by
  obtain ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩ := hchar
  have hchar' : HasNonnegCharacteristics (P.map (X 1)) a ν :=
    ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩
  obtain ⟨b, hreal⟩ := exists_hasRealCharacteristics_of_hasNonnegCharacteristics hchar'
  have hreal' : HasRealCharacteristics (P.map (X 1)) (0 : ℝ≥0) b ν := by
    simpa using hreal
  have hνne : ν ≠ 0 := by
    intro hν0
    obtain ⟨c, hμc⟩ := exists_const_of_hasNonnegCharacteristics_levy_eq_zero hchar' hν0
    apply hnd
    refine ⟨c, ?_⟩
    have hμc' : ∀ᵐ x ∂(P.map (X 1)), x ∈ ({c} : Set ℝ) := by
      filter_upwards [hμc] with x hx
      simpa using hx
    exact (ae_map_iff (hXm 1).aemeasurable (measurableSet_singleton c)).mp hμc'
  rw [isWeaklyStable_iff_of_isLevyProcess hXm hX.toIsLevyProcess hnd hreal' hp]
  constructor
  · intro hright
    rcases hright with ⟨_hp2, hν0⟩ | ⟨_hp2, _ha0, cpos, cneg, hstable⟩
    · exact (hνne hν0).elim
    · have hsupp := support_and_lintegral_of_hasNonnegCharacteristics hchar'
      have hcneg0 : cneg = 0 := by
        have hIio : stableLevyMeasure p cpos cneg (Set.Iio (0 : ℝ)) = 0 := by
          rw [← hstable]
          exact hsupp.1
        exact cneg_eq_zero_of_stableLevyMeasure_Iio_zero hp hIio
      subst cneg
      have hcpos : 0 < cpos := by
        by_contra hn
        have hcpos0 : cpos = 0 := le_antisymm (le_of_not_gt hn) zero_le
        apply hνne
        rw [hstable, hcpos0]
        exact stableLevyMeasure_zero_zero p
      have hνlin : ∫⁻ x : ℝ, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cpos 0) < ∞ := by
        rw [← hstable]
        exact hsupp.2.2
      exact ⟨lt_one_of_stableLevyMeasure_lintegral_lt_top hcpos hνlin, cpos, hcpos, hstable⟩
  · rintro ⟨hp1, cpos, _hcpos, hstable⟩
    exact Or.inr ⟨by linarith, rfl, cpos, 0, by simpa using hstable⟩

private lemma eq_of_map_add_eq_map_add {μ : Measure ℝ} [IsProbabilityMeasure μ] {b b' : ℝ}
    (h : μ.map (fun x : ℝ => x + b) = μ.map (fun x : ℝ => x + b')) : b = b' := by
  by_contra hne
  let d : ℝ := b' - b
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let ν : Measure ℝ := μ.map (fun x : ℝ => x + b)
  have hνprob : IsProbabilityMeasure ν := by
    have hmeas : AEMeasurable (fun x : ℝ => x + b) μ := (measurable_add_const b).aemeasurable
    exact (Measure.isProbabilityMeasure_map_iff hmeas).2 inferInstance
  let instProbabilityν : IsProbabilityMeasure ν := hνprob
  have hνinv : ν.map (fun x : ℝ => x + d) = ν := by
    dsimp [ν]
    rw [Measure.map_map (measurable_add_const d) (measurable_add_const b)]
    have hcomp : (fun x : ℝ => x + d) ∘ (fun x : ℝ => x + b) = fun x : ℝ => x + b' := by
      funext x
      simp [d]
    rw [hcomp]
    exact h.symm
  have hchar_eq : ∀ t : ℝ, charFun ν t = charFun ν t * cexp ((inner ℝ d t : ℂ) * I) := by
    intro t
    have hm := charFun_map_add_const (μ := ν) (r := d) (t := t)
    rw [hνinv] at hm
    exact hm
  have hcont : Continuous (charFun ν) := continuous_charFun
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), charFun ν t ∈ Metric.ball (1 : ℂ) (1 / 2) := by
    have hb : ∀ᶠ z : ℂ in 𝓝 (1 : ℂ), z ∈ Metric.ball (1 : ℂ) (1 / 2) :=
      Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)
    have hf0 : charFun ν 0 = 1 := by
      rw [charFun_zero]
      simp
    have hc0 : Tendsto (charFun ν) (𝓝 (0 : ℝ)) (𝓝 (charFun ν 0)) := hcont.continuousAt
    rw [hf0] at hc0
    exact hc0.eventually hb
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδpos, hδ⟩ := hev
  have hdabs : 0 < |d| := abs_pos.mpr hd
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / (2 * |d| * δ))
  have hthrpos : 0 < Real.pi / (2 * |d| * δ) := by positivity
  have hNpos : (0 : ℝ) < N := lt_trans hthrpos hN
  have hNnat : 0 < N := by exact_mod_cast hNpos
  have hNge1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt hNnat
  let t : ℝ := Real.pi / (2 * (N : ℝ) * d)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have ht_abs : |t| = Real.pi / (2 * (N : ℝ) * |d|) := by
    dsimp [t]
    rw [abs_div]
    have hnum : |Real.pi| = Real.pi := abs_of_pos Real.pi_pos
    have hden : |2 * (N : ℝ) * d| = 2 * (N : ℝ) * |d| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hNpos]
    rw [hnum, hden]
  have ht_lt : |t| < δ := by
    rw [ht_abs]
    have hprod : Real.pi < 2 * (N : ℝ) * |d| * δ := by
      have hpos : 0 < 2 * |d| * δ := by positivity
      have := (div_lt_iff₀ hpos).mp hN
      nlinarith
    have hdenpos : 0 < 2 * (N : ℝ) * |d| := by positivity
    rw [div_lt_iff₀ hdenpos]
    nlinarith
  have hchar_ne : charFun ν t ≠ 0 := by
    have hdist : charFun ν t ∈ Metric.ball (1 : ℂ) (1 / 2) :=
      hδ (by simpa [Metric.mem_ball, Real.dist_eq] using ht_lt)
    intro hzero
    rw [hzero] at hdist
    simp only [Metric.mem_ball, dist_eq_norm, zero_sub, norm_neg, norm_one] at hdist
    norm_num at hdist
  have hθpos : 0 < Real.pi / (2 * (N : ℝ)) := by positivity
  have hθlt : Real.pi / (2 * (N : ℝ)) < Real.pi := by
    have hden : 1 < 2 * (N : ℝ) := by nlinarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
    nlinarith [Real.pi_pos]
  have hdt : d * t = Real.pi / (2 * (N : ℝ)) := by
    dsimp [t]
    field_simp [hd, hNne]
  have hcexp_ne : cexp (((d * t : ℝ) : ℂ) * I) ≠ 1 := by
    rw [hdt]
    intro heq
    have him := congrArg Complex.im heq
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    have hsinpos := Real.sin_pos_of_pos_of_lt_pi hθpos hθlt
    linarith
  have h1 : cexp ((inner ℝ d t : ℂ) * I) = 1 := by
    have hmul : charFun ν t * cexp ((inner ℝ d t : ℂ) * I) = charFun ν t * 1 := by
      simpa using (hchar_eq t).symm
    exact mul_left_cancel₀ hchar_ne hmul
  have hinner_real : inner ℝ d t = d * t := by
    have h : inner ℝ d t = t * d := by simp
    rw [h]
    ring
  have hinner_cast : (inner ℝ d t : ℂ) = ((d * t : ℝ) : ℂ) := by
    rw [hinner_real]
  rw [hinner_cast] at h1
  exact hcexp_ne h1

private lemma identDistrib_congr_right_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g h : Ω → ℝ} (hfg : IdentDistrib f g P P) (hgh : ∀ ω, g ω = h ω) :
    IdentDistrib f h P P := by
  refine ⟨hfg.aemeasurable_fst, hfg.aemeasurable_snd.congr ?_, ?_⟩
  · exact ae_of_all P hgh
  · rw [hfg.map_eq]
    exact Measure.map_congr (ae_of_all P hgh)

private lemma map_add_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {s b : ℝ} (hY : Measurable Y)
    (h : IdentDistrib X (fun ω => s * Y ω + b) P P) :
    P.map X = (P.map (fun ω => s * Y ω)).map (fun x => x + b) := by
  rw [h.map_eq]
  rw [Measure.map_map (measurable_add_const b) (hY.const_mul s)]
  rfl

/-- [kallenberg2021], after Corollary 16.11: a weakly `p`-stable Lévy process with `p ≠ 1` becomes
strictly `p`-stable after subtraction of a suitable drift `c t`. -/
theorem exists_isStrictlyStable_sub_of_isWeaklyStable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) (h : IsWeaklyStable X p P) :
    ∃ c : ℝ, IsStrictlyStable (fun t ω ↦ X t ω - c * t) p P := by
  have hW := (isWeaklyStable_iff_law_one hXm hX p).mp h
  let b : ℝ≥0 → ℝ := fun r => if hr : 0 < r then Classical.choose (hW r hr) else 0
  have hb_law : ∀ r (hr : 0 < r), IdentDistrib (X r)
      (fun ω => (r : ℝ) ^ p⁻¹ * X 1 ω + b r) P P := by
    intro r hr
    dsimp [b]
    rw [dite_eq_left hr]
    exact Classical.choose_spec (hW r hr)
  have hb_mul : ∀ r q : ℝ≥0, ∀ hr : 0 < r, ∀ hq : 0 < q,
      b (r * q) = (r : ℝ) ^ p⁻¹ * b q + b r * (q : ℝ) := by
    intro r q hr hq
    let sR : ℝ := (r : ℝ) ^ p⁻¹
    let sQ : ℝ := (q : ℝ) ^ p⁻¹
    obtain ⟨br', hbr'⟩ := h r hr
    have h_eval0 := hbr'.comp (measurable_pi_apply (q : ℝ≥0))
    have h_eval : IdentDistrib (fun ω => X (r * q) ω)
        (fun ω => sR * X q ω + br' * (q : ℝ)) P P := by
      simpa [sR, Function.comp_def] using h_eval0
    have h1_raw := hbr'.comp (measurable_pi_apply (1 : ℝ≥0))
    have h1 : IdentDistrib (fun ω => X r ω)
        (fun ω => sR * X 1 ω + br') P P := by
      simpa [sR, Function.comp_def] using h1_raw
    have hμprob : IsProbabilityMeasure (P.map (fun ω => sR * X 1 ω)) := by
      have hm : AEMeasurable (fun ω => sR * X 1 ω) P := ((hXm 1).const_mul sR).aemeasurable
      exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    let instProbabilityS : IsProbabilityMeasure (P.map (fun ω => sR * X 1 ω)) := hμprob
    have hbr_eq : br' = b r := by
      apply eq_of_map_add_eq_map_add (μ := P.map (fun ω => sR * X 1 ω))
      calc
        (P.map (fun ω => sR * X 1 ω)).map (fun x => x + br')
            = P.map (fun ω => X r ω) := (map_add_of_identDistrib (hXm 1) h1).symm
        _ = (P.map (fun ω => sR * X 1 ω)).map (fun x => x + b r) := by
              apply map_add_of_identDistrib (hXm 1)
              simpa [sR] using hb_law r hr
    rw [hbr_eq] at h_eval
    have haff : Measurable (fun x : ℝ => sR * x + b r * (q : ℝ)) :=
      (measurable_const_mul sR).add measurable_const
    have hqaff := (hb_law q hq).comp haff
    have hchain0 := h_eval.trans hqaff
    have hchain : IdentDistrib (fun ω => X (r * q) ω)
        (fun ω => (sR * sQ) * X 1 ω + (sR * b q + b r * (q : ℝ))) P P := by
      apply identDistrib_congr_right_real hchain0
      intro ω
      dsimp [sR, sQ]
      ring
    have h_mulpow : (((r * q : ℝ≥0) : ℝ) ^ p⁻¹) = sR * sQ := by
      dsimp [sR, sQ]
      exact Real.mul_rpow r.coe_nonneg q.coe_nonneg
    have hrq_law0 := hb_law (r * q) (mul_pos hr hq)
    have hrq_law : IdentDistrib (fun ω => X (r * q) ω)
        (fun ω => (sR * sQ) * X 1 ω + b (r * q)) P P := by
      apply identDistrib_congr_right_real hrq_law0
      intro ω
      rw [h_mulpow]
    have hμ2prob : IsProbabilityMeasure (P.map (fun ω => (sR * sQ) * X 1 ω)) := by
      have hm : AEMeasurable (fun ω => (sR * sQ) * X 1 ω) P :=
        ((hXm 1).const_mul (sR * sQ)).aemeasurable
      exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    let instProbabilityS2 : IsProbabilityMeasure (P.map (fun ω => (sR * sQ) * X 1 ω)) :=
      hμ2prob
    have hmap1 := map_add_of_identDistrib (hXm 1) hrq_law
    have hmap2 := map_add_of_identDistrib (hXm 1) hchain
    have hb_eq : b (r * q) = sR * b q + b r * (q : ℝ) := by
      apply eq_of_map_add_eq_map_add (μ := P.map (fun ω => (sR * sQ) * X 1 ω))
      calc
        (P.map (fun ω => (sR * sQ) * X 1 ω)).map (fun x => x + b (r * q))
            = P.map (fun ω => X (r * q) ω) := hmap1.symm
        _ = (P.map (fun ω => (sR * sQ) * X 1 ω)).map
              (fun x => x + (sR * b q + b r * (q : ℝ))) := hmap2
    simpa [sR, sQ] using hb_eq
  have hrelation : ∀ r q : ℝ≥0, ∀ hr : 0 < r, ∀ hq : 0 < q,
      ((q : ℝ) - (q : ℝ) ^ p⁻¹) * b r = ((r : ℝ) - (r : ℝ) ^ p⁻¹) * b q := by
    intro r q hr hq
    have h1 := hb_mul r q hr hq
    have h2 := hb_mul q r hq hr
    rw [show q * r = r * q from mul_comm q r] at h2
    nlinarith [h1, h2]
  have h2_ne_s2 : (2 : ℝ) ≠ (2 : ℝ) ^ p⁻¹ := by
    intro hEq
    have hlog := congrArg Real.log hEq
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hpinv : p⁻¹ = 1 := by
      have hmul : p⁻¹ * Real.log 2 = 1 * Real.log 2 := by simpa using hlog.symm
      exact mul_right_cancel₀ hlog2 hmul
    have hp_eq : p = 1 := by
      field_simp [hp.ne'] at hpinv
      exact hpinv.symm
    exact hp1 hp_eq
  let c : ℝ := b 2 / ((2 : ℝ) - (2 : ℝ) ^ p⁻¹)
  have hden : (2 : ℝ) - (2 : ℝ) ^ p⁻¹ ≠ 0 := sub_ne_zero.mpr h2_ne_s2
  have hb_formula : ∀ r (hr : 0 < r), b r = c * ((r : ℝ) - (r : ℝ) ^ p⁻¹) := by
    intro r hr
    have hrel := hrelation r 2 hr (by norm_num)
    have hrel' : (2 - (2 : ℝ) ^ p⁻¹) * b r = ((r : ℝ) - (r : ℝ) ^ p⁻¹) * b 2 := by
      simpa [NNReal.coe_ofNat] using hrel
    dsimp [c]
    field_simp [hden]
    simp only [one_div] at hrel' ⊢
    linear_combination hrel' 
  refine ⟨c, ?_⟩
  have hYm : ∀ t, Measurable (fun ω => X t ω - c * (t : ℝ)) :=
    fun t => (hXm t).sub measurable_const
  have hY : IsLevyProcess (fun t ω => X t ω - c * (t : ℝ)) P := by
    have htmp := isLevyProcess_smul_add hX 1 (-c)
    convert htmp using 1
    ext t ω
    simp
    ring
  rw [isStrictlyStable_iff_law_one hYm hY p]
  intro r hr
  let sR : ℝ := (r : ℝ) ^ p⁻¹
  have htr : Measurable (fun x : ℝ => x - c * (r : ℝ)) := measurable_id.sub measurable_const
  have hcomp := (hb_law r hr).comp htr
  have hcomp_left : IdentDistrib (fun ω => X r ω - c * (r : ℝ))
      (fun ω => sR * X 1 ω + b r - c * (r : ℝ)) P P := by
    simpa [sR, Function.comp_def] using hcomp
  have hcomp' : IdentDistrib (fun ω => X r ω - c * (r : ℝ))
      (fun ω => sR * (X 1 ω - c * (1 : ℝ))) P P := by
    apply identDistrib_congr_right_real hcomp_left
    intro ω
    rw [hb_formula r hr]
    dsimp [sR]
    ring
  simpa [sR] using hcomp'

private lemma map_toEuclideanOne_supported_orthant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    (P.map (fun ω => toEuclideanOne (Y ω))) (nonnegOrthant 1)ᶜ = 0 := by
  have horth_meas : MeasurableSet (nonnegOrthant 1)ᶜ :=
    (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
  change (Measure.map (toEuclideanOne ∘ Y) P) (nonnegOrthant 1)ᶜ = 0
  rw [Measure.map_apply (continuous_toEuclideanOne.measurable.comp hYm) horth_meas]
  have hpre : (toEuclideanOne ∘ Y) ⁻¹' (nonnegOrthant 1)ᶜ =
      {ω | Y ω < 0} := by
    ext ω
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_compl_iff, nonnegOrthant,
      Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra hy
      exact h (fun i => by fin_cases i; simpa [toEuclideanOne_apply] using le_of_not_gt hy)
    · intro h hmem
      have h0 := hmem 0
      simp [toEuclideanOne_apply] at h0
      linarith
  rw [hpre]
  have hae : ∀ᵐ ω ∂P, ¬ Y ω < 0 := by
    filter_upwards [hY0] with ω hω
    exact not_lt.mpr hω
  rw [ae_iff] at hae
  simpa using hae

private lemma setIntegral_smul_measure_real {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0∞) (f : α → E) (s : Set α) (μ : Measure α) :
    ∫ x in s, f x ∂(c • μ) = c.toReal • ∫ x in s, f x ∂μ := by
  rw [Measure.restrict_smul, integral_smul_measure]

private lemma laplaceTransform_map_smul (μ : Measure (EuclideanSpace ℝ (Fin 1))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin 1)) :
    laplaceTransform (μ.map (fun y : EuclideanSpace ℝ (Fin 1) => s • y)) u =
      laplaceTransform μ (s • u) := by
  rw [laplaceTransform, laplaceTransform]
  rw [integral_map (by fun_prop : AEMeasurable (fun y : EuclideanSpace ℝ (Fin 1) => s • y) μ)
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  rw [inner_smul_left, inner_smul_right]
  simp

private lemma two_ne_two_rpow_inv {p : ℝ} (hp : 0 < p) (hp1 : p ≠ 1) :
    (2 : ℝ) ≠ (2 : ℝ) ^ p⁻¹ := by
  intro hEq
  have hlog := congrArg Real.log hEq
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hpinv : p⁻¹ = 1 := by
    have hmul : p⁻¹ * Real.log 2 = 1 * Real.log 2 := by simpa using hlog.symm
    exact mul_right_cancel₀ hlog2 hmul
  have hp_eq : p = 1 := by
    field_simp [hp.ne'] at hpinv
    exact hpinv.symm
  exact hp1 hp_eq

private lemma laplaceTransform_timeScale_of_hasCharacteristics {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) {T : LevyTriple 1}
    (hT : HasCharacteristics (P.map (fun ω => toEuclideanOne (X 1 ω))) T)
    (hcov : T.cov = 0) (hlevy_supp : T.levy (nonnegOrthant 1)ᶜ = 0)
    (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂T.levy < ∞) {a : ℝ≥0}
    (hdrift : T.drift = toEuclideanOne a + ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy)
    (r : ℝ≥0) {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ nonnegOrthant 1) :
    laplaceTransform (P.map (fun ω => toEuclideanOne (X r ω))) u =
      Real.exp (-(r : ℝ) * inner ℝ u (toEuclideanOne a) +
        ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂
          (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy) := by
  let R : LevyTriple 1 := Kallenberg.Internal.Feller.scaleLevyTriple T r
  have hcharR : HasCharacteristics (P.map (fun ω => toEuclideanOne (X r ω))) R :=
    hasCharacteristics_toEuclideanOne_of_isLevyProcess hXm hX hT r
  have hcovR : R.cov = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [R, Kallenberg.Internal.Feller.scaleLevyTriple, hcov]
  have hlevy_suppR : R.levy (nonnegOrthant 1)ᶜ = 0 := by
    dsimp [R, Kallenberg.Internal.Feller.scaleLevyTriple]
    rw [hlevy_supp, mul_zero]
  have hνintR : ∫⁻ x, min ‖x‖ₑ 1 ∂R.levy < ∞ := by
    dsimp [R, Kallenberg.Internal.Feller.scaleLevyTriple]
    rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hνint
  let dER : EuclideanSpace ℝ (Fin 1) := (r : ℝ) • toEuclideanOne a
  have hdER : dER ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [dER, toEuclideanOne_apply]
    exact mul_nonneg r.coe_nonneg a.coe_nonneg
  have hintR : ∫ x in {x | ‖x‖ ≤ 1}, x ∂R.levy =
      (r : ℝ) • ∫ x in {x | ‖x‖ ≤ 1}, x ∂T.levy := by
    dsimp [R, Kallenberg.Internal.Feller.scaleLevyTriple]
    rw [setIntegral_smul_measure_real, ENNReal.toReal_ofReal r.coe_nonneg]
  have hdriftR : R.drift = dER + ∫ x in {x | ‖x‖ ≤ 1}, x ∂R.levy := by
    change (r : ℝ) • T.drift = dER + ∫ x in {x | ‖x‖ ≤ 1}, x ∂R.levy
    rw [hdrift, smul_add, hintR]
  have hLaplace := (laplaceTransform_eq_and_support_of_hasCharacteristics hcharR hcovR
    hlevy_suppR hνintR hdER hdriftR hu).1
  have hinner : inner ℝ u dER = (r : ℝ) * inner ℝ u (toEuclideanOne a) := by
    dsimp [dER]
    rw [inner_smul_right]
  simpa [R, hinner] using hLaplace

private lemma smul_mem_nonnegOrthant_one {s : ℝ} (hs : 0 ≤ s) {u : EuclideanSpace ℝ (Fin 1)}
    (hu : u ∈ nonnegOrthant 1) : s • u ∈ nonnegOrthant 1 := by
  intro i
  fin_cases i
  simp
  exact mul_nonneg hs (hu 0)

/-- [kallenberg2021], after Corollary 16.11: let `X` be a weakly `p`-stable subordinator such that
`X_1` is not almost surely constant. Then `X` is strictly `p`-stable iff its drift `a` is `0`. -/
theorem isStrictlyStable_iff_eq_zero_of_isSubordinator {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsSubordinator X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) {a : ℝ≥0} {ν : Measure ℝ}
    (hchar : HasNonnegCharacteristics (P.map (X 1)) a ν) {p : ℝ} (hp : 0 < p)
    (h : IsWeaklyStable X p P) : IsStrictlyStable X p P ↔ a = 0 := by
  obtain ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩ := hchar
  have hchar' : HasNonnegCharacteristics (P.map (X 1)) a ν :=
    ⟨Torth, hdriftOrth, hlevyOrth, hTorth⟩
  have hsupp := support_and_lintegral_of_hasNonnegCharacteristics hchar'
  obtain ⟨T, bT, hcovT, hdriftTb, hlevyT, hdriftT, hcharT0⟩ :=
    hasRealCharacteristics_data_of_hasNonnegCharacteristics hchar'
  let E := EuclideanSpace ℝ (Fin 1)
  let μE : Measure E := P.map (fun ω => toEuclideanOne (X 1 ω))
  have hmapE : μE = (P.map (X 1)).map toEuclideanOne := by
    dsimp [μE]
    rw [Measure.map_map continuous_toEuclideanOne.measurable (hXm 1)]
    rfl
  have hcharT : HasCharacteristics μE T := by
    rw [hmapE]
    exact hcharT0
  have hνint_T : ∫⁻ y : E, min ‖y‖ₑ 1 ∂T.levy < ∞ := by
    rw [hlevyT]
    rw [lintegral_map (by fun_prop) continuous_toEuclideanOne.measurable]
    have hfun : (fun x : ℝ => min ‖toEuclideanOne x‖ₑ 1) = fun x : ℝ => min ‖x‖ₑ 1 := by
      funext x
      have hnorm : ‖toEuclideanOne x‖ₑ = ‖x‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, norm_toEuclideanOne]
      rw [hnorm]
    simpa [hfun] using hsupp.2.2
  have horth_meas : MeasurableSet (nonnegOrthant 1)ᶜ :=
    (Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant (d := 1)).measurableSet.compl
  have hlevy_supp_T : T.levy (nonnegOrthant 1)ᶜ = 0 := by
    rw [hlevyT, Measure.map_apply continuous_toEuclideanOne.measurable horth_meas,
      toEuclideanOne_preimage_nonnegOrthant_compl]
    exact hsupp.1
  have hdEa : toEuclideanOne a ∈ nonnegOrthant 1 := by
    intro i
    fin_cases i
    simp [toEuclideanOne_apply, a.coe_nonneg]
  have hweak := (isWeaklyStable_iff_of_isSubordinator hXm hX hnd hchar' hp).mp h
  have hp1 : p < 1 := hweak.1
  obtain ⟨cpos, hcpos, hstable⟩ := hweak.2
  have hν_scale : ∀ r : ℝ≥0, 0 < r →
      ENNReal.ofReal (r : ℝ) • ν =
        ν.map (fun x : ℝ => ((r : ℝ) ^ p⁻¹) • x) := by
    intro r hr
    rw [hstable]
    exact smul_stableLevyMeasure hp cpos 0 hr
  have hlevyR_eq : ∀ r : ℝ≥0, 0 < r →
      (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy =
        T.levy.map (fun y : E => ((r : ℝ) ^ p⁻¹) • y) := by
    intro r hr
    let s : ℝ := (r : ℝ) ^ p⁻¹
    calc
      (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy
          = ENNReal.ofReal (r : ℝ) • T.levy := rfl
      _ = ENNReal.ofReal (r : ℝ) • (ν.map toEuclideanOne) := by rw [hlevyT]
      _ = (ENNReal.ofReal (r : ℝ) • ν).map toEuclideanOne := by
            rw [Measure.map_smul _ continuous_toEuclideanOne.measurable.aemeasurable]
      _ = (ν.map (fun x : ℝ => s • x)).map toEuclideanOne := by rw [hν_scale r hr]
      _ = (ν.map toEuclideanOne).map (fun y : E => s • y) := by
            rw [Measure.map_map continuous_toEuclideanOne.measurable
              (by fun_prop : Measurable fun x : ℝ => s • x)]
            rw [Measure.map_map (by fun_prop : Measurable fun y : E => s • y)
              continuous_toEuclideanOne.measurable]
            apply Measure.map_congr
            filter_upwards with x
            change toEuclideanOne (s • x) = s • toEuclideanOne x
            exact map_smul realToEuclidean s x
      _ = T.levy.map (fun y : E => s • y) := by rw [← hlevyT]
  have hLaplace_μE : ∀ v ∈ nonnegOrthant 1,
      laplaceTransform μE v =
        Real.exp (-inner ℝ v (toEuclideanOne a) +
          ∫ x, (Real.exp (-inner ℝ v x) - 1) ∂T.levy) := by
    intro v hv
    exact (laplaceTransform_eq_and_support_of_hasCharacteristics hcharT hcovT hlevy_supp_T
      hνint_T hdEa hdriftT hv).1
  have hμE_supp : μE (nonnegOrthant 1)ᶜ = 0 :=
    map_toEuclideanOne_supported_orthant (hXm 1) (hX.nonneg 1)
  constructor
  · intro hstrict
    have h2strict := (isStrictlyStable_iff_law_one hXm hX.toIsLevyProcess p).mp hstrict
      (2 : ℝ≥0) (by norm_num)
    let s : ℝ := (2 : ℝ) ^ p⁻¹
    let u : E := toEuclideanOne (1 : ℝ)
    have hu : u ∈ nonnegOrthant 1 := by
      intro i
      fin_cases i
      simp [u, toEuclideanOne_apply]
    let μ2 : Measure E := P.map (fun ω => toEuclideanOne (X 2 ω))
    let μs1 : Measure E := P.map (fun ω => toEuclideanOne (s * X 1 ω))
    have hμ2prob : IsProbabilityMeasure μ2 := by
      have hm : AEMeasurable (fun ω => toEuclideanOne (X 2 ω)) P :=
        (continuous_toEuclideanOne.measurable.comp (hXm 2)).aemeasurable
      exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    let instProbabilityμ2 : IsProbabilityMeasure μ2 := hμ2prob
    have hμs1prob : IsProbabilityMeasure μs1 := by
      have hm : AEMeasurable (fun ω => toEuclideanOne (s * X 1 ω)) P :=
        (continuous_toEuclideanOne.measurable.comp ((hXm 1).const_mul s)).aemeasurable
      exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
    let instProbabilityμs1 : IsProbabilityMeasure μs1 := hμs1prob
    have hLaw2embed : μ2 = μs1 := by
      dsimp [μ2, μs1]
      change P.map (toEuclideanOne ∘ X 2) =
        P.map (toEuclideanOne ∘ fun ω => s * X 1 ω)
      rw [← Measure.map_map continuous_toEuclideanOne.measurable (hXm 2),
        ← Measure.map_map continuous_toEuclideanOne.measurable ((hXm 1).const_mul s)]
      rw [h2strict.map_eq]
      rfl
    have hμs_eq : μs1 = μE.map (fun y : E => s • y) := by
      dsimp [μs1, μE]
      change P.map (fun ω => toEuclideanOne (s * X 1 ω)) =
        (P.map (fun ω => toEuclideanOne (X 1 ω))).map (fun y : E => s • y)
      have hmap_eq : (P.map (fun ω => toEuclideanOne (X 1 ω))).map (fun y : E => s • y) =
          P.map (fun ω => toEuclideanOne (s * X 1 ω)) := by
        change (P.map (toEuclideanOne ∘ X 1)).map (fun y : E => s • y) =
          P.map (toEuclideanOne ∘ fun ω => s * X 1 ω)
        rw [Measure.map_map (by fun_prop : Measurable fun y : E => s • y)
          (continuous_toEuclideanOne.measurable.comp (hXm 1))]
        apply Measure.map_congr
        filter_upwards with ω
        simp only [Function.comp_apply]
        change s • toEuclideanOne (X 1 ω) = toEuclideanOne (s * X 1 ω)
        exact (map_smul realToEuclidean s (X 1 ω)).symm
      exact hmap_eq.symm
    have hLaplace_2 := laplaceTransform_timeScale_of_hasCharacteristics hXm
      hX.toIsLevyProcess hcharT hcovT hlevy_supp_T hνint_T hdriftT (2 : ℝ≥0) hu
    have hLaplace_s1 : laplaceTransform μs1 u =
        Real.exp (-inner ℝ (s • u) (toEuclideanOne a) +
          ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy) := by
      rw [hμs_eq, laplaceTransform_map_smul]
      exact hLaplace_μE (s • u) (smul_mem_nonnegOrthant_one (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hu)
    have hLaplace_eq : laplaceTransform μ2 u = laplaceTransform μs1 u := by rw [hLaw2embed]
    have hint_map : ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂
          (Kallenberg.Internal.Feller.scaleLevyTriple T (2 : ℝ≥0)).levy =
        ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy := by
      have hR : (Kallenberg.Internal.Feller.scaleLevyTriple T (2 : ℝ≥0)).levy =
          Measure.map (fun y : E => s • y) T.levy := by
        simpa [s] using hlevyR_eq (2 : ℝ≥0) (by norm_num)
      rw [hR]
      rw [integral_map (by fun_prop : AEMeasurable (fun y : E => s • y) T.levy)
        (by fun_prop : Continuous fun x : E => Real.exp (-inner ℝ u x) - 1).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with x
      congr 2
      rw [inner_smul_left, inner_smul_right]
      simp
    have hArgs := hLaplace_eq
    rw [hLaplace_2, hLaplace_s1] at hArgs
    have hExp := Real.exp_injective hArgs
    rw [hint_map] at hExp
    have hinner_u : inner ℝ u (toEuclideanOne a) = (a : ℝ) := by
      dsimp [u]
      rw [inner_coordinate_one]
      simp [toEuclideanOne_apply]
    have hinner_su : inner ℝ (s • u) (toEuclideanOne a) = s * (a : ℝ) := by
      rw [inner_smul_left, hinner_u]
      simp
    rw [hinner_u, hinner_su] at hExp
    have ha_real : (a : ℝ) = 0 := by
      have hs_ne_two : s ≠ 2 := Ne.symm (two_ne_two_rpow_inv hp (ne_of_lt hp1))
      have hExp' : -2 * (a : ℝ) + ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy =
          -(s * (a : ℝ)) + ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy := by
        norm_num at hExp ⊢
        exact hExp
      have hmul : (s - 2) * (a : ℝ) = 0 := by nlinarith [hExp']
      have hsub : s - 2 ≠ 0 := sub_ne_zero.mpr hs_ne_two
      exact (mul_eq_zero.mp hmul).resolve_left hsub
    exact NNReal.coe_eq_zero.mp ha_real
  · intro ha
    have hstrict : IsStrictlyStable X p P := by
      rw [isStrictlyStable_iff_law_one hXm hX.toIsLevyProcess p]
      intro r hr
      let s : ℝ := (r : ℝ) ^ p⁻¹
      have hs : 0 < s := Real.rpow_pos_of_pos (by exact_mod_cast hr) _
      let μr : Measure E := P.map (fun ω => toEuclideanOne (X r ω))
      let μs1 : Measure E := P.map (fun ω => toEuclideanOne (s * X 1 ω))
      have hμrprob : IsProbabilityMeasure μr := by
        have hm : AEMeasurable (fun ω => toEuclideanOne (X r ω)) P :=
          (continuous_toEuclideanOne.measurable.comp (hXm r)).aemeasurable
        exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
      let instProbabilityμr : IsProbabilityMeasure μr := hμrprob
      have hμs1prob : IsProbabilityMeasure μs1 := by
        have hm : AEMeasurable (fun ω => toEuclideanOne (s * X 1 ω)) P :=
          (continuous_toEuclideanOne.measurable.comp ((hXm 1).const_mul s)).aemeasurable
        exact (Measure.isProbabilityMeasure_map_iff hm).2 inferInstance
      let instProbabilityμs1 : IsProbabilityMeasure μs1 := hμs1prob
      have hμr_supp : μr (nonnegOrthant 1)ᶜ = 0 :=
        map_toEuclideanOne_supported_orthant (hXm r) (hX.nonneg r)
      have hμs1_supp : μs1 (nonnegOrthant 1)ᶜ = 0 := by
        apply map_toEuclideanOne_supported_orthant ((hXm 1).const_mul s)
        filter_upwards [hX.nonneg 1] with ω hω
        exact mul_nonneg hs.le hω
      have hμs_eq : μs1 = μE.map (fun y : E => s • y) := by
        dsimp [μs1, μE]
        change P.map (fun ω => toEuclideanOne (s * X 1 ω)) =
          (P.map (fun ω => toEuclideanOne (X 1 ω))).map (fun y : E => s • y)
        have hmap_eq : (P.map (fun ω => toEuclideanOne (X 1 ω))).map
            (fun y : E => s • y) = P.map (fun ω => toEuclideanOne (s * X 1 ω)) := by
          change (P.map (toEuclideanOne ∘ X 1)).map (fun y : E => s • y) =
            P.map (toEuclideanOne ∘ fun ω => s * X 1 ω)
          rw [Measure.map_map (by fun_prop : Measurable fun y : E => s • y)
            (continuous_toEuclideanOne.measurable.comp (hXm 1))]
          apply Measure.map_congr
          filter_upwards with ω
          simp only [Function.comp_apply]
          change s • toEuclideanOne (X 1 ω) = toEuclideanOne (s * X 1 ω)
          exact (map_smul realToEuclidean s (X 1 ω)).symm
        exact hmap_eq.symm
      have hLaplace_eq : ∀ u ∈ nonnegOrthant 1,
          laplaceTransform μr u = laplaceTransform μs1 u := by
        intro u hu
        have hLaplace_r := laplaceTransform_timeScale_of_hasCharacteristics hXm
          hX.toIsLevyProcess hcharT hcovT hlevy_supp_T hνint_T hdriftT r hu
        have hLaplace_s1 : laplaceTransform μs1 u =
            Real.exp (-inner ℝ (s • u) (toEuclideanOne a) +
              ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy) := by
          rw [hμs_eq, laplaceTransform_map_smul]
          exact hLaplace_μE (s • u) (smul_mem_nonnegOrthant_one hs.le hu)
        rw [hLaplace_r, hLaplace_s1]
        congr 1
        have hint_map : ∫ x, (Real.exp (-inner ℝ u x) - 1) ∂
              (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy =
            ∫ x, (Real.exp (-inner ℝ (s • u) x) - 1) ∂T.levy := by
          have hR : (Kallenberg.Internal.Feller.scaleLevyTriple T r).levy =
              Measure.map (fun y : E => s • y) T.levy := by
            simpa [s] using hlevyR_eq r hr
          rw [hR]
          rw [integral_map (by fun_prop : AEMeasurable (fun y : E => s • y) T.levy)
            (by fun_prop : Continuous fun x : E => Real.exp (-inner ℝ u x) - 1).aestronglyMeasurable]
          apply integral_congr_ae
          filter_upwards with x
          congr 2
          rw [inner_smul_left, inner_smul_right]
          simp
        rw [hint_map]
        have hzeroE : toEuclideanOne a = 0 := by
          rw [show (a : ℝ) = 0 by exact_mod_cast ha, toEuclideanOne_zero]
        rw [hzeroE]
        simp
      have hμr_eq : μr = μs1 :=
        Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hμr_supp
          hμs1_supp hLaplace_eq
      have hreal_eq : P.map (X r) = P.map (fun ω => s * X 1 ω) := by
        apply measurableEmbedding_toEuclideanOne.map_injective
        rw [Measure.map_map continuous_toEuclideanOne.measurable (hXm r),
          Measure.map_map continuous_toEuclideanOne.measurable ((hXm 1).const_mul s)]
        exact hμr_eq
      exact ⟨(hXm r).aemeasurable, ((hXm 1).const_mul s).aemeasurable, hreal_eq⟩
    exact hstrict

end Kallenberg.Internal.LevyProcesses
