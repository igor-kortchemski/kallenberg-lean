/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Kallenberg.Internal.PointProcesses.CoxProcessCounts

/-! Auxiliary lemmas and the conditional Laplace-functional characterizations of Cox processes. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-! ### Auxiliary lemmas for the characterizations -/

/-- The identity random measure is almost surely boundedly finite under the Poisson kernel. -/
private lemma ae_isBoundedlyFinite_poissonKernel [Bornology S] [LocalizedSpace S] (μ : Measure S) :
    ∀ᵐ x ∂(poissonKernel S μ), x.IsBoundedlyFinite := by
  by_cases hμ : μ.IsBoundedlyFinite
  · exact ae_isBoundedlyFinite_of_isPoissonProcess
      ((isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ)
  · rw [(isPoissonKernel_poissonKernel (S := S)).1.eq_dirac_zero μ hμ]
    rw [ae_dirac_iff (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S))]
    exact inferInstance

/-- If the Laplace functional of `ξ` against every simple function over the bounded measurable sets
agrees with that of the Poisson kernel on every event of `η`, then `ξ` is a Cox process directed
by `η`. -/
theorem isCoxProcess_of_forall_integral_expNeg [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P)
    (h : ∀ (A : Set (Measure S)), MeasurableSet A → ∀ f : S → ℝ≥0,
      IsSimpleOver {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} f → (∀ s, f s ≤ 1) →
      ∫ ω in η ⁻¹' A, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
        ∫ ω in η ⁻¹' A,
          (∫ m : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m) ∂poissonKernel S (η ω)) ∂P) :
    IsCoxProcess ξ η P := by
  classical
  let C : Set (Set S) := {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B}
  have hC : IsDissectingSemiring C := isDissectingSemiring_boundedMeasurable
  have : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hηmeas : Measurable η := hη.measurable
  have hkey : ∀ (A : Set (Measure S)), MeasurableSet A → ∀ (B : Set (Measure S)), MeasurableSet B →
      P (η ⁻¹' A ∩ ξ ⁻¹' B) =
        ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P := by
    intro A hA B hB
    by_cases hA0 : P (η ⁻¹' A) = 0
    · rw [measure_mono_null Set.inter_subset_left hA0,
        setLIntegral_measure_zero (η ⁻¹' A) _ hA0]
    · have hAs : MeasurableSet (η ⁻¹' A) := hA.preimage hηmeas
      let P_A : Measure Ω := ProbabilityTheory.cond P (η ⁻¹' A)
      have : IsProbabilityMeasure P_A := cond_isProbabilityMeasure hA0
      have hξ_A : IsRandomMeasure ξ P_A :=
        ⟨hξ.measurable, ae_cond_of_ae hξ.ae_isBoundedlyFinite⟩
      have hη_A : IsRandomMeasure η P_A :=
        ⟨hη.measurable, ae_cond_of_ae hη.ae_isBoundedlyFinite⟩
      let Q_A : Measure (Measure S) := (P_A.map η).bind (poissonKernel S)
      have hid_A : IsRandomMeasure (fun m : Measure S => m) Q_A := by
        refine ⟨measurable_id, ?_⟩
        rw [ae_iff]
        have hset : MeasurableSet {m : Measure S | ¬ m.IsBoundedlyFinite} :=
          (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S)).compl
        rw [show Q_A = (P_A.map η).bind (poissonKernel S) from rfl,
          Measure.bind_apply hset (poissonKernel S).aemeasurable]
        have hzero : ∀ a : Measure S,
            poissonKernel S a {m : Measure S | ¬ m.IsBoundedlyFinite} = 0 := fun a =>
          (ae_iff.mp (ae_isBoundedlyFinite_poissonKernel a))
        simp only [hzero, lintegral_zero]
      have hLap_A : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
          ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P_A =
            ∫ m : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m) ∂Q_A := by
        intro f hf hfle
        have hf_meas : Measurable f := ((isSimpleOver_spec hC).1 f hf).1
        have hf_meas_enn : Measurable (fun s => (f s : ℝ≥0∞)) :=
          hf_meas.coe_nnreal_ennreal
        let F : Measure S → ℝ := fun m => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m)
        have hF_meas : Measurable F :=
          continuous_expNeg.measurable.comp
            (Measure.measurable_lintegral hf_meas_enn)
        have hF0 : ∀ m, 0 ≤ F m := fun m => expNeg_nonneg _
        have hF1 : ∀ m, F m ≤ 1 := fun m => expNeg_le_one _
        have hG_meas : Measurable (fun a : Measure S =>
            ∫ m : Measure S, F m ∂poissonKernel S a) :=
          hF_meas.stronglyMeasurable.integral_kernel.measurable
        have hL : ∫ ω, F (ξ ω) ∂P_A =
            (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A, F (ξ ω) ∂P :=
          integral_cond_eq (fun ω => F (ξ ω))
        have hR : ∫ m : Measure S, F m ∂Q_A =
            (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
              (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P := by
          rw [show Q_A = (P_A.map η).bind (poissonKernel S) from rfl]
          rw [integral_bind_of_mem_Icc hF_meas hF0 hF1]
          rw [integral_map hη_A.measurable.aemeasurable hG_meas.aestronglyMeasurable]
          rw [integral_cond_eq (fun ω => ∫ m : Measure S, F m ∂poissonKernel S (η ω))]
        calc
          ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P_A
              = ∫ ω, F (ξ ω) ∂P_A := rfl
          _ = (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A, F (ξ ω) ∂P := hL
          _ = (P (η ⁻¹' A)).toReal⁻¹ * ∫ ω in η ⁻¹' A,
                (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P := by
              rw [h A hA f hf hfle]
          _ = ∫ m : Measure S, F m ∂Q_A := hR.symm
          _ = ∫ m : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m) ∂Q_A := rfl
      have hident : IdentDistrib ξ id P_A Q_A :=
        identDistrib_of_integral_expNeg_eq_simple_le_one hξ_A hid_A hC hLap_A
      have hmap : P_A.map ξ = Q_A := by
        simpa using hident.map_eq
      have hLHS : P_A (ξ ⁻¹' B) =
          (P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ξ ⁻¹' B) := by
        dsimp only [P_A]
        rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
        congr 1
        rw [Measure.restrict_apply (hB.preimage hξ.measurable), Set.inter_comm]
      have hRHS : Q_A B =
          (P (η ⁻¹' A))⁻¹ * ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P := by
        rw [show Q_A = (P_A.map η).bind (poissonKernel S) from rfl]
        rw [Measure.bind_apply hB (poissonKernel S).aemeasurable]
        have hfun_meas : Measurable (fun a : Measure S => poissonKernel S a B) :=
          Kernel.measurable_coe (poissonKernel S) hB
        rw [lintegral_map hfun_meas hηmeas]
        dsimp only [P_A]
        rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
      have h1 : P_A (ξ ⁻¹' B) = Q_A B := by
        rw [← Measure.map_apply hξ.measurable hB, hmap]
      have h2 : (P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ξ ⁻¹' B) =
          (P (η ⁻¹' A))⁻¹ * ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P := by
        rw [← hLHS, ← hRHS, h1]
      have hcancel : P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ξ ⁻¹' B)) =
          P (η ⁻¹' A ∩ ξ ⁻¹' B) :=
        ENNReal.mul_inv_cancel_left hA0 (measure_ne_top P (η ⁻¹' A))
      have hcancel' : P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ *
          ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P) =
          ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P :=
        ENNReal.mul_inv_cancel_left hA0 (measure_ne_top P (η ⁻¹' A))
      calc
        P (η ⁻¹' A ∩ ξ ⁻¹' B)
            = P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ * P (η ⁻¹' A ∩ ξ ⁻¹' B)) := hcancel.symm
        _ = P (η ⁻¹' A) * ((P (η ⁻¹' A))⁻¹ *
              ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P) := by rw [h2]
        _ = ∫⁻ ω in η ⁻¹' A, poissonKernel S (η ω) B ∂P := hcancel'
  have hcondDistrib : HasCondDistrib ξ η (poissonKernel S) P := by
    refine ⟨hηmeas.aemeasurable.prodMk hξ.measurable.aemeasurable, ?_⟩
    apply Measure.ext_prod
    intro A B hA hB
    have hpair_meas : Measurable (fun ω : Ω => (η ω, ξ ω)) :=
      hηmeas.prodMk hξ.measurable
    have hL : (P.map (fun ω : Ω => (η ω, ξ ω))) (A ×ˢ B) =
        P (η ⁻¹' A ∩ ξ ⁻¹' B) := by
      rw [Measure.map_apply hpair_meas (hA.prod hB)]
      rfl
    have hR : ((P.map η) ⊗ₘ poissonKernel S) (A ×ˢ B) =
        ∫⁻ μ in A, poissonKernel S μ B ∂(P.map η) :=
      Measure.compProd_apply_prod hA hB
    rw [hL, hR, setLIntegral_map hA (Kernel.measurable_coe (poissonKernel S) hB) hηmeas]
    exact hkey A hA B hB
  exact ⟨hη, hξ.measurable, hcondDistrib⟩

/-! ### The Laplace functional of the Poisson kernel -/

/-- The number `e^{-x}` is `1 - (1 - e^{-x})` in `[0, ∞]`. -/
private lemma ofReal_expNeg_eq_one_sub_oneSubExpNeg (x : ℝ≥0∞) :
    ENNReal.ofReal (ENNReal.expNeg x) = 1 - ENNReal.oneSubExpNeg x := by
  rw [← expNegENN_eq_ofReal_expNeg, oneSubExpNeg_eq_expNegENN,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top (expNegENN_le_one x)]

/-- The Laplace functional of the Poisson kernel with boundedly finite intensity. -/
private lemma poissonKernel_expNeg_integral [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {f : S → ℝ≥0} (hf : Measurable f) :
    ∫ x : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x) ∂(poissonKernel S μ) =
      ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ) := by
  let ν : Measure (Measure S) := poissonKernel S μ
  have hprob : IsProbabilityMeasure ν :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel.isProbabilityMeasure μ
  have hproc : IsPoissonProcess (fun x : Measure S => x) μ ν :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have hf_enn : Measurable (fun s : S => (f s : ℝ≥0∞)) := hf.coe_nnreal_ennreal
  have hψ := lintegral_oneSubExpNeg_poisson hproc hf_enn
  have hmeas_g : Measurable (fun x : Measure S =>
      ENNReal.oneSubExpNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) :=
    measurable_oneSubExpNeg.comp (Measure.measurable_lintegral hf_enn)
  have hfin : ∫⁻ x : Measure S, ENNReal.oneSubExpNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x) ∂ν ≠ ∞ := by
    rw [hψ]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (oneSubExpNeg_le_one _)
  have hlin : ∫⁻ x : Measure S,
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) ∂ν =
      1 - ENNReal.oneSubExpNeg (∫⁻ s, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) ∂μ) := by
    have hpt : ∀ x : Measure S,
        ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) =
          1 - ENNReal.oneSubExpNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x) := fun x =>
      ofReal_expNeg_eq_one_sub_oneSubExpNeg _
    simp_rw [hpt]
    rw [lintegral_sub hmeas_g hfin (Eventually.of_forall fun x => oneSubExpNeg_le_one _),
      lintegral_one, hψ]
    simp
  have hlin' : ∫⁻ x : Measure S,
      ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) ∂ν =
      ENNReal.ofReal (ENNReal.expNeg
        (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ)) := by
    rw [hlin, ofReal_expNeg_eq_one_sub_oneSubExpNeg,
      lintegral_congr (fun s : S => (oneSubExpNeg_eq_ofReal (f s : ℝ≥0∞)).symm)]
  have hreal_eq : ∫ x : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x) ∂ν =
      (∫⁻ x : Measure S,
        ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => expNeg_nonneg _)
      (continuous_expNeg.measurable.comp
        (Measure.measurable_lintegral hf_enn)).aestronglyMeasurable
  calc
    ∫ x : Measure S, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x) ∂(poissonKernel S μ)
        = (∫⁻ x : Measure S,
            ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂x)) ∂ν).toReal :=
          hreal_eq
    _ = (ENNReal.ofReal (ENNReal.expNeg
          (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ))).toReal := by
          rw [hlin']
    _ = ENNReal.expNeg
          (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ) :=
          ENNReal.toReal_ofReal
            (expNeg_nonneg _)

/-! ### The conditional Laplace characterization -/

/-- Under the conditional Laplace formula, a bounded measurable set has finite `ξ`-mass almost
surely. -/
private lemma ae_apply_ne_top_of_condExp_expNeg [Bornology S]
    {ξ η : Ω → Measure S} (hξ : Measurable ξ) (hη : IsRandomMeasure η P)
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω))
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∀ᵐ ω ∂P, ξ ω B ≠ ∞ := by
  classical
  let t : ℕ → ℝ≥0 := fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹
  let f : ℕ → S → ℝ≥0 := fun n => B.indicator (fun _ => t n)
  let c : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 - Real.exp (-(t n : ℝ)))
  have hf_meas : ∀ n, Measurable (f n) := fun n => measurable_const.indicator hB
  have hf_supp : ∀ n, Bornology.IsBounded (Function.support (f n)) := by
    intro n
    refine hBb.subset ?_
    intro s hs
    by_contra hnot
    exact hs (by simp [f, hnot])
  have hEq : ∀ n : ℕ,
      ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) ∂P =
        ∫ ω, ENNReal.expNeg (c n * η ω B) ∂P := by
    intro n
    have hn := h (f n) (hf_meas n) (hf_supp n)
    have hf_eq : ∀ s : S, (f n s : ℝ≥0∞) =
        B.indicator (fun _ : S => (t n : ℝ≥0∞)) s := by
      intro s
      by_cases hs : s ∈ B <;> simp [f, hs]
    have hint1 : ∀ ω : Ω, ∫⁻ s, (f n s : ℝ≥0∞) ∂ξ ω = (t n : ℝ≥0∞) * ξ ω B := by
      intro ω
      rw [lintegral_congr (fun s => hf_eq s), lintegral_indicator_const hB (t n : ℝ≥0∞)]
    have hfun2 : ∀ s : S, ENNReal.ofReal (1 - ENNReal.expNeg (f n s : ℝ≥0∞)) =
        B.indicator (fun _ : S => c n) s := by
      intro s
      by_cases hs : s ∈ B
      · rw [Set.indicator_of_mem hs]
        simp only [f, Set.indicator_of_mem hs, c]
        rw [ENNReal.expNeg_coe]
      · rw [Set.indicator_of_notMem hs]
        have h0 : ENNReal.expNeg (0 : ℝ≥0∞) = 1 := by
          rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
          simp
        simp [f, hs, h0]
    have hint2 : ∀ ω : Ω,
        ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f n s : ℝ≥0∞)) ∂η ω = c n * η ω B := by
      intro ω
      rw [lintegral_congr (fun s => hfun2 s), lintegral_indicator_const hB (c n)]
    have hn' : P[fun ω => ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) |
        MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω => ENNReal.expNeg (c n * η ω B) := by
      filter_upwards [hn] with ω hω
      simpa [hint1, hint2] using hω
    calc
      ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) ∂P
          = ∫ ω, P[fun ω => ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) |
              MeasurableSpace.comap η inferInstance] ω ∂P :=
            (integral_condExp hη.measurable.comap_le).symm
      _ = ∫ ω, ENNReal.expNeg (c n * η ω B) ∂P := integral_congr_ae hn'
  have ht_real : Tendsto (fun n : ℕ => (t n : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [t, Function.comp_def, Nat.cast_add, Nat.cast_one, one_div] using h
  have ht_tendsto : Tendsto (fun n : ℕ => (t n : ℝ≥0∞)) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ht_real
    simpa [ENNReal.ofReal_coe_nnreal] using h
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hexp : Tendsto (fun n : ℕ => Real.exp (-(t n : ℝ))) atTop (𝓝 1) := by
      have hneg : Tendsto (fun n : ℕ => -(t n : ℝ)) atTop (𝓝 0) := by simpa using ht_real.neg
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto (0 : ℝ)).comp hneg
    have hc_real : Tendsto (fun n : ℕ => 1 - Real.exp (-(t n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    simpa [c] using ENNReal.tendsto_ofReal hc_real
  have hR : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg (c n * η ω B) ∂P) atTop (𝓝 1) := by
    let F : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg (c n * η ω B)
    have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
      intro n
      have hm : Measurable (fun ω : Ω => c n * η ω B) :=
        measurable_const.mul ((Measure.measurable_coe hB).comp hη.measurable)
      exact (continuous_expNeg.measurable.comp hm).aestronglyMeasurable
    have hFbound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ 1 := by
      intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    have hFlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 1) := by
      filter_upwards [hη.ae_isBoundedlyFinite] with ω hω
      have hfin : η ω B ≠ ∞ := ne_of_lt (hω.measure_lt_top_of_isBounded hBb)
      have hmul : Tendsto (fun n : ℕ => c n * η ω B) atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.mul_const hc_tendsto (Or.inr hfin)
        simpa using h
      have hlim := (continuous_expNeg.tendsto 0).comp hmul
      have h0 : ENNReal.expNeg 0 = 1 := by
        rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
        simp
      simpa [F, h0, Function.comp_def] using hlim
    have hInt := tendsto_integral_of_dominated_convergence (μ := P) (F := F)
      (f := fun _ : Ω => (1 : ℝ)) (fun _ => (1 : ℝ)) hFmeas (integrable_const 1) hFbound hFlim
    have hOne : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    simpa [F, hOne] using hInt
  have hset_meas : MeasurableSet {ω : Ω | ξ ω B ≠ ∞} := by
    have hcoe_meas : Measurable (fun ω : Ω => ξ ω B) := (Measure.measurable_coe hB).comp hξ
    have hpre : (fun ω : Ω => ξ ω B) ⁻¹' ({∞}ᶜ : Set ℝ≥0∞) = {ω : Ω | ξ ω B ≠ ∞} := by
      ext ω
      simp
    rw [← hpre]
    exact hcoe_meas (MeasurableSet.compl (measurableSet_singleton ∞))
  have hL : Tendsto (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) ∂P) atTop
      (𝓝 (P.real {ω : Ω | ξ ω B ≠ ∞})) := by
    let G : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B)
    let L : Ω → ℝ := ({ω : Ω | ξ ω B ≠ ∞} : Set Ω).indicator (fun _ => (1 : ℝ))
    have hGmeas : ∀ n, AEStronglyMeasurable (G n) P := by
      intro n
      have hm : Measurable (fun ω : Ω => (t n : ℝ≥0∞) * ξ ω B) :=
        measurable_const.mul ((Measure.measurable_coe hB).comp hξ)
      exact (continuous_expNeg.measurable.comp hm).aestronglyMeasurable
    have hGbound : ∀ n, ∀ᵐ ω ∂P, ‖G n ω‖ ≤ 1 := by
      intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    have hGlim : ∀ᵐ ω ∂P, Tendsto (fun n => G n ω) atTop (𝓝 (L ω)) := by
      refine Eventually.of_forall fun ω => ?_
      by_cases hω : ξ ω B = ∞
      · have ht_ne : ∀ n : ℕ, (t n : ℝ≥0∞) ≠ 0 := by
          intro n
          simp [t]
        have hzero : ∀ n, G n ω = 0 := by
          intro n
          simp only [G]
          rw [hω, ENNReal.mul_top (ht_ne n), ENNReal.expNeg_top]
        have hlim0 : Tendsto (fun n => G n ω) atTop (𝓝 0) := by
          simp [hzero]
        have hind : L ω = 0 := by
          simp [L, hω]
        rw [hind]
        exact hlim0
      · have hmul : Tendsto (fun n : ℕ => (t n : ℝ≥0∞) * ξ ω B) atTop (𝓝 0) := by
          have h := ENNReal.Tendsto.mul_const ht_tendsto (Or.inr hω)
          simpa using h
        have hlim1 := (continuous_expNeg.tendsto 0).comp hmul
        have h0 : ENNReal.expNeg 0 = 1 := by
          rw [show (0 : ℝ≥0∞) = ((0 : ℝ≥0) : ℝ≥0∞) by simp, ENNReal.expNeg_coe]
          simp
        have hind : L ω = 1 := by
          simp [L, hω]
        rw [hind]
        simpa [G, h0, Function.comp_def] using hlim1
    have hInt := tendsto_integral_of_dominated_convergence (μ := P) (F := G)
      (f := L) (fun _ => (1 : ℝ)) hGmeas (integrable_const 1) hGbound hGlim
    have hLint : ∫ ω, L ω ∂P = P.real {ω : Ω | ξ ω B ≠ ∞} := by
      rw [show L = ({ω : Ω | ξ ω B ≠ ∞} : Set Ω).indicator (fun _ => (1 : ℝ)) from rfl,
        integral_indicator_const (1 : ℝ) hset_meas, smul_eq_mul, mul_one]
    simpa [G, hLint] using hInt
  have hreal : P.real {ω : Ω | ξ ω B ≠ ∞} = 1 :=
    tendsto_nhds_unique hL (by
      have hEqfun : (fun n : ℕ => ∫ ω, ENNReal.expNeg ((t n : ℝ≥0∞) * ξ ω B) ∂P) =
          fun n : ℕ => ∫ ω, ENNReal.expNeg (c n * η ω B) ∂P := funext hEq
      rw [hEqfun]
      exact hR)
  have hPs : P {ω : Ω | ξ ω B ≠ ∞} = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp (by simpa [Measure.real_def] using hreal)
  have hcompl : P {ω : Ω | ξ ω B = ∞} = 0 := by
    have h := measure_compl hset_meas (measure_ne_top P {ω : Ω | ξ ω B ≠ ∞})
    have hset : {ω : Ω | ξ ω B = ∞} = {ω : Ω | ξ ω B ≠ ∞}ᶜ := by
      ext ω
      simp
    rw [hset, h, measure_univ, hPs, tsub_self]
  rw [ae_iff]
  simpa [not_not] using hcompl

/-- Check of `IsCoxProcess`: it is characterized by the conditional Laplace transforms. -/
theorem isCoxProcess_iff_condExp_expNeg [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : Measurable ξ) (hη : IsRandomMeasure η P) :
    IsCoxProcess ξ η P ↔ ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω) := by
  constructor
  · intro h f hf hfsupp
    have : IsMarkovKernel (poissonKernel S) :=
      (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
    let F : Measure S → ℝ := fun m => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m)
    let H : Measure S → ℝ := fun μ =>
      ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ)
    have hf_enn : Measurable (fun s : S => (f s : ℝ≥0∞)) := hf.coe_nnreal_ennreal
    have hg_meas : Measurable (fun s : S =>
        ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞))) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub
          (continuous_expNeg.measurable.comp hf_enn))
    have hF_meas : Measurable F :=
      continuous_expNeg.measurable.comp
        (Measure.measurable_lintegral hf_enn)
    have hFb : ∀ m : Measure S, |F m| ≤ 1 := by
      intro m
      rw [abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
    have hH_meas : Measurable H :=
      continuous_expNeg.measurable.comp
        (Measure.measurable_lintegral hg_meas)
    have hHX_int : Integrable (H ∘ η) P := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact ((hH_meas.comp h.directing.measurable).aemeasurable).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, Function.comp_apply,
          abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _
    have hInt : ∀ᵐ μ ∂(P.map η), ∫ m : Measure S, F m ∂(poissonKernel S μ) = H μ := by
      filter_upwards [ae_isBoundedlyFinite_map hη] with μ hμ
      exact poissonKernel_expNeg_integral hμ hf
    have hcond := condExp_comp_ae_eq_of_hasCondDistrib h.directing.measurable h.hasCondDistrib
      (F := F) hF_meas 1 hFb hH_meas hHX_int hInt
    simpa [F, H, Function.comp_def] using hcond
  · intro h
    have hξ_rm : IsRandomMeasure ξ P := by
      refine ⟨hξ, ?_⟩
      have hseq : ∀ k : ℕ, ∀ᵐ ω ∂P, ξ ω (LocalizedSpace.seq S k) ≠ ∞ :=
        fun k => ae_apply_ne_top_of_condExp_expNeg hξ hη h
          (LocalizedSpace.measurableSet_seq k) (LocalizedSpace.isBounded_seq k)
      filter_upwards [ae_all_iff.2 hseq] with ω hω
      exact Measure.isBoundedlyFinite_iff_seq.2 (fun n => lt_top_iff_ne_top.mpr (hω n))
    refine isCoxProcess_of_forall_integral_expNeg hξ_rm hη ?_
    intro A hA f hf hfle
    have hspec := (isSimpleOver_spec isDissectingSemiring_boundedMeasurable).1 f hf
    have hf_meas : Measurable f := hspec.1
    have hf_supp : Bornology.IsBounded (Function.support f) := hspec.2.2
    let F : Measure S → ℝ := fun m => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m)
    let H : Measure S → ℝ := fun μ =>
      ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s : ℝ≥0∞)) ∂μ)
    have hF_meas : Measurable F :=
      continuous_expNeg.measurable.comp
        (Measure.measurable_lintegral hf_meas.coe_nnreal_ennreal)
    have hcond : P[F ∘ ξ | MeasurableSpace.comap η inferInstance] =ᵐ[P] H ∘ η := by
      simpa [F, H, Function.comp_def] using h f hf_meas hf_supp
    have hcond' : P[F ∘ ξ | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        fun ω => ∫ m : Measure S, F m ∂poissonKernel S (η ω) := by
      refine hcond.trans ?_
      filter_upwards [hη.ae_isBoundedlyFinite] with ω hω
      simpa [F, H] using (poissonKernel_expNeg_integral hω hf_meas).symm
    have hset : MeasurableSet (η ⁻¹' A) := hA.preimage hη.measurable
    have hFint : Integrable (F ∘ ξ) P := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (hF_meas.comp hξ).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, Function.comp_apply,
          abs_of_nonneg (expNeg_nonneg _)]
        exact expNeg_le_one _
    have hAs_comap : MeasurableSet[MeasurableSpace.comap η inferInstance] (η ⁻¹' A) :=
      ⟨A, hA, rfl⟩
    have hsetInt : ∫ ω in η ⁻¹' A, F (ξ ω) ∂P =
        ∫ ω in η ⁻¹' A, P[F ∘ ξ | MeasurableSpace.comap η inferInstance] ω ∂P :=
      (setIntegral_condExp hη.measurable.comap_le hFint hAs_comap).symm
    have h2 : ∫ ω in η ⁻¹' A, P[F ∘ ξ | MeasurableSpace.comap η inferInstance] ω ∂P =
        ∫ ω in η ⁻¹' A, (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P := by
      apply setIntegral_congr_ae hset
      filter_upwards [hcond'] with ω hω _
      exact hω
    have h1 : ∫ ω in η ⁻¹' A, F (ξ ω) ∂P =
        ∫ ω in η ⁻¹' A, (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P :=
      hsetInt.trans h2
    simpa [F] using h1

end Kallenberg.Internal.PointProcesses
