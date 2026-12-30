/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Brownian.PathProperties
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses

/-! # Characteristics of a Lévy–Itô representation, uniqueness, and the matrix `σᵀ σ`

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.LevyItoRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Auxiliary lemmas for the counterexample to the uniqueness of `σᵀ σ` -/

private lemma toEuclideanLin_apply_coord {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (Matrix.toEuclideanLin A x) i = ∑ j, A i j * x j := by
  have h := Matrix.ofLp_toLpLin 2 2 A x
  change (Matrix.toEuclideanLin A x).ofLp = _ at h
  rw [h, Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]

private noncomputable def isoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt 2)⁻¹ • !![1, 1; 1, -1]

private noncomputable def sigmaM : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt 2, 0; 0, 0]

private noncomputable def sigmaMulIso : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 0]

private lemma isoMatrix_transpose : isoMatrix.transpose = isoMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isoMatrix]

private lemma sigmaM_mul_isoMatrix : sigmaM * isoMatrix = sigmaMulIso := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [isoMatrix, sigmaM, sigmaMulIso, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sigmaM_transpose_ne : sigmaM.transpose * sigmaM ≠ sigmaMulIso.transpose * sigmaMulIso := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sigmaM, sigmaMulIso, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma norm_toEuclideanLin_isoMatrix (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin isoMatrix x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin isoMatrix x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    rw [toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
    simp [isoMatrix, Fin.sum_univ_two]
    field_simp
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hnn := norm_nonneg (Matrix.toEuclideanLin isoMatrix x)
  have hx := norm_nonneg x
  nlinarith [sq_nonneg (‖Matrix.toEuclideanLin isoMatrix x‖ - ‖x‖)]

private lemma inner_toEuclideanLin_isoMatrix (x u : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (Matrix.toEuclideanLin isoMatrix x) u =
      inner ℝ x (Matrix.toEuclideanLin isoMatrix u) := by
  have hadj : (Matrix.toEuclideanLin isoMatrix).adjoint =
      Matrix.toEuclideanLin isoMatrix.transpose := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint isoMatrix]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have h := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin isoMatrix) x u
  rw [hadj, isoMatrix_transpose] at h
  calc inner ℝ (Matrix.toEuclideanLin isoMatrix x) u
      = inner ℝ u (Matrix.toEuclideanLin isoMatrix x) := real_inner_comm _ _
    _ = inner ℝ (Matrix.toEuclideanLin isoMatrix u) x := h.symm
    _ = inner ℝ x (Matrix.toEuclideanLin isoMatrix u) := real_inner_comm _ _

private lemma isBrownianVec_comp_isoMatrix {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB' : IsBrownianVec B' P) :
    IsBrownianVec (fun t ω => Matrix.toEuclideanLin isoMatrix (B' t ω)) P := by
  rw [Kallenberg.Internal.Brownian.isBrownianVec_iff] at hB' ⊢
  obtain ⟨hindep, hlaw, hcont⟩ := hB'
  have hcont' : ∀ᵐ ω ∂P, Continuous fun t => Matrix.toEuclideanLin isoMatrix (B' t ω) := by
    filter_upwards [hcont] with ω hω
    exact (Matrix.toEuclideanLin isoMatrix).toContinuousLinearMap.continuous.comp hω
  refine ⟨hindep.map (Matrix.toEuclideanLin isoMatrix).toContinuousLinearMap, fun t => ?_, hcont'⟩
  have hBt_aem : AEMeasurable (fun ω => Matrix.toEuclideanLin isoMatrix (B' t ω)) P :=
    (Matrix.toEuclideanLin isoMatrix).toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      (hlaw t).aemeasurable
  refine ⟨hBt_aem, ?_⟩
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply, integral_map hBt_aem (by fun_prop)]
  simp_rw [inner_toEuclideanLin_isoMatrix]
  rw [← integral_map (hlaw t).aemeasurable (f := fun x : EuclideanSpace ℝ (Fin 2) =>
      cexp (↑(inner ℝ x (Matrix.toEuclideanLin isoMatrix u)) * I)) (by fun_prop),
    ← charFun_apply, (hlaw t).map_eq,
    Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one,
    Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one,
    norm_toEuclideanLin_isoMatrix]

private lemma isLevyMeasure_zero {d : ℕ} :
    (0 : Measure (EuclideanSpace ℝ (Fin d))).IsLevyMeasure where
  zero := by simp
  lintegral_lt_top := by simp

private lemma tendstoInMeasure_zero {Ω E : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace E] [Zero E]
    {P : Measure Ω} {l : Filter (ℝ)} :
    TendstoInMeasure P (fun (_r : ℝ) (_ω : Ω) ↦ (0 : E)) l 0 := by
  intro ε hε
  have hzero : (fun i : ℝ => P {x : Ω | ε ≤ edist ((fun _ _ => (0 : E)) i x) ((0 : Ω → E) x)}) =
      fun _ => 0 := by
    funext i
    simp [edist_self, ne_of_gt hε]
  rw [hzero]
  exact tendsto_const_nhds

private lemma isCompensatedJumpIntegral_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : η = fun _ ↦ 0) :
    IsCompensatedJumpIntegral (fun _ _ => (0 : EuclideanSpace ℝ (Fin d))) η P := by
  subst hη
  have hbind_zero : P.bind (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))) = 0 :=
    Measure.bind_zero_right P
  have hfix : (P.bind (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))))).fixedSites = ∅ := by
    rw [hbind_zero]
    simp [Measure.fixedSites]
  rw [isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix]
  constructor
  · filter_upwards with ω
    exact IsCadlag.const
  · intro t
    have hfun : (fun (r : ℝ) (ω : Ω) => compensatedJumpSum
        (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
        (P.bind (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))))
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t) = fun _ _ => 0 := by
      funext r ω
      simp [compensatedJumpSum, hbind_zero]
    rw [hfun]
    exact tendstoInMeasure_zero

/-- [kallenberg2021], Theorem 16.2, uniqueness, the reading with `σᵀ σ` does not hold: one process
can have two representations with different matrices `σᵀ σ`. For instance `σ_1 = diag(√2, 0)`, and
`σ_2` with rows `(1, 1)` and `(0, 0)`, satisfy `σ_1 σ_1ᵀ = σ_2 σ_2ᵀ`. -/
theorem exists_isLevyItoRepresentation_transpose_mul_self_ne :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X B B' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)) (σ σ' : Matrix (Fin 2) (Fin 2) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 2)))), IsProbabilityMeasure P ∧
        IsLevyItoRepresentation X b σ ν B η P ∧ IsLevyItoRepresentation X b σ' ν B' η P ∧
          σ.transpose * σ ≠ σ'.transpose * σ' := by
  obtain ⟨Ω, mΩ, P, B', hP, hB'm, hB'0, hB'c, hB'⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous 2
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := 0
  let η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 2))) := fun _ => 0
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω => Matrix.toEuclideanLin isoMatrix (B' t ω)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω => Matrix.toEuclideanLin sigmaMulIso (B' t ω)
  have hν : ν.IsLevyMeasure := isLevyMeasure_zero
  have hlevy_zero : levyIntensity ν = 0 := by
    simp [ν, levyIntensity]
  have hη : IsPoissonProcess η (levyIntensity ν) P := by
    rw [hlevy_zero]
    exact isPoissonProcess_zero
  have hB : IsBrownianVec B P := isBrownianVec_comp_isoMatrix hB'
  have hcomp : ∀ (v : EuclideanSpace ℝ (Fin 2)),
      Matrix.toEuclideanLin sigmaM (Matrix.toEuclideanLin isoMatrix v) =
        Matrix.toEuclideanLin sigmaMulIso v := by
    intro v
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, sigmaM_mul_isoMatrix]
  have hZ : IsCompensatedJumpIntegral (fun _ _ => (0 : EuclideanSpace ℝ (Fin 2))) η P :=
    isCompensatedJumpIntegral_zero rfl
  have hae : ∀ᵐ ω ∂P, ∀ t, X t ω = (t : ℝ) • b + Matrix.toEuclideanLin sigmaM (B t ω) +
      (fun _ _ => (0 : EuclideanSpace ℝ (Fin 2))) t ω := by
    filter_upwards with ω t
    simp [X, B, b, hcomp]
  have hindep : IndepFun (fun ω t ↦ B t ω) η P := by
    simpa [η] using indepFun_const_right (fun ω t ↦ B t ω)
      (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 2))))
  have hRep : IsLevyItoRepresentation X b sigmaM ν B η P :=
    { isLevyMeasure := hν
      isBrownianVec := hB
      isPoissonProcess := hη
      indepFun := hindep
      ae_eq := ⟨fun _ _ => 0, hZ, hae⟩ }
  have hae' : ∀ᵐ ω ∂P, ∀ t, X t ω = (t : ℝ) • b + Matrix.toEuclideanLin sigmaMulIso (B' t ω) +
      (fun _ _ => (0 : EuclideanSpace ℝ (Fin 2))) t ω := by
    filter_upwards with ω t
    simp [X, b]
  have hRep' : IsLevyItoRepresentation X b sigmaMulIso ν B' η P :=
    { isLevyMeasure := hν
      isBrownianVec := hB'
      isPoissonProcess := hη
      indepFun := by
        simpa [η] using indepFun_const_right (fun ω t ↦ B' t ω)
          (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 2))))
      ae_eq := ⟨fun _ _ => 0, hZ, hae'⟩ }
  exact ⟨Ω, mΩ, P, X, B, B', b, sigmaM, sigmaMulIso, ν, η, hP, hRep, hRep', sigmaM_transpose_ne⟩

/-! ### Auxiliary lemmas for the characteristic function of a Lévy–Itô representation -/

section CharacteristicHelpers

variable {d : ℕ}

private lemma map_restrict_Ioc_jumpValue {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [SigmaFinite ν] (hν0 : ν {0} = 0) :
    (((levyIntensity ν).restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)) = ν := by
  let E := EuclideanSpace ℝ (Fin d)
  have : SFinite (ν.comap JumpVector.val) := sfinite_comap_jumpVector_val
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 1 ×ˢ Set.univ
  have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have h1 : (levyIntensity ν).restrict A =
      (lebesgueNNReal.restrict (Set.Ioc 0 (1 : ℝ≥0))).prod (ν.comap JumpVector.val) := by
    rw [levyIntensity]
    have h := Measure.prod_restrict (μ := lebesgueNNReal) (ν := ν.comap JumpVector.val)
      (s := Set.Ioc 0 (1 : ℝ≥0)) (t := Set.univ)
    rw [Measure.restrict_univ] at h
    simpa [A] using h.symm
  have hmap_snd : Measure.map Prod.snd
      ((lebesgueNNReal.restrict (Set.Ioc 0 (1 : ℝ≥0))).prod (ν.comap JumpVector.val)) =
      ν.comap JumpVector.val := by
    rw [Measure.map_snd_prod, Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hcomp : (fun p : ℝ≥0 × JumpVector E => p.2.val) =
      (JumpVector.val : JumpVector E → E) ∘ Prod.snd := rfl
  rw [h1, hcomp, ← Measure.map_map JumpVector.measurable_val measurable_snd, hmap_snd]
  have hemb : MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
    MeasurableEmbedding.subtype_coe (MeasurableSet.compl (measurableSet_singleton (0 : E)))
  rw [hemb.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have hrange : Set.range (JumpVector.val : JumpVector E → E) = {x : E | x ≠ 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hrange]
  simp [hν0]

private lemma measurableSet_annulus (ε : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖ ∧ ‖x‖ ≤ 1} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private lemma measurableSet_gt_one :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

private lemma preimage_annulus_inter_shell (ε : ℝ) :
    (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) ⁻¹'
        {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖ ∧ ‖x‖ ≤ 1} ∩ (Set.Ioc 0 1 ×ˢ Set.univ) =
      jumpShell (EuclideanSpace ℝ (Fin d)) ε 1 := by
  ext p
  simp [jumpShell]
  tauto

private lemma preimage_gt_one_inter :
    (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) ⁻¹'
        {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} ∩ (Set.Ioc 0 1 ×ˢ Set.univ) =
      largeJumps (EuclideanSpace ℝ (Fin d)) 1 := by
  rw [largeJumps_eq_prod (E := EuclideanSpace ℝ (Fin d))]
  ext p
  simp
  tauto

private lemma integral_inter_map_jumpValue (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (γ : Set (EuclideanSpace ℝ (Fin d))) (hγ : MeasurableSet γ) :
    ∫ x in γ, x ∂(((μ.restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val))) =
      ∫ p in (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) ⁻¹' γ ∩
        (Set.Ioc 0 1 ×ˢ Set.univ), p.2.val ∂μ := by
  rw [setIntegral_map hγ (by fun_prop) measurable_jump_val.aemeasurable]
  have hγ' : MeasurableSet ((fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) ⁻¹' γ) :=
    measurable_jump_val hγ
  rw [Measure.restrict_restrict hγ']

private lemma ae_compensatedJumpSum_eq_etaE {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity ν) P)
    {ε : ℝ} (hε0 : 0 < ε) :
    ∀ᵐ ω ∂P, compensatedJumpSum (η ω) (levyIntensity ν)
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) ε) 1 =
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖ ∧ ‖x‖ ≤ 1},
          x ∂(((η ω).restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map
            (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val))) -
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) +
        ∫ x in {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖},
          x ∂(((η ω).restrict (Set.Ioc 0 1 ×ˢ Set.univ)).map
            (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : ℝ≥0 × JumpVector E → E := fun p => p.2.val
  let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 1 ×ˢ Set.univ
  have hμbf : (levyIntensity ν).IsBoundedlyFinite := (Kallenberg.Internal.LevyProcesses.isJumpIntensity_levyIntensity hν).2.1
  have hsig : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  have hmap_intensity : ((levyIntensity ν).restrict A).map g = ν := map_restrict_Ioc_jumpValue hν.zero
  have hμA : levyIntensity ν (jumpShell E ε 1 ∪ largeJumps E 1) ≠ ∞ := by
    have hlt := hμbf.measure_lt_top_of_isBounded (isBounded_jumpShell_union_largeJumps E hε0 1)
    exact hlt.ne
  have hInt_union := (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hη
    ((measurableSet_jumpShell _ ε 1).union (measurableSet_largeJumps _ 1)) hμA
    measurable_jump_val (0 : E)).2.1
  have hdisj : Disjoint (jumpShell E ε 1) (largeJumps E 1) := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hp2 : ‖p.2.val‖ ≤ 1 := hp.2.2
    have hq2 : 1 < ‖p.2.val‖ := hq.2
    linarith
  filter_upwards [ae_compensatedJumpSum_eq_integral_union hη hμbf hε0 1, hInt_union]
    with ω hcomp hint
  have hintS : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (jumpShell E ε 1) (η ω) :=
    hint.mono_set Set.subset_union_left
  have hintL : IntegrableOn (fun p : ℝ≥0 × JumpVector E => p.2.val) (largeJumps E 1) (η ω) :=
    hint.mono_set Set.subset_union_right
  have hsplit : ∫ p in jumpShell E ε 1 ∪ largeJumps E 1, p.2.val ∂η ω =
      ∫ p in jumpShell E ε 1, p.2.val ∂η ω + ∫ p in largeJumps E 1, p.2.val ∂η ω :=
    setIntegral_union hdisj (measurableSet_largeJumps _ 1) hintS hintL
  have hshell : (∫ x in {x : E | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂(((η ω).restrict A).map g)) =
      ∫ p in jumpShell E ε 1, p.2.val ∂η ω := by
    rw [integral_inter_map_jumpValue (η ω) _ (measurableSet_annulus ε), preimage_annulus_inter_shell ε]
  have hlarge : (∫ x in {x : E | 1 < ‖x‖}, x ∂(((η ω).restrict A).map g)) =
      ∫ p in largeJumps E 1, p.2.val ∂η ω := by
    rw [integral_inter_map_jumpValue (η ω) _ measurableSet_gt_one, preimage_gt_one_inter]
  have hconst : (∫ x in {x : E | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) =
      ∫ p in jumpShell E ε 1, p.2.val ∂(levyIntensity ν) := by
    have h := integral_inter_map_jumpValue (levyIntensity ν) {x : E | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
      (measurableSet_annulus ε)
    rw [hmap_intensity, preimage_annulus_inter_shell ε] at h
    exact h
  rw [hcomp, hsplit, hshell, hlarge, hconst]
  abel

end CharacteristicHelpers

private lemma norm_toEuclideanLin_transpose_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin A.transpose u‖ ^ 2 =
      ∑ i, ∑ j, u i * (A * A.transpose) i j * u j := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i, (Matrix.toEuclideanLin A.transpose u) i = ∑ j, A j i * u j := by
    intro i
    rw [toEuclideanLin_apply_coord]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply]
  simp_rw [hcoord]
  have hstep1 : ∀ i, (∑ j, A j i * u j) ^ 2 = ∑ j, ∑ k, (A j i * A k i) * u j * u k := by
    intro i
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  calc ∑ i, (∑ j, A j i * u j) ^ 2
      = ∑ i, ∑ j, ∑ k, (A j i * A k i) * u j * u k := by
        simp_rw [hstep1]
    _ = ∑ j, ∑ k, (∑ i, A j i * A k i) * u j * u k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = ∑ j, ∑ k, u j * (A * A.transpose) j k * u k := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hfac : (∑ i, A j i * A k i) = (∑ i, A j i * A.transpose i k) := by
          exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]
        rw [hfac, ← Matrix.mul_apply]
        ring

private lemma inner_toEuclideanLin_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin A x) u =
      inner ℝ x (Matrix.toEuclideanLin A.transpose u) := by
  have hadj : (Matrix.toEuclideanLin A).adjoint =
      Matrix.toEuclideanLin A.transpose := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have h := LinearMap.adjoint_inner_left (Matrix.toEuclideanLin A) x u
  rw [hadj] at h
  calc inner ℝ (Matrix.toEuclideanLin A x) u
      = inner ℝ u (Matrix.toEuclideanLin A x) := real_inner_comm _ _
    _ = inner ℝ (Matrix.toEuclideanLin A.transpose u) x := h.symm
    _ = inner ℝ x (Matrix.toEuclideanLin A.transpose u) := real_inner_comm _ _

private lemma charFun_toEuclideanLin_brownian {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (A : Matrix (Fin d) (Fin d) ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω => Matrix.toEuclideanLin A (B 1 ω)) u =
      cexp (-(∑ i, ∑ j, u i * (A * A.transpose) i j * u j : ℝ) / 2) := by
  have hB1 : HasLaw (B 1) (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
    (Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.1 1
  have hA_aem : AEMeasurable (fun ω => Matrix.toEuclideanLin A (B 1 ω)) P :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.measurable.comp_aemeasurable hB1.aemeasurable
  rw [charFun_apply, integral_map hA_aem (by fun_prop)]
  simp_rw [inner_toEuclideanLin_transpose]
  rw [← integral_map hB1.aemeasurable (f := fun x : EuclideanSpace ℝ (Fin d) =>
      cexp (↑(inner ℝ x (Matrix.toEuclideanLin A.transpose u)) * I)) (by fun_prop),
    ← charFun_apply, hB1.map_eq]
  have hS : ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Kallenberg.Internal.Brownian.posSemidef_smul_one 1
  rw [charFun_multivariateGaussian hS (Matrix.toEuclideanLin A.transpose u)]
  have hdot : (Matrix.toEuclideanLin A.transpose u).ofLp ⬝ᵥ
      ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (Matrix.toEuclideanLin A.transpose u).ofLp =
      ∑ i, ∑ j, u i * (A * A.transpose) i j * u j := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, one_mul]
    have hdot' : (Matrix.toEuclideanLin A.transpose u).ofLp ⬝ᵥ
        (Matrix.toEuclideanLin A.transpose u).ofLp =
        ‖Matrix.toEuclideanLin A.transpose u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [hdot', norm_toEuclideanLin_transpose_sq]
  rw [hdot]
  simp [neg_div]

private lemma indepFun_integral_restrict_of_poisson {Ω S E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) {f : S → E} (hf : Measurable f) {g : S → F} (hg : Measurable g) :
    IndepFun (fun ω ↦ ∫ x in A, f x ∂η ω) (fun ω ↦ ∫ x in B, g x ∂η ω) P := by
  have h := Kallenberg.Internal.InfinitelyDivisible.indepFun_restrict_poisson hη hA hB hAB
  have hf' : Measurable fun ρ : Measure S ↦ ∫ x, f x ∂ρ :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure hf
  have hg' : Measurable fun ρ : Measure S ↦ ∫ x, g x ∂ρ :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure hg
  have hcomp := h.comp hf' hg'
  simpa [Function.comp_def] using hcomp

private lemma charFun_poissonIntegral_eq {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {k : ℕ} {η : Ω → Measure S} {ν : Measure S} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {A : Set S} (hA : MeasurableSet A) (hνA : ν A ≠ ∞)
    {f : S → EuclideanSpace ℝ (Fin k)} (hf : Measurable f) (u : EuclideanSpace ℝ (Fin k)) :
    charFun (P.map fun ω ↦ ∫ x in A, f x ∂η ω) u =
      cexp (∫ x in A, (cexp (⟪u, f x⟫ * I) - 1) ∂ν) := by
  have hsupp := Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hA hνA hf u
  rw [charFun_apply, integral_map hsupp.1 (by fun_prop)]
  have hchar : ∫ ω, cexp (↑⟪(∫ x in A, f x ∂η ω), u⟫ * I) ∂P =
      ∫ ω, cexp (↑⟪u, ∫ x in A, f x ∂η ω⟫ * I) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [real_inner_comm]
  rw [hchar]
  exact hsupp.2.2

private lemma charFun_map_fun_add_const {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : AEMeasurable f P)
    (r u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ f ω + r) u =
      charFun (P.map f) u * cexp ((inner ℝ r u : ℝ) * I) := by
  have hfr : AEMeasurable (fun ω ↦ f ω + r) P := hf.add aemeasurable_const
  rw [charFun_apply, charFun_apply, integral_map hfr (by fun_prop),
    integral_map hf (by fun_prop)]
  have hpt : ∀ ω, cexp (⟪f ω + r, u⟫ * I) =
      cexp (⟪f ω, u⟫ * I) * cexp ((inner ℝ r u : ℝ) * I) := by
    intro ω
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_left]
    simp only [ofReal_add, add_mul]
  simp_rw [hpt]
  rw [integral_mul_const]

private lemma charFun_add_poissonIntegrals {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hη : IsPoissonProcess η ν P) {ζ : Ω → EuclideanSpace ℝ (Fin d)}
    (hζ : AEMeasurable ζ P) (hindep : IndepFun ζ η P)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B)
    (hY : AEMeasurable (fun ω ↦ ∫ x in A, x ∂η ω) P)
    (hL : AEMeasurable (fun ω ↦ ∫ x in B, x ∂η ω) P)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ ζ ω + (∫ x in A, x ∂η ω) + (∫ x in B, x ∂η ω)) u =
      charFun (P.map ζ) u * charFun (P.map fun ω ↦ ∫ x in A, x ∂η ω) u *
        charFun (P.map fun ω ↦ ∫ x in B, x ∂η ω) u := by
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in A, x ∂η ω
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in B, x ∂η ω
  have hYL : IndepFun Y L P :=
    indepFun_integral_restrict_of_poisson hη hA hB hAB measurable_id measurable_id
  have hζ_pair : IndepFun ζ (fun ω ↦ ((η ω).restrict A, (η ω).restrict B)) P := by
    have hpair : Measurable fun ρ : Measure (EuclideanSpace ℝ (Fin d)) ↦
        (ρ.restrict A, ρ.restrict B) :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA).prodMk
        (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB)
    have h := hindep.comp measurable_id hpair
    simpa [Function.comp_def, id_eq] using h
  let ψ : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) := fun p =>
    (∫ x in A, x ∂p.1) + (∫ x in B, x ∂p.2)
  have hψ : Measurable ψ := by
    have h1 : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        Measure (EuclideanSpace ℝ (Fin d)) => ∫ x in A, x ∂p.1 :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure measurable_id hA).comp measurable_fst
    have h2 : Measurable fun p : Measure (EuclideanSpace ℝ (Fin d)) ×
        Measure (EuclideanSpace ℝ (Fin d)) => ∫ x in B, x ∂p.2 :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure measurable_id hB).comp measurable_snd
    exact h1.add h2
  have hζ_YL0 : IndepFun ζ (fun ω ↦ ψ ((η ω).restrict A, (η ω).restrict B)) P := by
    have h := hζ_pair.comp measurable_id hψ
    simpa [Function.comp_def, id_eq] using h
  have hrestrictA : ∀ ω, ∫ x in A, x ∂(η ω).restrict A = ∫ x in A, x ∂η ω := by
    intro ω
    rw [Measure.restrict_restrict hA, Set.inter_self]
  have hrestrictB : ∀ ω, ∫ x in B, x ∂((η ω).restrict B) = ∫ x in B, x ∂η ω := by
    intro ω
    rw [Measure.restrict_restrict hB, Set.inter_self]
  have hζ_YL : IndepFun ζ (fun ω ↦ Y ω + L ω) P := by
    refine hζ_YL0.congr (ae_of_all _ fun _ => rfl) ?_
    refine ae_of_all _ fun ω => ?_
    simp only [ψ, Y, L, hrestrictA, hrestrictB]
  have hY_add_L : AEMeasurable (fun ω ↦ Y ω + L ω) P := hY.add hL
  have hchar_ζ_YL := hζ_YL.charFun_map_fun_add_eq_mul hζ hY_add_L
  have hchar_YL := hYL.charFun_map_fun_add_eq_mul hY hL
  have hfun : (fun ω ↦ ζ ω + Y ω + L ω) = fun ω ↦ ζ ω + (Y ω + L ω) := by
    funext ω; rw [add_assoc]
  change charFun (P.map fun ω ↦ ζ ω + Y ω + L ω) u = _
  rw [hfun]
  rw [show charFun (P.map fun ω ↦ ζ ω + (Y ω + L ω)) u =
      charFun (P.map ζ) u * charFun (P.map fun ω ↦ Y ω + L ω) u from by
    exact congrFun hchar_ζ_YL u]
  rw [show charFun (P.map fun ω ↦ Y ω + L ω) u =
      charFun (P.map Y) u * charFun (P.map L) u from by
    exact congrFun hchar_YL u]
  ring

private lemma charFun_characteristics_step {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {η : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {P : Measure Ω} [IsProbabilityMeasure P]
    (hν : ν.IsLevyMeasure) (hη : IsPoissonProcess η ν P)
    {ζ : Ω → EuclideanSpace ℝ (Fin d)} (hζ : AEMeasurable ζ P) (hindep : IndepFun ζ η P)
    {ε : ℝ} (hε : 0 < ε) {drift : EuclideanSpace ℝ (Fin d)}
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map fun ω ↦ drift + ζ ω +
        ((∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂η ω) - (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) +
          (∫ x in {x | 1 < ‖x‖}, x ∂η ω)) u =
      charFun (P.map ζ) u *
        cexp ((inner ℝ drift u : ℝ) * I) *
        cexp (∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1},
          (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) *
        cexp (∫ x in {x | 1 < ‖x‖},
          (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) *
        cexp (- ∫ x in {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν) := by
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | 1 < ‖x‖}
  let Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in A, x ∂η ω
  let L : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ∫ x in B, x ∂η ω
  let m : EuclideanSpace ℝ (Fin d) := ∫ x in A, x ∂ν
  have hAmeas : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isClosed_le continuous_norm continuous_const).measurableSet
  have hBmeas : MeasurableSet B := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hxA hxB => ?_
    exact (not_lt_of_ge hxA.2) hxB
  have hνA : ν A ≠ ∞ := Kallenberg.Internal.InfinitelyDivisible.levy_measure_annulus_ne_top hν hε
  have hνB : ν B ≠ ∞ := Kallenberg.Internal.InfinitelyDivisible.levy_measure_gt_one_ne_top hν
  have hY : AEMeasurable Y P :=
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hAmeas hνA measurable_id 0).1
  have hL : AEMeasurable L P :=
    (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson hη hBmeas hνB measurable_id 0).1
  have hAchar : charFun (P.map Y) u =
      cexp (∫ x in A, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) :=
    charFun_poissonIntegral_eq hη hAmeas hνA measurable_id u
  have hBchar : charFun (P.map L) u =
      cexp (∫ x in B, (cexp ((inner ℝ u x : ℝ) * I) - 1) ∂ν) :=
    charFun_poissonIntegral_eq hη hBmeas hνB measurable_id u
  have hstep1 : charFun (P.map fun ω ↦ ζ ω + Y ω + L ω) u =
      charFun (P.map ζ) u * charFun (P.map Y) u * charFun (P.map L) u :=
    charFun_add_poissonIntegrals hη hζ hindep hAmeas hBmeas hAB hY hL u
  have hf : AEMeasurable (fun ω ↦ ζ ω + Y ω + L ω) P := (hζ.add hY).add hL
  have hstep2 := charFun_map_fun_add_const hf (drift - m) u
  have hAfin : IsFiniteMeasure (ν.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hνA⟩
  have hint_id : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (ν.restrict A) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem hAmeas] with x hx
    simpa using hx.2
  have hm_complex : ((inner ℝ m u : ℝ) : ℂ) * I =
      ∫ x in A, ((inner ℝ x u : ℝ) : ℂ) * I ∂ν :=
    Kallenberg.Internal.InfinitelyDivisible.complex_inner_integral_eq_integral hint_id u
  have hcomm : ∫ x in A, ((inner ℝ x u : ℝ) : ℂ) * I ∂ν =
      ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    exact congrArg (fun r : ℝ => (r : ℂ) * I) (real_inner_comm x u).symm
  have hinner_complex : ((inner ℝ (drift - m) u : ℝ) : ℂ) * I =
      ((inner ℝ drift u : ℝ) : ℂ) * I -
        ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν := by
    rw [inner_sub_left]
    push_cast
    rw [sub_mul, hm_complex, hcomm]
  have hcexp_shift : cexp (((inner ℝ (drift - m) u : ℝ) : ℂ) * I) =
      cexp (((inner ℝ drift u : ℝ) : ℂ) * I) *
        cexp (- ∫ x in A, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν) := by
    rw [hinner_complex, sub_eq_add_neg, Complex.exp_add]
  have hfun : (fun ω : Ω ↦ drift + ζ ω + (Y ω - m) + L ω) =
      fun ω => (ζ ω + Y ω + L ω) + (drift - m) := by
    funext ω; abel
  rw [hfun, hstep2, hstep1, hAchar, hBchar, hcexp_shift]
  ring

-- Now the main theorem
section Main

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private lemma integrableOn_annulus_cexp_sub_one {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) (ε : ℝ) (hε : 0 < ε) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        cexp ((inner ℝ u x : ℝ) * I) - 1) (ν.restrict {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}) := by
  have hfin : IsFiniteMeasure (ν.restrict {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (Kallenberg.Internal.InfinitelyDivisible.levy_measure_annulus_ne_top hν hε)⟩
  refine (integrable_const (2 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards with x
  have hnorm : ‖cexp ((inner ℝ u x : ℝ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  calc ‖cexp ((inner ℝ u x : ℝ) * I) - 1‖
      ≤ ‖cexp ((inner ℝ u x : ℝ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm, norm_one]; norm_num

private lemma integrableOn_annulus_inner {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.IsLevyMeasure) (ε : ℝ) (hε : 0 < ε) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((inner ℝ u x : ℝ) : ℂ) * I) (ν.restrict {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}) := by
  have hfin : IsFiniteMeasure (ν.restrict {x | ε < ‖x‖ ∧ ‖x‖ ≤ 1}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (Kallenberg.Internal.InfinitelyDivisible.levy_measure_annulus_ne_top hν hε)⟩
  refine (integrable_const ‖u‖).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (measurableSet_annulus ε)] with x hx
  have hle : |inner ℝ u x| ≤ ‖u‖ := by
    have := abs_real_inner_le_norm u x
    simpa using this.trans (mul_le_of_le_one_right (norm_nonneg u) hx.2)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hle

/-- [kallenberg2021], Theorem 16.2 and Theorem 7.5: the triple `(σ σᵀ, b, ν)` of a Lévy–Itô
representation of `X` is the characteristic triple of the law of `X_1`. -/
theorem hasCharacteristics_of_isLevyItoRepresentation {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : EuclideanSpace ℝ (Fin d)} {σ : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P)
    {T : LevyTriple d} (hcov : T.cov = σ * σ.transpose) (hdrift : T.drift = b) (hlevy : T.levy = ν) :
    HasCharacteristics (P.map (X 1)) T := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let g : ℝ≥0 × JumpVector E → E := fun p => p.2.val
  let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 1 ×ˢ Set.univ
  let Bset : Set E := {x | 1 < ‖x‖}
  let ηE : Ω → Measure E := fun ω => ((η ω).restrict A).map g
  obtain ⟨hν, hB, hη, hindep, Z, hZcomp, hZeq⟩ := h
  have hbind : P.bind η = levyIntensity ν := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have hμbf : (levyIntensity ν).IsBoundedlyFinite := (Kallenberg.Internal.LevyProcesses.isJumpIntensity_levyIntensity hν).2.1
  have hfix : (P.bind η).fixedSites = ∅ := by
    rw [hbind]
    exact (Kallenberg.Internal.LevyProcesses.isJumpIntensity_levyIntensity hν).1
  have hYtend : ∀ t, TendstoInMeasure P
      (fun (r : ℝ) ω => compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) t) (𝓝[>] 0) (Z t) := by
    have h0 := ((Kallenberg.Internal.LevyProcesses.isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZcomp).2
    simpa only [hbind] using h0
  -- radius sequence
  let Y1 : ℝ → Ω → E := fun r ω => compensatedJumpSum (η ω) (levyIntensity ν) (jumpsAbove E r) 1
  have hY1tend : TendstoInMeasure P Y1 (𝓝[>] 0) (Z 1) := by
    simpa [Y1] using hYtend 1
  obtain ⟨ns, hns_lim, hns_ae⟩ := hY1tend.exists_seq_tendsto_ae'
  have hns_pos : ∀ᶠ i in atTop, 0 < ns i := hns_lim.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.1 hns_pos
  let r : ℕ → ℝ := fun n => ns (n + N)
  have hr : ∀ n, 0 < r n := fun n => hN (n + N) (Nat.le_add_left N n)
  have hr_lim : Tendsto r atTop (𝓝[>] 0) := hns_lim.comp (tendsto_add_atTop_nat N)
  have hr_ae : ∀ᵐ ω ∂P, Tendsto (fun n => Y1 (r n) ω) atTop (𝓝 (Z 1 ω)) :=
    hns_ae.mono fun ω hω => hω.comp (tendsto_add_atTop_nat N)
  -- ηE is Poisson with intensity ν
  have hAmeas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hg_meas : Measurable g := measurable_jump_val
  have hsig : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  have hmap_intensity : ((levyIntensity ν).restrict A).map g = ν := map_restrict_Ioc_jumpValue hν.zero
  have hηE : IsPoissonProcess ηE ν P := by
    have hrest : IsPoissonProcess (fun ω => (η ω).restrict A) ((levyIntensity ν).restrict A) P :=
      Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hη hAmeas
    have : SigmaFinite (((levyIntensity ν).restrict A).map g) := by
      rw [hmap_intensity]; exact hsig
    have hmap := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable (g := g) hg_meas hrest
    rwa [hmap_intensity] at hmap
  -- ζ and independence
  let ζ : Ω → E := fun ω => Matrix.toEuclideanLin σ (B 1 ω)
  have hζ_aem : AEMeasurable ζ P := by
    have hB1 : HasLaw (B 1) (multivariateGaussian 0 ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P :=
      (Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.1 1
    exact (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      hB1.aemeasurable
  have hindep_ηE : IndepFun ζ ηE P := by
    have hpath_eval : Measurable (fun p : ℝ≥0 → E => Matrix.toEuclideanLin σ (p 1)) :=
      (Matrix.toEuclideanLin σ).toContinuousLinearMap.continuous.measurable.comp (measurable_pi_apply 1)
    have hgE : Measurable (fun μ : Measure (ℝ≥0 × JumpVector E) => ((μ.restrict A).map g)) :=
      (Measure.measurable_map g hg_meas).comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hAmeas)
    have hcomp := hindep.comp hpath_eval hgE
    simpa [ζ, ηE, g, A, Function.comp_def] using hcomp
  -- W sequence
  let W : ℕ → Ω → E := fun n ω => b + ζ ω +
    ((∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ηE ω) -
      (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν)) +
    ∫ x in Bset, x ∂ηE ω
  have hW_aem : ∀ n, AEMeasurable (W n) P := by
    intro n
    have hY : AEMeasurable (fun ω => ∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ηE ω) P :=
      (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hηE (measurableSet_annulus (r n))
        (Kallenberg.Internal.InfinitelyDivisible.levy_measure_annulus_ne_top hν (hr n))
        (f := id) measurable_id (0 : E)).1
    have hL : AEMeasurable (fun ω => ∫ x in Bset, x ∂ηE ω) P :=
      (Kallenberg.Internal.InfinitelyDivisible.integral_cexp_poisson (k := d) hηE measurableSet_gt_one
        (Kallenberg.Internal.InfinitelyDivisible.levy_measure_gt_one_ne_top hν)
        (f := id) measurable_id (0 : E)).1
    exact (((aemeasurable_const.add hζ_aem).add (hY.sub aemeasurable_const)).add hL)
  have hX1_eq : ∀ᵐ ω ∂P, X 1 ω = b + ζ ω + Z 1 ω := by
    filter_upwards [hZeq] with ω hω
    have h := hω 1
    simpa [ζ, one_smul, add_assoc] using h
  have hYeq_all : ∀ᵐ ω ∂P, ∀ n, Y1 (r n) ω =
      (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ηE ω) -
        (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, x ∂ν) +
        ∫ x in Bset, x ∂ηE ω := by
    filter_upwards [ae_all_iff.2 fun n => ae_compensatedJumpSum_eq_etaE (ν := ν) hν hη (hr n)] with ω hω n
    exact hω n
  have hW_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (X 1 ω)) := by
    filter_upwards [hX1_eq, hr_ae, hYeq_all] with ω hX hYlim hYeq
    rw [hX]
    have hcont : Continuous fun y : E => b + ζ ω + y := by fun_prop
    have hlim : Tendsto (fun n => b + ζ ω + Y1 (r n) ω) atTop (𝓝 (b + ζ ω + Z 1 ω)) :=
      (hcont.tendsto (Z 1 ω)).comp hYlim
    refine hlim.congr' ?_
    filter_upwards with n
    have h := hYeq n
    dsimp [W]
    rw [h]
    abel
  have hX1_aem : AEMeasurable (X 1) P :=
    aemeasurable_of_tendsto_metrizable_ae atTop hW_aem hW_tendsto
  -- Fix u and prove charFun equality
  apply Kallenberg.Internal.InfinitelyDivisible.hasCharacteristics_of_charFun_eq
  intro u
  -- DCT: charFun (P.map (W n)) u → charFun (P.map (X 1)) u
  let F : ℕ → Ω → ℂ := fun n ω => cexp (↑(inner ℝ (W n ω) u) * I)
  let Flim : Ω → ℂ := fun ω => cexp (↑(inner ℝ (X 1 ω) u) * I)
  have hF_aesm : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    have hcont : Continuous fun x : E => cexp (↑(inner ℝ x u) * I) := by fun_prop
    exact (hcont.measurable.comp_aemeasurable (hW_aem n)).aestronglyMeasurable
  have hF_bound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ 1 := by
    intro n
    refine ae_of_all _ fun ω => ?_
    simp [F, Complex.norm_exp_ofReal_mul_I]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Flim ω)) := by
    filter_upwards [hW_tendsto] with ω hω
    have hcont : Continuous fun x : E => cexp (↑(inner ℝ x u) * I) := by fun_prop
    exact (hcont.tendsto _).comp hω
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := P) (bound := fun _ : Ω => (1 : ℝ)) (F := F) (f := Flim)
    hF_aesm (integrable_const 1) hF_bound hF_lim
  have hcharW : ∀ n, charFun (P.map (W n)) u = ∫ ω, F n ω ∂P := by
    intro n
    rw [charFun_apply]
    exact integral_map (hW_aem n) (f := fun x : E => cexp (↑(inner ℝ x u) * I)) (by fun_prop)
  have hcharX : charFun (P.map (X 1)) u = ∫ ω, Flim ω ∂P := by
    rw [charFun_apply]
    exact integral_map hX1_aem (f := fun x : E => cexp (↑(inner ℝ x u) * I)) (by fun_prop)
  have hchar_tendsto : Tendsto (fun n => charFun (P.map (W n)) u) atTop
      (𝓝 (charFun (P.map (X 1)) u)) := by
    rw [hcharX]
    exact Tendsto.congr' (Eventually.of_forall fun n => (hcharW n).symm) hDCT
  -- Characteristic step for W n
  have hchar_step : ∀ n, charFun (P.map (W n)) u =
      charFun (P.map ζ) u * cexp (↑(inner ℝ b u) * I) *
        cexp (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1},
          cexp (↑(inner ℝ u x) * I) - 1 ∂ν) *
        cexp (∫ x in {x : E | 1 < ‖x‖}, cexp (↑(inner ℝ u x) * I) - 1 ∂ν) *
        cexp (- ∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, (↑(inner ℝ u x) : ℂ) * I ∂ν) := by
    intro n
    exact charFun_characteristics_step hν hηE hζ_aem hindep_ηE (ε := r n) (drift := b) (hr n) u
  have hζ_char : charFun (P.map ζ) u =
      cexp (-(∑ i, ∑ j, u i * (σ * σ.transpose) i j * u j : ℝ) / 2) := by
    simpa [ζ] using charFun_toEuclideanLin_brownian hB σ u
  -- split the truncated integral
  have hsplit_sub : ∀ n, (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1},
      (cexp (↑(inner ℝ u x) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν) =
      (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, (cexp (↑(inner ℝ u x) * I) - 1) ∂ν) -
      ∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1}, ((inner ℝ u x : ℝ) : ℂ) * I ∂ν := by
    intro n
    exact integral_sub (integrableOn_annulus_cexp_sub_one hν (r n) (hr n) u)
      (integrableOn_annulus_inner hν (r n) (hr n) u)
  let Q : ℝ := ∑ i, ∑ j, u i * (σ * σ.transpose) i j * u j
  let En : ℕ → ℂ := fun n => (↑(inner ℝ b u) : ℂ) * I - (Q : ℂ) / 2 +
      (∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1},
        (cexp (↑(inner ℝ u x) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν) +
      (∫ x in {x : E | 1 < ‖x‖}, cexp (↑(inner ℝ u x) * I) - 1 ∂ν)
  have hcombine : ∀ n, charFun (P.map (W n)) u = cexp (En n) := by
    intro n
    rw [hchar_step n, hζ_char]
    dsimp [En]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hsplit_sub n]
    ring
  -- limit of En
  have htrunc_seq : Tendsto (fun n => ∫ x in {x : E | r n < ‖x‖ ∧ ‖x‖ ≤ 1},
      (cexp (↑(inner ℝ u x) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν) atTop
      (𝓝 (∫ x in {x : E | ‖x‖ ≤ 1},
        (cexp (↑(inner ℝ u x) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν)) := by
    have h := Kallenberg.Internal.InfinitelyDivisible.tendsto_integral_truncated_levy hν u
    exact h.comp hr_lim
  have hsplit_levy := Kallenberg.Internal.InfinitelyDivisible.integral_levyExponent_split hν u
  have hEn_limit : Tendsto En atTop (𝓝 (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u)) := by
    have hconst_lim : Tendsto (fun _ : ℕ => (↑(inner ℝ b u) : ℂ) * I - (Q : ℂ) / 2 +
        (∫ x in {x : E | 1 < ‖x‖}, cexp (↑(inner ℝ u x) * I) - 1 ∂ν)) atTop
        (𝓝 ((↑(inner ℝ b u) : ℂ) * I - (Q : ℂ) / 2 +
          (∫ x in {x : E | 1 < ‖x‖}, cexp (↑(inner ℝ u x) * I) - 1 ∂ν))) :=
      tendsto_const_nhds
    have hsum := hconst_lim.add htrunc_seq
    have hEq : ((↑(inner ℝ b u) : ℂ) * I - (Q : ℂ) / 2 +
        (∫ x in {x : E | 1 < ‖x‖}, cexp (↑(inner ℝ u x) * I) - 1 ∂ν) +
        (∫ x in {x : E | ‖x‖ ≤ 1},
          (cexp (↑(inner ℝ u x) * I) - 1 - ((inner ℝ u x : ℝ) : ℂ) * I) ∂ν)) =
        Kallenberg.Internal.InfinitelyDivisible.levyExponent T u := by
      rw [Kallenberg.Internal.InfinitelyDivisible.levyExponent, hlevy, hsplit_levy, hcov, hdrift]
      rw [real_inner_comm b u]
      ring
    rw [hEq] at hsum
    refine hsum.congr' (Eventually.of_forall fun n => ?_)
    simp only [En]
    abel
  -- finish by uniqueness of limits
  have hEexp_lim : Tendsto (fun n => cexp (En n)) atTop
      (𝓝 (cexp (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u))) :=
    (Complex.continuous_exp.tendsto _).comp hEn_limit
  have hchar_eq : charFun (P.map (X 1)) u = cexp (Kallenberg.Internal.InfinitelyDivisible.levyExponent T u) :=
    tendsto_nhds_unique hchar_tendsto
      (hEexp_lim.congr' (Eventually.of_forall fun n => (hcombine n).symm))
  exact hchar_eq

/-- [kallenberg2021], Theorem 16.2, uniqueness: the triple `(b, a, ν)` with `a = σ σᵀ` is determined
by the law of `X_1`. The matrix `σᵀ σ` is not determined, see
`exists_isLevyItoRepresentation_transpose_mul_self_ne`. -/
theorem isLevyItoRepresentation_unique {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X' B' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} {b b' : EuclideanSpace ℝ (Fin d)}
    {σ σ' : Matrix (Fin d) (Fin d) ℝ} {ν ν' : Measure (EuclideanSpace ℝ (Fin d))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsLevyItoRepresentation X b σ ν B η P)
    (h' : IsLevyItoRepresentation X' b' σ' ν' B' η' P') (hlaw : IdentDistrib (X 1) (X' 1) P P') :
    b = b' ∧ σ * σ.transpose = σ' * σ'.transpose ∧ ν = ν' := by
  have hpsd : (σ * σ.transpose).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose σ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hpsd' : (σ' * σ'.transpose).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose σ'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let T : LevyTriple d :=
    { cov := σ * σ.transpose
      drift := b
      levy := ν
      posSemidef := hpsd
      isLevyMeasure := h.isLevyMeasure }
  let T' : LevyTriple d :=
    { cov := σ' * σ'.transpose
      drift := b'
      levy := ν'
      posSemidef := hpsd'
      isLevyMeasure := h'.isLevyMeasure }
  have hT : HasCharacteristics (P.map (X 1)) T :=
    hasCharacteristics_of_isLevyItoRepresentation h rfl rfl rfl
  have hT' : HasCharacteristics (P'.map (X' 1)) T' :=
    hasCharacteristics_of_isLevyItoRepresentation h' rfl rfl rfl
  have hT'μ : HasCharacteristics (P.map (X 1)) T' := by
    rw [hlaw.map_eq]
    exact hT'
  have hEq : T = T' := ProbabilityTheory.HasCharacteristics.unique hT hT'μ
  exact ⟨congrArg LevyTriple.drift hEq, congrArg LevyTriple.cov hEq, congrArg LevyTriple.levy hEq⟩

end Main

end Kallenberg.Internal.LevyProcesses
