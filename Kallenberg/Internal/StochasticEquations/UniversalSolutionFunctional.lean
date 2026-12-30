/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.BrownianReconstruction
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.Internal.StochasticEquations.YamadaWatanabePrinciple
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Kernel.Disintegration.Unique

/-! # One functional solution for all initial laws

Used for the statements of `Kallenberg.StochasticEquations.FunctionalSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap Function
open scoped ENNReal NNReal Topology ZeroAtInfty ProbabilityTheory

universe u v

namespace Kallenberg.Internal.StochasticEquations

attribute [local instance] Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap

/-- The kernel underlying a probability measure, parametrized by that measure. -/
private noncomputable def probabilityMeasureKernel (X : Type*) [MeasurableSpace X] :
    Kernel (ProbabilityMeasure X) X where
  toFun μ := μ
  measurable' := measurable_subtype_coe

private local instance isMarkovKernel_probabilityMeasureKernel (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (probabilityMeasureKernel X) where
  isProbabilityMeasure μ := μ.2

/-- Joint laws obtained by independent randomization and a measurable reconstruction of the first
coordinate. -/
private noncomputable def randomizedGraphKernel {S W X : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X]
    (κ : Kernel S X) [IsMarkovKernel κ]
    (H : ProbabilityMeasure X × X × unitInterval → W) (hH : Measurable H) : Kernel S (W × X) :=
  let k : S → ProbabilityMeasure X := fun x ↦ ⟨κ x, inferInstance⟩
  have hk : Measurable k := Measurable.subtype_mk κ.measurable
  let R : Kernel (ProbabilityMeasure X × S) (X × unitInterval) :=
    ((probabilityMeasureKernel X).comap Prod.fst measurable_fst) ×ₖ Kernel.const _ volume
  let A : Kernel (ProbabilityMeasure X × S) ((ProbabilityMeasure X × S) × X × unitInterval) :=
    Kernel.id ×ₖ R
  let G : (ProbabilityMeasure X × S) × X × unitInterval → W × X :=
    fun z ↦ (H (z.1.1, z.2.1, z.2.2), z.2.1)
  have _hG : Measurable G :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp measurable_snd)
  (A.map G).comap (fun x ↦ (k x, x)) (hk.prodMk measurable_id)

/-- Evaluating a randomized graph kernel gives the image of the product of the original law and
uniform randomization. -/
private lemma randomizedGraphKernel_apply {S W X : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X]
    (κ : Kernel S X) [IsMarkovKernel κ]
    (H : ProbabilityMeasure X × X × unitInterval → W) (hH : Measurable H) (x : S) :
    randomizedGraphKernel κ H hH x = ((κ x).prod volume).map
      (fun z : X × unitInterval ↦ (H (⟨κ x, inferInstance⟩, z.1, z.2), z.1)) := by
  let k : S → ProbabilityMeasure X := fun x ↦ ⟨κ x, inferInstance⟩
  have hk : Measurable k := Measurable.subtype_mk κ.measurable
  let R : Kernel (ProbabilityMeasure X × S) (X × unitInterval) :=
    ((probabilityMeasureKernel X).comap Prod.fst measurable_fst) ×ₖ Kernel.const _ volume
  let A : Kernel (ProbabilityMeasure X × S) ((ProbabilityMeasure X × S) × X × unitInterval) :=
    Kernel.id ×ₖ R
  let G : (ProbabilityMeasure X × S) × X × unitInterval → W × X :=
    fun z ↦ (H (z.1.1, z.2.1, z.2.2), z.2.1)
  have hG : Measurable G :=
    (hH.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_fst.comp measurable_snd)
  change (A.map G) (k x, x) = _
  rw [Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Kernel.prod_apply,
    Kernel.comap_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hG measurable_prodMk_left]
  rfl

private local instance isMarkovKernel_randomizedGraphKernel {S W X : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X]
    (κ : Kernel S X) [IsMarkovKernel κ]
    (H : ProbabilityMeasure X × X × unitInterval → W) (hH : Measurable H) :
    IsMarkovKernel (randomizedGraphKernel κ H hH) where
  isProbabilityMeasure x := by
    let G : X × unitInterval → W × X :=
      fun z ↦ (H (⟨κ x, inferInstance⟩, z.1, z.2), z.1)
    have hG : Measurable G :=
      (hH.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).prodMk measurable_fst
    rw [randomizedGraphKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance

/-- A measurable selector for graphs which vary measurably in a parameter, obtained by
disintegrating their joint laws. -/
private lemma exists_measurable_selector_of_kernel_eq_map {S W X : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated S W] [StandardBorelSpace X] [Nonempty X]
    (q : Kernel S (W × X)) [IsMarkovKernel q] (ν : Measure W) [IsProbabilityMeasure ν]
    (f : S → W → X) (hf : ∀ x, Measurable (f x))
    (hq : ∀ x, q x = ν.map fun w ↦ (w, f x w)) :
    ∃ F : S × W → X, Measurable F ∧ ∀ x, ∀ᵐ w ∂ν, F (x, w) = f x w := by
  let K : Kernel (S × W) X := q.condKernel
  let e : X → ℝ := Subtype.val ∘ unitInterval.sigmoid ∘ embeddingReal X
  have he : MeasurableEmbedding e := unitInterval.measurableEmbedding_coe.comp
    (measurableEmbedding_sigmoid_comp_embeddingReal X)
  obtain ⟨G, hGm, hG⟩ := he.exists_measurable_extend measurable_id (fun _ ↦ inferInstance)
  let F : S × W → X := fun p ↦ G (∫ y, e y ∂K p)
  have hF : Measurable F := hGm.comp he.measurable.stronglyMeasurable.integral_kernel.measurable
  refine ⟨F, hF, fun x ↦ ?_⟩
  let Kx : Kernel W X := K.comap (fun w ↦ (x, w)) measurable_prodMk_left
  let D : Kernel W X := Kernel.deterministic (f x) (hf x)
  have hfst : q.fst x = ν := by
    rw [Kernel.fst_apply, hq x]
    exact (Measure.fst_map_prodMk measurable_id (hf x)).trans ν.map_id
  have hdis : q x = (q x).fst ⊗ₘ Kx := by
    change q x = q.fst x ⊗ₘ Kx
    have h := congrArg (fun η : Kernel S (W × X) ↦ η x) (Kernel.disintegrate q K)
    rw [Kernel.compProd_apply_eq_compProd_sectR] at h
    change q.fst x ⊗ₘ Kx = q x at h
    exact h.symm
  have hdet : q x = (q x).fst ⊗ₘ D := by
    change q x = q.fst x ⊗ₘ D
    rw [hfst, hq x, Measure.compProd_deterministic (hf x)]
  have hK : ∀ᵐ w ∂ν, Kx w = (q x).condKernel w := by
    rw [← hfst]
    exact eq_condKernel_of_measure_eq_compProd Kx hdis
  have hD : ∀ᵐ w ∂ν, D w = (q x).condKernel w := by
    rw [← hfst]
    exact eq_condKernel_of_measure_eq_compProd D hdet
  filter_upwards [hK, hD] with w hwK hwD
  have hw : K (x, w) = Measure.dirac (f x w) := by
    change Kx w = Measure.dirac (f x w)
    rw [hwK.trans hwD.symm]
    exact Kernel.deterministic_apply (hf x) w
  change G (∫ y, e y ∂K (x, w)) = f x w
  rw [hw, integral_dirac]
  exact congrFun hG (f x w)

/-- Under deterministic-start weak existence and pathwise uniqueness, one measurable functional
represents every solution with a deterministic start. -/
private lemma exists_measurable_selector_dirac
    {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hex : ∀ x, WeakExistence σ b (Measure.dirac x)) (huniq : ∀ x, PathwiseUniqueness σ b (Measure.dirac x)) :
    ∃ F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ), Measurable F ∧
      ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
        (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ)) (x : Fin d → ℝ),
        IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → (∀ᵐ ω ∂P, X ω 0 = x) →
          ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω) := by
  let a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun t x ↦ σ t x * (σ t x).transpose
  have ha : IsProgressiveFunctional a := isProgressiveFunctional_mul_transpose hσ
  have hwell : ∀ x, IsWellPosed a b (Measure.dirac x) := by
    intro x
    obtain ⟨Qx, hQx, hQx0⟩ := hex x
    have huniqxLaw : UniquenessInLaw σ b (Measure.dirac x) :=
      (strongExistence_and_uniquenessInLaw_of_pathwiseUniqueness hσ hb hex huniq (Measure.dirac x)).2
    have hloc : IsLocalMartingaleProblemLaw a b Qx :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Qx).1 hQx
    refine ⟨Qx, hloc, hQx0, ?_⟩
    intro Q' hQ'loc hQ'0
    have hQ'weak : IsWeakSolutionLaw σ b Q' :=
      (isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσ hb Q').2 hQ'loc
    exact (huniqxLaw Qx Q' hQx hQ'weak hQx0 hQ'0).symm
  obtain ⟨κ, hκ, -⟩ := exists_kernel_isUniqueLocalMartingaleProblemLaw ha hb hwell
  let instSolutionKernelIsMarkov : IsMarkovKernel κ :=
    ⟨fun x ↦ (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
  obtain ⟨W, ⟨hWp, hW⟩, hWunique⟩ := existsUnique_isBrownianVec_eval r
  let instWienerProbability : IsProbabilityMeasure W := hWp
  obtain ⟨H, hHm, hH⟩ := exists_measurable_brownian_of_isLocalMartingaleProblemLaw hσ hb
  let k : (Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := fun x ↦ ⟨κ x, inferInstance⟩
  let P₀ : (Fin d → ℝ) → Measure (C(ℝ≥0, Fin d → ℝ) × unitInterval) := fun x ↦ (κ x).prod volume
  let B₀ : (Fin d → ℝ) → C(ℝ≥0, Fin d → ℝ) × unitInterval → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) :=
    fun x z ↦ H (k x, z.1, z.2)
  let instCanonicalProbability (x : Fin d → ℝ) : IsProbabilityMeasure (P₀ x) := by
    dsimp [P₀]
    infer_instance
  let instCanonicalCompletionProbability (x : Fin d → ℝ) : IsProbabilityMeasure (P₀ x).completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion (P₀ x)
  have hB₀m (x : Fin d → ℝ) : Measurable (B₀ x) :=
    hHm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  have hindep (x : Fin d → ℝ) :
      IndepFun (Prod.fst : C(ℝ≥0, Fin d → ℝ) × unitInterval → C(ℝ≥0, Fin d → ℝ)) Prod.snd (P₀ x) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [P₀]
  have hmodel (x : Fin d → ℝ) :=
    hH (Ω := C(ℝ≥0, Fin d → ℝ) × unitInterval) (P := P₀ x) (X := Prod.fst) (ϑ := Prod.snd) (Q := k x)
      (inferInstance : MeasurableSpace (C(ℝ≥0, Fin d → ℝ) × unitInterval))
      measurable_fst measurable_snd inferInstance (by simpa [a, k] using (hκ x).isLocalMartingaleProblemLaw)
      (by simp [P₀, k]) measurePreserving_snd.hasLaw (hindep x)
  let 𝓕₀ (x : Fin d → ℝ) : Filtration ℝ≥0
      (inferInstance : MeasurableSpace (NullMeasurableSpace (C(ℝ≥0, Fin d → ℝ) × unitInterval) (P₀ x))) :=
    (((evalFiltration (Fin d → ℝ)).comap Prod.fst measurable_fst ⊔
      (evalFiltration (EuclideanSpace ℝ (Fin r))).comap (B₀ x) (hB₀m x)).augmentation (P₀ x))
  have hsol (x : Fin d → ℝ) : IsSDESolution σ b (𝓕₀ x) (P₀ x).completion (B₀ x) Prod.fst := (hmodel x).2
  have hB₀law (x : Fin d → ℝ) : (P₀ x).map (B₀ x) = W := by
    apply hWunique
    exact ⟨(Measure.isProbabilityMeasure_map_iff (hB₀m x).aemeasurable).2 inferInstance,
      (isBrownianVec_eval_map_iff (hB₀m x)).2 (hmodel x).1⟩
  have hinit (x : Fin d → ℝ) : (P₀ x).map (fun z ↦ z.1 0) = Measure.dirac x := by
    calc
      (P₀ x).map (fun z ↦ z.1 0) = ((P₀ x).map Prod.fst).map (fun y ↦ y 0) :=
        (Measure.map_map (measurable_eval 0) measurable_fst).symm
      _ = (κ x).map (fun y ↦ y 0) := by simp [P₀]
      _ = Measure.dirac x := (hκ x).map_eval_zero
  have hinitc (x : Fin d → ℝ) : (P₀ x).completion.map (fun z ↦ z.1 0) = Measure.dirac x :=
    (Kallenberg.Internal.BrownianCalculus.map_completion_eq (P₀ x)
      ((measurable_eval 0).comp measurable_fst).aemeasurable).trans (hinit x)
  have hinit_ae (x : Fin d → ℝ) : ∀ᵐ z ∂P₀ x, z.1 0 = x := by
    apply ae_of_ae_map (p := fun y ↦ y = x) ((measurable_eval 0).comp measurable_fst).aemeasurable
    change ∀ᵐ y ∂(P₀ x).map (fun z ↦ z.1 0), y = x
    rw [hinit x]
    simp
  have huniq₀ (x : Fin d → ℝ) : PathwiseUniqueness σ b ((P₀ x).completion.map fun z ↦ z.1 0) := by
    rw [hinitc x]
    exact huniq x
  have hadapted (x : Fin d → ℝ) := measurable_driver_of_pathwiseUniqueness hσ hb (hsol x) (huniq₀ x)
  choose f hfm hXf using fun x ↦ exists_measurable_eq_comp_initial_brownian (hadapted x)
  let q : Kernel (Fin d → ℝ) (C(ℝ≥0, EuclideanSpace ℝ (Fin r)) × C(ℝ≥0, Fin d → ℝ)) :=
    randomizedGraphKernel κ H hHm
  have hf (x : Fin d → ℝ) : Measurable (fun w ↦ f x (x, w)) :=
    (hfm x).comp (measurable_const.prodMk measurable_id)
  have hq (x : Fin d → ℝ) : q x = W.map fun w ↦ (w, f x (x, w)) := by
    have hXf₀ : ∀ᵐ z ∂P₀ x, z.1 = f x (z.1 0, B₀ x z) := by
      rw [← Measure.ae_completion]
      exact hXf x
    have hgraph : (fun z ↦ (B₀ x z, z.1)) =ᵐ[P₀ x] (fun z ↦ (B₀ x z, f x (x, B₀ x z))) := by
      filter_upwards [hXf₀, hinit_ae x] with z hz hz0
      rw [hz, hz0]
    rw [randomizedGraphKernel_apply]
    change (P₀ x).map (fun z ↦ (B₀ x z, z.1)) = _
    calc
      (P₀ x).map (fun z ↦ (B₀ x z, z.1)) = (P₀ x).map (fun z ↦ (B₀ x z, f x (x, B₀ x z))) :=
        Measure.map_congr hgraph
      _ = ((P₀ x).map (B₀ x)).map (fun w ↦ (w, f x (x, w))) :=
        (Measure.map_map (measurable_id.prodMk (hf x)) (hB₀m x)).symm
      _ = W.map (fun w ↦ (w, f x (x, w))) := by rw [hB₀law x]
  obtain ⟨F, hF, hFf⟩ := exists_measurable_selector_of_kernel_eq_map q W (fun x w ↦ f x (x, w)) hf hq
  refine ⟨F, hF, fun Ω m P 𝓕 B X x hP hX h0 ↦ ?_⟩
  let instSolutionProbability : IsProbabilityMeasure P := hP
  have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
  have hBlaw : P.map B = W := by
    apply hWunique
    exact ⟨(Measure.isProbabilityMeasure_map_iff hBm.aemeasurable).2 inferInstance,
      (isBrownianVec_eval_map_iff hBm).2 hX.isFiltrationBrownianVec.isBrownianVec⟩
  have hX0law : P.map (fun ω ↦ X ω 0) = Measure.dirac x := by
    calc
      P.map (fun ω ↦ X ω 0) = P.map (fun _ ↦ x) := Measure.map_congr h0
      _ = Measure.dirac x := by rw [Measure.map_const, measure_univ, one_smul]
  let hbasic : IsBasicTriple 𝓕 P B (fun ω ↦ X ω 0) :=
    { isRightContinuous := hX.isRightContinuous
      isCompleteFor := hX.isCompleteFor
      isFiltrationBrownianVec := hX.isFiltrationBrownianVec
      measurable_initial := hX.adapted 0 }
  obtain ⟨-, hYsol, hY0⟩ := isSDESolution_comp_of_isBasicTriple hσ hb (hsol x) (hadapted x) (hfm x) (hXf x)
    hbasic (hX0law.trans (hinitc x).symm)
  have hXY : ∀ᵐ ω ∂P, X ω = f x (X ω 0, B ω) := by
    apply ae_eq_of_pathwiseUniqueness hσ hb (by rw [hX0law]; exact huniq x) hX hYsol
      (hY0.mono fun ω hω ↦ hω.symm)
  have hF₀ : ∀ᵐ w ∂W, F (x, w) = f x (x, w) := hFf x
  have hFB : ∀ᵐ ω ∂P, F (x, B ω) = f x (x, B ω) := by
    apply ae_of_ae_map (p := fun w ↦ F (x, w) = f x (x, w)) hBm.aemeasurable
    rwa [hBlaw]
  filter_upwards [hXY, hFB, h0] with ω hω hFω h0ω
  calc
    X ω = f x (X ω 0, B ω) := hω
    _ = f x (x, B ω) := by rw [h0ω]
    _ = F (x, B ω) := hFω.symm
    _ = F (X ω 0, B ω) := by rw [h0ω]

/-- Conditioning on the initial value extends a deterministic-start functional representation to
every initial law. -/
private lemma ae_eq_of_forall_dirac_selector
    {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ))
    (hF : Measurable F)
    (hdirac : ∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ)) (x : Fin d → ℝ),
      IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → (∀ᵐ ω ∂P, X ω 0 = x) →
        ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) :
    ∀ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
      (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ)),
      IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω) := by
    intro Ω m P 𝓕 B X hP hX
    let instSolutionProbability : IsProbabilityMeasure P := hP
    let ξ : Ω → Fin d → ℝ := fun ω ↦ X ω 0
    let π : Ω → C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ (X ω, B ω)
    have hXm : Measurable X := measurable_of_adapted_eval hX.adapted
    have hBm : Measurable B := ContinuousMap.measurable_iff_eval.2 fun t ↦
      (hX.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕.le t) le_rfl
    have hξm : Measurable ξ := (measurable_eval 0).comp hXm
    have hπm : Measurable π := hXm.prodMk hBm
    have hcond := ae_isSDESolution_condDistrib_pathPair (ξ := ξ) hσ hb hX (hX.adapted 0)
    have h0cond : ∀ᵐ x ∂P.map ξ, ∀ᵐ y ∂condDistrib π ξ P x, y.1 0 = x := by
      have hev : Measurable fun z : (Fin d → ℝ) ×
          (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) ↦ z.2.1 0 :=
        (measurable_eval 0).comp (measurable_fst.comp measurable_snd)
      refine Measure.ae_ae_of_ae_compProd (p := fun z : (Fin d → ℝ) ×
        (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) ↦ z.2.1 0 = z.1) ?_
      rw [compProd_map_condDistrib hξm.aemeasurable hπm.aemeasurable]
      exact (ae_map_iff (hξm.prodMk hπm).aemeasurable (measurableSet_eq_fun hev measurable_fst)).2
        (.of_forall fun ω ↦ rfl)
    have hcondF : ∀ᵐ x ∂P.map ξ, ∀ᵐ y ∂condDistrib π ξ P x, y.1 = F (y.1 0, y.2) := by
      filter_upwards [hcond, h0cond] with x hsol h0
      let R : Measure (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) := condDistrib π ξ P x
      let instConditionalProbability : IsProbabilityMeasure R.completion :=
        Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion R
      have h0c : ∀ᵐ y ∂R.completion, y.1 0 = x := by
        rwa [Measure.ae_completion]
      have hx := hdirac (NullMeasurableSpace (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) R)
        inferInstance R.completion ((pathPairFiltration d r).augmentation R) Prod.snd Prod.fst x
        instConditionalProbability hsol h0c
      rwa [Measure.ae_completion] at hx
    have hjoint : ∀ᵐ z ∂P.map (fun ω ↦ (ξ ω, π ω)), z.2.1 = F (z.2.1 0, z.2.2) := by
      rw [← compProd_map_condDistrib hξm.aemeasurable hπm.aemeasurable]
      apply Measure.ae_compProd_of_ae_ae (p := fun z : (Fin d → ℝ) ×
        (C(ℝ≥0, Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r))) ↦ z.2.1 = F (z.2.1 0, z.2.2))
      · exact measurableSet_eq_fun (measurable_fst.comp measurable_snd)
          (hF.comp (((measurable_eval 0).comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))
      · exact hcondF
    exact ae_of_ae_map (hξm.prodMk hπm).aemeasurable hjoint

/-- [kallenberg2021], Theorem 32.14 (ii): a single measurable and universally adapted functional
represents every solution. -/
theorem exists_isUniversallyAdapted_of_pathwiseUniqueness
    {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hex : ∀ x, WeakExistence σ b (Measure.dirac x)) (huniq : ∀ x, PathwiseUniqueness σ b (Measure.dirac x)) :
    ∃ F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ), Measurable F ∧ IsUniversallyAdapted F ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m)
        (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))) (X : Ω → C(ℝ≥0, Fin d → ℝ)),
        IsProbabilityMeasure P → IsSDESolution σ b 𝓕 P B X → ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω) := by
  obtain ⟨F, hF, hdirac⟩ := exists_measurable_selector_dirac hσ hb hex huniq
  refine ⟨F, hF, ?_, ae_eq_of_forall_dirac_selector hσ hb F hF hdirac⟩
  intro μ W hμ hWp hW
  let instInitialProbability : IsProbabilityMeasure μ := hμ
  let instWienerProbability : IsProbabilityMeasure W := hWp
  obtain ⟨Ω', m', P', 𝓕', B', ξ, hP', hbasic, hξμ⟩ := exists_isBasicTriple (r := r) μ
  let instStrongProbability : IsProbabilityMeasure P' := hP'
  obtain ⟨X', hX', hX'0⟩ :=
    (strongExistence_and_uniquenessInLaw_of_pathwiseUniqueness hσ hb hex huniq μ).1
      Ω' m' P' 𝓕' B' ξ hP' hbasic hξμ
  have hX'm : Measurable X' := measurable_of_adapted_eval hX'.adapted
  have hB'm : Measurable B' := ContinuousMap.measurable_iff_eval.2 fun t ↦
    (hX'.isFiltrationBrownianVec.hasIndepFutureIncrements.adapted t).mono (𝓕'.le t) le_rfl
  have hX'0law : P'.map (fun ω ↦ X' ω 0) = μ := (Measure.map_congr hX'0).trans hξμ
  have hB'law : P'.map B' = W := by
    obtain ⟨W₀, ⟨hW₀p, hW₀⟩, hW₀unique⟩ := existsUnique_isBrownianVec_eval r
    calc
      P'.map B' = W₀ := hW₀unique _
        ⟨(Measure.isProbabilityMeasure_map_iff hB'm.aemeasurable).2 inferInstance,
          (isBrownianVec_eval_map_iff hB'm).2 hX'.isFiltrationBrownianVec.isBrownianVec⟩
      _ = W := (hW₀unique W ⟨hWp, hW⟩).symm
  have hdriver : P'.map (fun ω ↦ (X' ω 0, B' ω)) = μ.prod W := by
    rw [map_initial_brownian_eq_prod hX'.isFiltrationBrownianVec (hX'.adapted 0), hX'0law, hB'law]
  have huniq' : PathwiseUniqueness σ b (P'.map fun ω ↦ X' ω 0) := by
    rw [hX'0law]
    exact pathwiseUniqueness_of_forall_dirac hσ hb huniq μ
  have hadapted := measurable_driver_of_pathwiseUniqueness hσ hb hX' huniq'
  have hXF := ae_eq_of_forall_dirac_selector hσ hb F hF hdirac Ω' m' P' 𝓕' B' X' hP' hX'
  intro t
  have hg : Measurable fun ω ↦ (X' ω 0, B' ω) := ((measurable_eval 0).comp hX'm).prodMk hB'm
  have hcomp := measurable_completionWithin_of_ae_eq_comp ((driverFiltration d r).le t) hg (hadapted t)
    ((measurable_eval t).comp hF) (hXF.mono fun ω hω ↦ congrArg (fun y ↦ y t) hω)
  rwa [hdriver] at hcomp

end Kallenberg.Internal.StochasticEquations
