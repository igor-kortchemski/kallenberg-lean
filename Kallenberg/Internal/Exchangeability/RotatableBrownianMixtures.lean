/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Internal.RandomWalk.Walks
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.GaussianDriverChecks
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.RotatableFamilyChecks
public import Kallenberg.Internal.Exchangeability.GaussianSequenceMixtures
public import Kallenberg.Internal.Exchangeability.RotationIncrements
public import Kallenberg.Internal.Exchangeability.RotationMatrixAction
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Mathlib.Order.SuccPred.IntervalSucc

/-! # Rotatable processes are mixtures of Brownian motions

Steps for [kallenberg2021], Proposition 27.15, in the case (ii) of processes on `ℝ≥0` and on
`[0, 1]`.

Both time sets are treated together. The increments of a rotatable process over disjoint intervals
with dyadic ends, divided by the roots of the lengths, have the law of the first normalized
increments of a fine dyadic grid. Hence at every dyadic level the normalized increments have the law
of the first terms of one rotatable sequence, that of the increments over the intervals
`(2⁻ᵏ⁻¹, 2⁻ᵏ]`. This sequence is a Gaussian mixture `σ ζ`, so that the process has at the dyadic
times the law of `σ W`, for a Brownian motion `W` independent of `σ`. This representation is then
transferred to an extension of the probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Increments over the intervals of a grid -/

section Grid

/-- The increment of a finite sequence over an interval of indices is the sum of the increments of
step one. -/
private lemma sum_ite_sub {E : Type*} [AddCommGroup E] (y : ℕ → E) {a b M : ℕ} (hab : a ≤ b) (hb : b ≤ M) :
    ∑ i : Fin M, (if a ≤ (i : ℕ) ∧ (i : ℕ) < b then y (i + 1) - y i else 0) = y b - y a := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if a ≤ i ∧ i < b then y (i + 1) - y i else 0) M, ← Finset.sum_filter]
  have h : (Finset.range M).filter (fun i ↦ a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h, Finset.sum_Ico_sub y hab]

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableConstSMul ℝ E]

/-- Suppose that the increments of step one of `y_0, …, y_M` are rotatable. Then the increments of
`y` over disjoint intervals of indices `(a_i, b_i]`, times constants `c_i` with
`(b_i - a_i) c_i² = C`, have the law of the first increments of step one times `√C`, also after a
rotation. -/
private lemma identDistrib_smul_grid_increments {M r : ℕ} {y : ℕ → Ω → E} (hy : IsRotatable (fun (i : Fin M) ω ↦ y (i + 1) ω - y i ω) P)
    (hr : r ≤ M) {a b : Fin r → ℕ} {c : Fin r → ℝ} {C : ℝ} (hC : 0 < C) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ M)
    (hdisj : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) (hc : ∀ i, ((b i : ℝ) - a i) * c i ^ 2 = C) (U : Matrix.orthogonalGroup (Fin r) ℝ) :
    IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin r) (Fin r) ℝ) i j • c j • (y (b j) ω - y (a j) ω))
      (fun ω (i : Fin r) ↦ √C • (y (i + 1) ω - y i ω)) P P := by
  have hs : √C ≠ 0 := (Real.sqrt_pos.2 hC).ne'
  let V : Matrix (Fin r) (Fin M) ℝ := Matrix.of fun i l ↦ if a i ≤ (l : ℕ) ∧ (l : ℕ) < b i then c i / √C else 0
  have hV : V * V.transpose = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Matrix.one_apply]
    split_ifs with hij
    · subst hij
      have h1 := sum_ite_sub (fun l : ℕ ↦ (l : ℝ) * (c i / √C) ^ 2) (hab i) (hb i)
      have h2 : ∀ l : Fin M, (if a i ≤ (l : ℕ) ∧ (l : ℕ) < b i then c i / √C else 0) *
          (if a i ≤ (l : ℕ) ∧ (l : ℕ) < b i then c i / √C else 0) =
          if a i ≤ (l : ℕ) ∧ (l : ℕ) < b i then (((l : ℕ) + 1 : ℕ) : ℝ) * (c i / √C) ^ 2 - ((l : ℕ) : ℝ) * (c i / √C) ^ 2 else 0 := by
        intro l
        split_ifs
        · push_cast
          ring
        · ring
      rw [Finset.sum_congr rfl fun l _ ↦ h2 l, h1, ← sub_mul, div_pow, Real.sq_sqrt hC.le, ← mul_div_assoc, hc, div_self hC.ne']
    · refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with h1 h2
      · have := hdisj i j hij
        omega
      all_goals simp
  have hUV : ((U : Matrix (Fin r) (Fin r) ℝ) * V) * ((U : Matrix (Fin r) (Fin r) ℝ) * V).transpose = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul]
    exact (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).1 U.2
  have hu : Measurable fun (x : Fin r → E) i ↦ √C • x i := measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i).const_smul _
  have h := (identDistrib_sum_smul_of_isRotatable hy hr _ hUV).comp hu
  have hsum : ∀ ω (j : Fin r), ∑ l : Fin M, V j l • (y (l + 1) ω - y l ω) = (c j / √C) • (y (b j) ω - y (a j) ω) := fun ω j ↦ by
    rw [← sum_ite_sub (fun l ↦ y l ω) (hab j) (hb j), Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [V, Matrix.of_apply]
    split_ifs <;> simp
  have he : ∀ ω i, √C • ∑ l, ((U : Matrix (Fin r) (Fin r) ℝ) * V) i l • (y (l + 1) ω - y l ω) =
      ∑ j, (U : Matrix (Fin r) (Fin r) ℝ) i j • c j • (y (b j) ω - y (a j) ω) := fun ω i ↦ by
    simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_smul, ← Finset.smul_sum]
    rw [hsum, smul_comm, smul_smul (√C), mul_div_cancel₀ _ hs]
  simpa only [Function.comp_def, he, Fin.val_castLE] using h

end Grid

/-! ### Gaussian mixtures -/

section Mixture

variable {d : ℕ}

/-- The law `N(0, h I)` on `ℝᵈ`. -/
private noncomputable abbrev scaledGaussian (d : ℕ) (h : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 ((h : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- The law `N(0, h I)` is the image of the standard Gaussian law under the homothety of ratio `√h`.
-/
private lemma stdGaussian_map_smul (h : ℝ≥0) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √(h : ℝ) • x) = scaledGaussian d h := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_map_smul, Kallenberg.Internal.Brownian.charFun_multivariateGaussian_smul_one, charFun_stdGaussian, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 2
  rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt h.coe_nonneg]

/-- The law of `(σ Y_i)_(i < r)`, for a random matrix `σ` with the law `μ` and independent vectors
`Y_i` with the law `N(0, h I)`, independent of `σ`. -/
private noncomputable def gaussianMixture (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) (h : ℝ≥0) (r : ℕ) :
    Measure (Fin r → EuclideanSpace ℝ (Fin d)) :=
  (μ.prod (Measure.pi fun _ : Fin r ↦ scaledGaussian d h)).map fun p i ↦ Matrix.toEuclideanLin p.1 (p.2 i)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The law of a measurable function of two independent random elements. -/
private lemma hasLaw_comp_pair {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [IsProbabilityMeasure P]
    {g : α × β → γ} (hg : Measurable g) {S : Ω → α} {Y : Ω → β} {ν : Measure β} (hS : AEMeasurable S P) (hY : HasLaw Y ν P)
    (hind : IndepFun S Y P) : HasLaw (fun ω ↦ g (S ω, Y ω)) (((P.map S).prod ν).map g) P := by
  refine ⟨hg.comp_aemeasurable (hS.prodMk hY.aemeasurable), ?_⟩
  rw [← hY.map_eq, ← hind.map_prod_eq_prod_map_map hS hY.aemeasurable]
  exact (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hS.prodMk hY.aemeasurable)).symm

/-- The law of `(σ Y_i)_i` is a Gaussian mixture. -/
private lemma hasLaw_gaussianMixture [IsProbabilityMeasure P] {σ : Ω → Matrix (Fin d) (Fin d) ℝ} (hσ : Measurable σ) {r : ℕ} {h : ℝ≥0}
    {Y : Ω → Fin r → EuclideanSpace ℝ (Fin d)} (hY : HasLaw Y (Measure.pi fun _ ↦ scaledGaussian d h) P) (hind : IndepFun σ Y P) :
    HasLaw (fun ω i ↦ Matrix.toEuclideanLin (σ ω) (Y ω i)) (gaussianMixture (P.map σ) h r) P := by
  have h1 := hasLaw_comp_pair (measurable_toEuclideanLin_pi (Fin r)) hσ.aemeasurable hY hind
  dsimp only at h1
  rw [gaussianMixture]
  exact h1

/-- The first terms of a standard Gaussian sequence, times `√h`, are independent with the law
`N(0, h I)`. -/
private lemma hasLaw_smul_of_isStandardGaussianSequence {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hζ : IsStandardGaussianSequence ζ P)
    (h : ℝ≥0) (r : ℕ) : HasLaw (fun ω (i : Fin r) ↦ √(h : ℝ) • ζ i ω) (Measure.pi fun _ ↦ scaledGaussian d h) P := by
  have hP : IsProbabilityMeasure P := hζ.iIndepFun.isProbabilityMeasure
  obtain ⟨hind, hlaw⟩ := isStandardGaussianSequence_iff_stdGaussian.1 hζ
  refine iIndepFun.hasLaw_pi (fun i ↦ ?_)
    ((hind.precomp Fin.val_injective).comp (fun _ x ↦ √(h : ℝ) • x) fun _ ↦ measurable_const_smul _)
  have h1 : HasLaw (fun x : EuclideanSpace ℝ (Fin d) ↦ √(h : ℝ) • x) (scaledGaussian d h) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨(measurable_const_smul _).aemeasurable, stdGaussian_map_smul h⟩
  exact h1.comp (hlaw i)

/-- The law of the first terms of a sequence `σ ζ_n`, times `√h`. -/
private lemma hasLaw_smul_toEuclideanLin [IsProbabilityMeasure P] {ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hζ : IsStandardGaussianSequence ζ P) (hσ : Measurable σ) (hind : IndepFun σ (fun ω n ↦ ζ n ω) P) (h : ℝ≥0) (r : ℕ) :
    HasLaw (fun ω (i : Fin r) ↦ √(h : ℝ) • Matrix.toEuclideanLin (σ ω) (ζ i ω)) (gaussianMixture (P.map σ) h r) P := by
  have hsel : Measurable fun (z : ℕ → EuclideanSpace ℝ (Fin d)) (i : Fin r) ↦ √(h : ℝ) • z i :=
    measurable_pi_iff.2 fun i ↦ (measurable_const_smul (√(h : ℝ))).comp (measurable_pi_apply (i : ℕ))
  have h0 : IndepFun σ (fun ω (i : Fin r) ↦ √(h : ℝ) • ζ i ω) P := hind.comp measurable_id hsel
  have h1 := hasLaw_gaussianMixture hσ (hasLaw_smul_of_isStandardGaussianSequence hζ h r) h0
  simpa only [map_smul] using h1

/-- A family whose law is a Gaussian mixture is rotatable. -/
private lemma isRotatable_of_hasLaw_gaussianMixture {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} [IsProbabilityMeasure μ] {h : ℝ≥0} {r : ℕ}
    {X : Fin r → Ω → EuclideanSpace ℝ (Fin d)} (hX : HasLaw (fun ω i ↦ X i ω) (gaussianMixture μ h r) P) : IsRotatable X P := by
  let Q : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))
  let ζ : ℕ → Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun n p ↦ p.2 n
  have hζ : IsStandardGaussianSequence ζ (μ.prod Q) := by
    refine isStandardGaussianSequence_of_map_eq_infinitePi (fun n ↦ (measurable_pi_apply n).comp measurable_snd) ?_
    change (μ.prod Q).map Prod.snd = Q
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun (Prod.fst : Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) → _) (fun p n ↦ ζ n p) (μ.prod Q) :=
    indepFun_prod measurable_id measurable_id
  have h1 := hasLaw_smul_toEuclideanLin hζ measurable_fst hind h r
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h1
  have h2 : IsRotatable (fun n p ↦ Matrix.toEuclideanLin p.1 (ζ n p)) (μ.prod Q) :=
    isRotatable_of_isIndepMatrixTransform_of_isStandardGaussianSequence hζ ⟨measurable_fst, hind, fun _ ↦ .of_forall fun _ ↦ rfl⟩
  have h3 := isRotatable_linearMap_comp (isRotatable_comp_embedding h2 (Fin.valEmbedding (n := r)))
    (√(h : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _)) (measurable_const_smul (√(h : ℝ)))
  exact isRotatable_of_identDistrib (hX.identDistrib h1) h3

/-- The first terms of a rotatable sequence in `ℝᵈ` are Gaussian mixtures, with one mixing law. -/
private lemma exists_hasLaw_gaussianMixture_of_isRotatable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ n, Measurable (X n)) (hrot : IsRotatable X P) :
    ∃ μ : Measure (Matrix (Fin d) (Fin d) ℝ), IsProbabilityMeasure μ ∧
      ∀ (h : ℝ≥0) (r : ℕ), HasLaw (fun ω (i : Fin r) ↦ √(h : ℝ) • X i ω) (gaussianMixture μ h r) P := by
  obtain ⟨Ω', mΩ', P', π, σ, ζ, hP', hπ, -, hζ, hσ⟩ := exists_isIndepMatrixTransform_of_isRotatable hX hrot
  refine ⟨P'.map σ, (Measure.isProbabilityMeasure_map_iff hσ.measurable.aemeasurable).2 hP', fun h r ↦ ?_⟩
  have hm : Measurable fun ω (i : Fin r) ↦ √(h : ℝ) • X i ω :=
    measurable_pi_iff.2 fun i ↦ (measurable_const_smul (√(h : ℝ))).comp (hX i)
  refine ⟨hm.aemeasurable, ?_⟩
  have h1 := (hasLaw_smul_toEuclideanLin hζ hσ.measurable hσ.indepFun h r).map_eq
  rw [← hπ.map_eq, Measure.map_map hm hπ.measurable, ← h1]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 hσ.ae_eq] with ω hω
  funext i
  simp only [Function.comp_apply, hω]

end Mixture

/-! ### Brownian drivers on both time sets -/

section Driver

variable {d : ℕ}

/-- The properties of a Brownian motion that are used below, for the time sets `ℝ≥0` and `[0, 1]`
together. -/
private structure IsBrownianDriver {Ω T : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace T] [Preorder T] [Zero T]
    (B : T → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (B t) P
  zero : ∀ᵐ ω ∂P, B 0 ω = 0
  cont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω
  hasLaw_increments : ∀ (n : ℕ) (s t : Fin n → T) (h : ℝ≥0), IsDisjointEqualLength s t h →
    HasLaw (fun ω i ↦ B (t i) ω - B (s i) ω) (Measure.pi fun _ ↦ scaledGaussian d h) P

/-- A Brownian motion in `ℝᵈ` has the properties of `IsBrownianDriver`. -/
private lemma isBrownianDriver_of_isBrownianVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) : IsBrownianDriver B P := by
  have hP : IsProbabilityMeasure P := hB.iIndepFun.isProbabilityMeasure
  refine ⟨fun t ↦ (Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB t).aemeasurable, ?_,
    (Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.2, fun n s t h hst ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    ext i
    exact hω i
  · refine iIndepFun.hasLaw_pi (fun i ↦ ?_) (iIndepFun_increments_of_isDisjointEqualLength
      (Kallenberg.Internal.Brownian.hasIndepIncrements_of_isBrownianVec hB) hst)
    have h1 := Kallenberg.Internal.Brownian.hasLaw_sub_of_isBrownianVec hB (hst.le i)
    have h2 : t i - s i = h := by
      rw [eq_add_toNNReal_of_isDisjointEqualLength hst i, Real.toNNReal_coe, add_tsub_cancel_left]
    rwa [h2] at h1

/-- A Brownian motion in `ℝᵈ` on `[0, 1]` has the properties of `IsBrownianDriver`. -/
private lemma isBrownianDriver_of_isBrownianVecOnUnitInterval {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : I → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVecOnUnitInterval B P) : IsBrownianDriver B P := by
  obtain ⟨Ω₀, m₀, P₀, W, -, -, hW0, -, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  obtain ⟨hc, hid⟩ := (isBrownianVecOnUnitInterval_iff_identDistrib hW).1 hB
  refine ⟨fun t ↦ (hid.comp (measurable_pi_apply t)).aemeasurable_fst, ?_, hc, fun n s t h hst ↦ ?_⟩
  · refine (hid.comp (measurable_pi_apply 0)).symm.ae_snd (p := fun x ↦ x = 0) (measurableSet_singleton 0) (.of_forall fun ω ↦ ?_)
    have h0 : unitInterval.toNNReal 0 = 0 := rfl
    simp only [Function.comp_apply, h0, hW0]
  · have h1 := (isBrownianDriver_of_isBrownianVec hW).hasLaw_increments n _ _ h (isDisjointEqualLength_toNNReal hst)
    have h2 := hid.comp (u := fun (x : I → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ x (t i) - x (s i))
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
    exact ⟨h2.aemeasurable_fst, h2.map_eq.trans h1.map_eq⟩

/-! ### Matrix mixtures of Brownian motions are rotatable -/

/-- A process with almost surely continuous paths is continuous in probability. -/
theorem isContinuousInProbability_of_ae_continuous {Ω T E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [PseudoMetricSpace T] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : T → Ω → E}
    (hZ : ∀ t, AEMeasurable (Z t) P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) : IsContinuousInProbability Z P := by
  intro t ε hε
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ (hZ (u n)).aestronglyMeasurable) ?_ ε hε
  filter_upwards [hc] with ω hω
  exact (hω.tendsto t).comp hu

/-- Step for [kallenberg2021], Proposition 27.15 (ii), sufficiency, for both time sets: a mixture
`σ B` of a Brownian motion by an independent random matrix is a rotatable process. -/
private lemma isRotatableProcess_of_isBrownianDriver {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [PseudoMetricSpace T] [Preorder T] [Zero T] {X B : T → Ω → EuclideanSpace ℝ (Fin d)} {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBrownianDriver B P) (hX : IsIndepMatrixTransform X σ B P) : IsRotatableProcess X P := by
  have hZ (t : T) : AEMeasurable (fun ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P :=
    aemeasurable_toEuclideanLin_comp hX.measurable.aemeasurable (hB.aemeasurable t)
  refine ⟨?_, fun t ↦ ?_, fun n s t h hst ↦ ?_⟩
  · filter_upwards [hX.ae_eq 0, hB.zero] with ω h1 h2
    rw [h1, h2, map_zero]
  · have h1 : IsContinuousInProbability (fun t ω ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) P := by
      refine isContinuousInProbability_of_ae_continuous hZ ?_
      filter_upwards [hB.cont] with ω hω
      exact (LinearMap.continuous_of_finiteDimensional _).comp hω
    exact TendstoInMeasure.congr (fun s ↦ (hX.ae_eq s).mono fun ω hω ↦ hω.symm) ((hX.ae_eq t).mono fun ω hω ↦ hω.symm) (h1 t)
  · obtain ⟨h', hst'⟩ : ∃ h' : ℝ≥0, IsDisjointEqualLength s t (h' : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      · have h0 : 0 ≤ h := by
          rw [← hst.dist_eq ⟨0, hn⟩]
          exact dist_nonneg
        exact ⟨⟨h, h0⟩, hst⟩
    have hdiff : Measurable fun (x : T → EuclideanSpace ℝ (Fin d)) (i : Fin n) ↦ x (t i) - x (s i) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h0 : IndepFun σ (fun ω (i : Fin n) ↦ B (t i) ω - B (s i) ω) P := hX.indepFun.comp measurable_id hdiff
    have h1 := hasLaw_gaussianMixture hX.measurable (hB.hasLaw_increments n s t h' hst') h0
    have hμ : IsProbabilityMeasure (P.map σ) := (Measure.isProbabilityMeasure_map_iff hX.measurable.aemeasurable).2 inferInstance
    refine isRotatable_of_hasLaw_gaussianMixture (h1.congr ?_)
    filter_upwards [ae_all_iff.2 fun i ↦ hX.ae_eq (t i), ae_all_iff.2 fun i ↦ hX.ae_eq (s i)] with ω h2 h3
    funext i
    rw [h2, h3, map_sub]

end Driver

/-! ### Dyadic grids -/

section Dyadic

variable {T : Type*} [PseudoMetricSpace T] [Preorder T] [Zero T]

/-- The points `q n j`, `j ≤ K n`, meant for `j 2⁻ⁿ`, form a dyadic grid of the time set `T`. -/
private structure IsDyadicGrid (q : ℕ → ℕ → T) (K : ℕ → ℕ) : Prop where
  zero : ∀ n, q n 0 = 0
  refine : ∀ n k j, q (n + k) (2 ^ k * j) = q n j
  one_le : 1 ≤ K 0
  mul_le : ∀ n k, 2 ^ k * K n ≤ K (n + k)
  intervals : ∀ n, IsDisjointEqualLength (fun i : Fin (K n) ↦ q n i) (fun i ↦ q n (i + 1)) (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ)
  dense : ∀ t, ∃ j : ℕ → ℕ, (∀ᶠ n in atTop, j n ≤ K n) ∧ Tendsto (fun n ↦ q n (j n)) atTop (𝓝 t)

variable {q : ℕ → ℕ → T} {K : ℕ → ℕ}

private lemma IsDyadicGrid.two_pow_le (hq : IsDyadicGrid q K) (n : ℕ) : 2 ^ n ≤ K n := by
  have h := hq.mul_le 0 n
  rw [Nat.zero_add] at h
  exact (Nat.le_mul_of_pos_right _ hq.one_le).trans h

private lemma IsDyadicGrid.eq_of_le (hq : IsDyadicGrid q K) {n N : ℕ} (h : n ≤ N) (j : ℕ) : q N (2 ^ (N - n) * j) = q n j := by
  have h1 := hq.refine n (N - n) j
  rwa [Nat.add_sub_cancel' h] at h1

private lemma IsDyadicGrid.mul_le_of_le (hq : IsDyadicGrid q K) {n N : ℕ} (h : n ≤ N) : 2 ^ (N - n) * K n ≤ K N := by
  have h1 := hq.mul_le n (N - n)
  rwa [Nat.add_sub_cancel' h] at h1

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- At every dyadic level, the increments of a rotatable process are a Gaussian mixture. The mixing
law is the same for all the levels. -/
private lemma exists_hasLaw_dyadic_increments [IsProbabilityMeasure P] (hq : IsDyadicGrid q K) {X : T → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ t, Measurable (X t)) (hX : IsRotatableProcess X P) :
    ∃ μ : Measure (Matrix (Fin d) (Fin d) ℝ), IsProbabilityMeasure μ ∧
      ∀ n, HasLaw (fun ω (i : Fin (K n)) ↦ X (q n (i + 1)) ω - X (q n i) ω) (gaussianMixture μ ((1 / 2 : ℝ≥0) ^ n) (K n)) P := by
  have hrot : ∀ N, IsRotatable (fun (i : Fin (K N)) ω ↦ X (q N (i + 1)) ω - X (q N i) ω) P := fun N ↦
    hX.hasRotatableIncrements _ _ _ _ (hq.intervals N)
  let R : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ √((2 : ℝ) ^ (k + 1)) • (X (q (k + 1) 2) ω - X (q (k + 1) 1) ω)
  have hRm : ∀ k, Measurable (R k) := fun k ↦ ((hXm _).sub (hXm _)).const_smul (√((2 : ℝ) ^ (k + 1)))
  have hR : ∀ (N r : ℕ) (_ : r ≤ N) (k : Fin r → ℕ) (_ : Function.Injective k) (_ : ∀ i, k i < N) (U : Matrix.orthogonalGroup (Fin r) ℝ),
      IdentDistrib (fun ω i ↦ ∑ j, (U : Matrix (Fin r) (Fin r) ℝ) i j • R (k j) ω)
        (fun ω (i : Fin r) ↦ √((2 : ℝ) ^ N) • (X (q N (i + 1)) ω - X (q N i) ω)) P P := by
    intro N r hr k hk hkN U
    have hpow : ∀ i, 2 ^ (N - (k i + 1)) * 2 = 2 ^ (N - k i) := fun i ↦ by
      rw [← pow_succ]
      congr 1
      have := hkN i
      omega
    have h := identDistrib_smul_grid_increments (y := fun j ω ↦ X (q N j) ω) (hrot N) (r := r)
      (hr.trans (Nat.lt_two_pow_self.le.trans (hq.two_pow_le N))) (a := fun i ↦ 2 ^ (N - (k i + 1)) * 1) (b := fun i ↦ 2 ^ (N - (k i + 1)) * 2)
      (c := fun i ↦ √((2 : ℝ) ^ (k i + 1))) (C := (2 : ℝ) ^ N) (by positivity) (fun i ↦ by omega) (fun i ↦ ?_) (fun i j hij ↦ ?_)
      (fun i ↦ ?_) U
    · simp only [fun i ↦ hq.eq_of_le (Nat.succ_le_of_lt (hkN i)) 1, fun i ↦ hq.eq_of_le (Nat.succ_le_of_lt (hkN i)) 2] at h
      exact h
    · rw [hpow]
      exact (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)).trans (hq.two_pow_le N)
    · rw [hpow, hpow, mul_one, mul_one]
      have hi := hkN i
      have hj := hkN j
      rcases lt_or_gt_of_ne (hk.ne hij) with h1 | h1
      · exact Or.inr (Nat.pow_le_pow_right two_pos (by omega))
      · exact Or.inl (Nat.pow_le_pow_right two_pos (by omega))
    · rw [Real.sq_sqrt (by positivity)]
      push_cast
      have h1 : (2 : ℝ) ^ N = 2 ^ (N - (k i + 1)) * 2 ^ (k i + 1) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt (hkN i))]
      rw [h1]
      ring
  have hR1 : ∀ (N r : ℕ) (_ : r ≤ N) (k : Fin r → ℕ) (_ : Function.Injective k) (_ : ∀ i, k i < N),
      IdentDistrib (fun ω i ↦ R (k i) ω) (fun ω (i : Fin r) ↦ √((2 : ℝ) ^ N) • (X (q N (i + 1)) ω - X (q N i) ω)) P P := by
    intro N r hr k hk hkN
    simpa only [Matrix.UnitaryGroup.one_val, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] using hR N r hr k hk hkN 1
  have hRrot : IsRotatable R P := by
    intro r k U
    let N : ℕ := r + Finset.univ.sup fun i ↦ k i + 1
    have hkN : ∀ i, k i < N := fun i ↦
      (Finset.le_sup (f := fun i ↦ k i + 1) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    exact (hR N r (Nat.le_add_right _ _) k k.injective hkN U).trans (hR1 N r (Nat.le_add_right _ _) k k.injective hkN).symm
  obtain ⟨μ, hμ, hlaw⟩ := exists_hasLaw_gaussianMixture_of_isRotatable hRm hRrot
  refine ⟨μ, hμ, fun n ↦ ?_⟩
  let N : ℕ := n + K n
  have hnN : n ≤ N := Nat.le_add_right _ _
  have h1 := identDistrib_smul_grid_increments (y := fun j ω ↦ X (q N j) ω) (hrot N) (r := K n)
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans (hq.mul_le_of_le hnN)) (a := fun i ↦ 2 ^ (N - n) * (i : ℕ))
    (b := fun i ↦ 2 ^ (N - n) * ((i : ℕ) + 1)) (c := fun _ ↦ √((2 : ℝ) ^ n)) (C := (2 : ℝ) ^ N) (by positivity)
    (fun i ↦ Nat.mul_le_mul_left _ (Nat.le_succ _)) (fun i ↦ (Nat.mul_le_mul_left _ i.2).trans (hq.mul_le_of_le hnN)) (fun i j hij ↦ ?_)
    (fun i ↦ ?_) 1
  · simp only [hq.eq_of_le hnN, Matrix.UnitaryGroup.one_val, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at h1
    have h2 := h1.trans (hR1 N (K n) (Nat.le_add_left _ _) (fun i ↦ i) Fin.val_injective fun i ↦ i.2.trans_le (Nat.le_add_left _ _)).symm
    have hu : Measurable fun (x : Fin (K n) → EuclideanSpace ℝ (Fin d)) i ↦ √(((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) • x i :=
      measurable_pi_iff.2 fun i ↦ (measurable_const_smul (√(((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ))).comp (measurable_pi_apply i)
    have h3 := h2.comp hu
    have h4 : √(((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) * √((2 : ℝ) ^ n) = 1 := by
      rw [← Real.sqrt_mul (NNReal.coe_nonneg _)]
      push_cast
      rw [← mul_pow]
      norm_num
    simp only [Function.comp_def, smul_smul, h4, one_smul] at h3
    exact ⟨h3.aemeasurable_fst, h3.map_eq.trans (hlaw _ _).map_eq⟩
  · rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h) : (i : ℕ) ≠ j) with h | h
    · exact Or.inl (Nat.mul_le_mul_left _ h)
    · exact Or.inr (Nat.mul_le_mul_left _ h)
  · rw [Real.sq_sqrt (by positivity)]
    push_cast
    have h2 : (2 : ℝ) ^ N = 2 ^ (N - n) * 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hnN]
    rw [h2]
    ring

/-- An enumeration of the points of a dyadic grid. -/
private def dyadicPoint (q : ℕ → ℕ → T) (K : ℕ → ℕ) (l : ℕ) : T :=
  q l.unpair.1 (min l.unpair.2 (K l.unpair.1))

/-- The laws of the increments at all the dyadic levels determine the law of a process at the dyadic
times. -/
private lemma identDistrib_dyadicPoint {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (hq : IsDyadicGrid q K) {X : T → Ω → EuclideanSpace ℝ (Fin d)} {Z : T → Ω' → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (X t)) (hZ : ∀ t, Measurable (Z t)) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hZ0 : ∀ᵐ ω ∂P', Z 0 ω = 0)
    (h : ∀ n, IdentDistrib (fun ω (i : Fin (K n)) ↦ X (q n (i + 1)) ω - X (q n i) ω)
      (fun ω (i : Fin (K n)) ↦ Z (q n (i + 1)) ω - Z (q n i) ω) P P') :
    IdentDistrib (fun ω l ↦ X (dyadicPoint q K l) ω) (fun ω l ↦ Z (dyadicPoint q K l) ω) P P' := by
  have hXs : AEMeasurable (fun ω l ↦ X (dyadicPoint q K l) ω) P := (measurable_pi_iff.2 fun l ↦ hX _).aemeasurable
  have hZs : AEMeasurable (fun ω l ↦ Z (dyadicPoint q K l) ω) P' := (measurable_pi_iff.2 fun l ↦ hZ _).aemeasurable
  refine ⟨hXs, hZs, ?_⟩
  have hJ : ∀ J : Finset ℕ, P.map (fun ω ↦ J.restrict fun l ↦ X (dyadicPoint q K l) ω) =
      P'.map fun ω ↦ J.restrict fun l ↦ Z (dyadicPoint q K l) ω := by
    intro J
    let N : ℕ := J.sup fun l ↦ l.unpair.1
    have hN : ∀ l ∈ J, l.unpair.1 ≤ N := fun l hl ↦ Finset.le_sup (f := fun l : ℕ ↦ l.unpair.1) hl
    let b : ℕ → ℕ := fun l ↦ 2 ^ (N - l.unpair.1) * min l.unpair.2 (K l.unpair.1)
    have hb : ∀ l ∈ J, b l ≤ K N := fun l hl ↦ (Nat.mul_le_mul_left _ (min_le_right _ _)).trans (hq.mul_le_of_le (hN l hl))
    have hqb : ∀ l ∈ J, q N (b l) = dyadicPoint q K l := fun l hl ↦ hq.eq_of_le (hN l hl) _
    let u : (Fin (K N) → EuclideanSpace ℝ (Fin d)) → J → EuclideanSpace ℝ (Fin d) :=
      fun x l ↦ ∑ i : Fin (K N), if 0 ≤ (i : ℕ) ∧ (i : ℕ) < b l then x i else 0
    have hu : Measurable u := by
      refine measurable_pi_iff.2 fun l ↦ Finset.measurable_sum _ fun i _ ↦ ?_
      split_ifs
      · exact measurable_pi_apply i
      · exact measurable_const
    have hrep : ∀ (x : T → EuclideanSpace ℝ (Fin d)), x 0 = 0 →
        u (fun i ↦ x (q N (i + 1)) - x (q N i)) = J.restrict fun l ↦ x (dyadicPoint q K l) := by
      intro x hx
      funext l
      have h1 := sum_ite_sub (fun j ↦ x (q N j)) (Nat.zero_le (b l)) (hb l l.2)
      simp only [hq.zero, hx, sub_zero, hqb l l.2] at h1
      exact h1
    have h1 := ((h N).comp hu).map_eq
    refine (Measure.map_congr ?_).trans (h1.trans (Measure.map_congr ?_))
    · filter_upwards [hX0] with ω hω
      exact (hrep (fun t ↦ X t ω) hω).symm
    · filter_upwards [hZ0] with ω hω
      exact hrep (fun t ↦ Z t ω) hω
  have h1 := isProjectiveLimit_map hXs
  simp_rw [hJ] at h1
  exact h1.unique (isProjectiveLimit_map hZs)

/-- Step for [kallenberg2021], Proposition 27.15 (ii), necessity, for both time sets: a rotatable
process has the form `σ w_t` on some extension of the probability space, where `w` is a random
continuous path with the law of a given Brownian path, independent of `σ`. -/
private lemma exists_extension_of_isRotatableProcess [IsProbabilityMeasure P] [LocallyCompactSpace T] [SecondCountableTopology T]
    (hq : IsDyadicGrid q K) {X : T → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, Measurable (X t)) (hX : IsRotatableProcess X P)
    {Ω₀ : Type*} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {W : Ω₀ → C(T, EuclideanSpace ℝ (Fin d))}
    (hWm : Measurable W) (hW : IsBrownianDriver (fun t ω ↦ W ω t) P₀) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
      (w : Ω' → C(T, EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IdentDistrib w W P' P₀ ∧ IsIndepMatrixTransform (fun t ω ↦ X t (π ω)) σ (fun t ω ↦ w ω t) P' := by
  have hSB : StandardBorelSpace (Matrix (Fin d) (Fin d) ℝ) := inferInstanceAs (StandardBorelSpace (Fin d → Fin d → ℝ))
  have hSC : StandardBorelSpace C(T, EuclideanSpace ℝ (Fin d)) := Kallenberg.Internal.FunctionalConvergence.standardBorelSpace_continuousMap
  obtain ⟨μ, hμ, hlaw⟩ := exists_hasLaw_dyadic_increments hq hXm hX
  let V₀ : Matrix (Fin d) (Fin d) ℝ × Ω₀ → Matrix (Fin d) (Fin d) ℝ × C(T, EuclideanSpace ℝ (Fin d)) := fun p ↦ (p.1, W p.2)
  have hV₀ : Measurable V₀ := measurable_fst.prodMk (hWm.comp measurable_snd)
  let Φ : T → Matrix (Fin d) (Fin d) ℝ × C(T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun t v ↦ Matrix.toEuclideanLin v.1 (v.2 t)
  have hΦ : ∀ t, Measurable (Φ t) := fun t ↦
    measurable_toEuclideanLin_comp (M := fun v : Matrix (Fin d) (Fin d) ℝ × C(T, EuclideanSpace ℝ (Fin d)) ↦ v.1) (z := fun v ↦ v.2 t)
      measurable_fst ((ContinuousMap.measurable_eval t).comp measurable_snd)
  have hZm : ∀ t, Measurable fun p ↦ Φ t (V₀ p) := fun t ↦ (hΦ t).comp hV₀
  have hsnd : HasLaw (Prod.snd : Matrix (Fin d) (Fin d) ℝ × Ω₀ → Ω₀) P₀ (μ.prod P₀) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hfst : (μ.prod P₀).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hpath : Measurable fun (f : C(T, EuclideanSpace ℝ (Fin d))) t ↦ f t := measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
  have hident := identDistrib_dyadicPoint (P' := μ.prod P₀) hq (Z := fun t p ↦ Φ t (V₀ p)) hXm hZm hX.zero ?_ fun n ↦ ?_
  · have hcont : ∀ t, ∃ n : ℕ → ℕ, TendstoInMeasure P (fun k ω ↦ X (dyadicPoint q K (n k)) ω) atTop (fun ω ↦ X t ω) ∧
        TendstoInMeasure (μ.prod P₀) (fun k p ↦ Φ (dyadicPoint q K (n k)) (V₀ p)) atTop (fun p ↦ Φ t (V₀ p)) := by
      intro t
      obtain ⟨j, hj, hjt⟩ := hq.dense t
      have hD : Tendsto (fun k ↦ dyadicPoint q K (Nat.pair k (j k))) atTop (𝓝 t) := by
        refine hjt.congr' ?_
        filter_upwards [hj] with k hk
        simp only [dyadicPoint, Nat.unpair_pair, min_eq_left hk]
      have hZc : IsContinuousInProbability (fun t p ↦ Φ t (V₀ p)) (μ.prod P₀) :=
        isContinuousInProbability_of_ae_continuous (fun t ↦ (hZm t).aemeasurable)
          (.of_forall fun p ↦ (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin p.1)).comp (W p.2).continuous)
      exact ⟨fun k ↦ Nat.pair k (j k), fun ε hε ↦ (hX.isContinuousInProbability t ε hε).comp hD, fun ε hε ↦ (hZc t ε hε).comp hD⟩
    obtain ⟨Ω', mΩ', P', π, V', hP', hπ, hsurj, hV', hVlaw, heq⟩ :=
      exists_extension_eq_comp_of_tendstoInMeasure (P₀ := μ.prod P₀) hXm hV₀ hΦ hident hcont
    have hind₀ : IndepFun (fun p ↦ (V₀ p).1) (fun p ↦ (V₀ p).2) (μ.prod P₀) := indepFun_prod measurable_id hWm
    have hind : IndepFun (fun ω ↦ (V' ω).1) (fun ω ↦ (V' ω).2) P' := indepFun_of_identDistrib_pair hind₀ hVlaw.symm
    have hind' : IndepFun (fun ω ↦ (V' ω).1) (fun ω t ↦ (V' ω).2 t) P' := hind.comp measurable_id hpath
    have h1 : IdentDistrib (fun p ↦ (V₀ p).2) W (μ.prod P₀) P₀ :=
      ⟨(measurable_snd.comp hV₀).aemeasurable, hWm.aemeasurable,
        (Measure.map_map hWm measurable_snd).symm.trans (by rw [hsnd.map_eq])⟩
    exact ⟨Ω', mΩ', P', π, fun ω ↦ (V' ω).1, fun ω ↦ (V' ω).2, hP', hπ, hsurj, (hVlaw.comp measurable_snd).trans h1,
      measurable_fst.comp hV', hind', heq⟩
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hW.zero] with p hp
    change Matrix.toEuclideanLin p.1 (W p.2 0) = 0
    rw [hp, map_zero]
  · have h1 := (hW.hasLaw_increments (K n) _ _ _ (hq.intervals n)).comp hsnd
    have hinc : Measurable fun (ω : Ω₀) (i : Fin (K n)) ↦ W ω (q n (i + 1)) - W ω (q n i) := measurable_pi_iff.2 fun i ↦
      ((ContinuousMap.measurable_eval _).comp hWm).sub ((ContinuousMap.measurable_eval _).comp hWm)
    have h2 := hasLaw_gaussianMixture (measurable_fst : Measurable (Prod.fst : Matrix (Fin d) (Fin d) ℝ × Ω₀ → _)) h1
      (indepFun_prod measurable_id hinc)
    rw [hfst] at h2
    refine (hlaw n).identDistrib (h2.congr (.of_forall fun p ↦ funext fun i ↦ ?_))
    exact (map_sub (Matrix.toEuclideanLin p.1) _ _).symm

end Dyadic

/-! ### The grids of the two time sets -/

section Grids

private lemma tendsto_floor_div_two_pow {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n : ℕ ↦ (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))

private lemma two_pow_mul_div (n k j : ℕ) : ((2 ^ k * j : ℕ) : ℝ) / 2 ^ (n + k) = (j : ℝ) / 2 ^ n := by
  push_cast
  rw [pow_add, mul_comm ((2 : ℝ) ^ n), mul_div_mul_left _ _ (by positivity)]

/-- The points `j 2⁻ⁿ`, `j ≤ 4ⁿ`, form a dyadic grid of `ℝ≥0`. -/
private lemma isDyadicGrid_nnreal : IsDyadicGrid (fun n j ↦ (j : ℝ≥0) / 2 ^ n) fun n ↦ 4 ^ n where
  zero n := by simp
  refine n k j := NNReal.coe_injective (by simpa using two_pow_mul_div n k j)
  one_le := by simp
  mul_le n k := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) k)
  intervals n := by
    have hp : Monotone fun j : ℕ ↦ (j : ℝ≥0) / 2 ^ n := fun a b hab ↦ by
      have : (a : ℝ≥0) ≤ b := by exact_mod_cast hab
      dsimp only
      gcongr
    refine ⟨fun i ↦ hp (Nat.le_succ _), fun i ↦ ?_, fun _ _ hij ↦ hp.pairwise_disjoint_on_Ioc_succ (Fin.val_injective.ne hij)⟩
    rw [NNReal.dist_eq, abs_sub_comm]
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow]
  dense t := by
    refine ⟨fun n ↦ ⌊(t : ℝ) * 2 ^ n⌋₊, ?_, NNReal.tendsto_coe.1 (by simpa using tendsto_floor_div_two_pow t.2)⟩
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop (t : ℝ)] with n hn
    refine Nat.floor_le_of_le ?_
    have h : ((4 ^ n : ℕ) : ℝ) = 2 ^ n * 2 ^ n := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [h]
    gcongr

private lemma coe_dyadicTime (n j : ℕ) : ((dyadicTime n j : I) : ℝ) = min ((j : ℝ) / 2 ^ n) 1 := rfl

/-- The points `j 2⁻ⁿ`, `j ≤ 2ⁿ`, form a dyadic grid of `[0, 1]`. -/
private lemma isDyadicGrid_unitInterval : IsDyadicGrid dyadicTime fun n ↦ 2 ^ n where
  zero n := Subtype.ext (by simp [coe_dyadicTime])
  refine n k j := Subtype.ext (by rw [coe_dyadicTime, coe_dyadicTime, two_pow_mul_div])
  one_le := by simp
  mul_le n k := by rw [pow_add, mul_comm]
  intervals n := by
    have hp : Monotone (dyadicTime n) := fun a b hab ↦ by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      change min ((a : ℝ) / 2 ^ n) 1 ≤ min ((b : ℝ) / 2 ^ n) 1
      gcongr
    refine ⟨fun i ↦ hp (Nat.le_succ _), fun i ↦ ?_, fun _ _ hij ↦ hp.pairwise_disjoint_on_Ioc_succ (Fin.val_injective.ne hij)⟩
    have h1 : ∀ j : ℕ, j ≤ 2 ^ n → min ((j : ℝ) / 2 ^ n) 1 = (j : ℝ) / 2 ^ n := fun j hj ↦
      min_eq_left ((div_le_one (by positivity)).2 (by exact_mod_cast hj))
    rw [Subtype.dist_eq, Real.dist_eq, coe_dyadicTime, coe_dyadicTime, h1 _ i.2.le, h1 _ i.2, abs_sub_comm]
    push_cast
    rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity), one_div_pow]
  dense t := by
    refine ⟨fun n ↦ ⌊(t : ℝ) * 2 ^ n⌋₊, .of_forall fun n ↦ ?_, tendsto_subtype_rng.2 ?_⟩
    · refine Nat.floor_le_of_le ?_
      push_cast
      exact mul_le_of_le_one_left (by positivity) t.2.2
    · have h := (tendsto_floor_div_two_pow t.2.1).min (tendsto_const_nhds (x := (1 : ℝ)))
      rw [min_eq_left t.2.2] at h
      exact h

end Grids

/-! ### The representations -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- A random continuous path with the law of a Brownian path is a Brownian motion. -/
private lemma isBrownianVec_of_identDistrib {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    {W' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (h : IdentDistrib W W' P P') (hW' : IsBrownianVec (fun t ω ↦ W' ω t) P') :
    IsBrownianVec (fun t ω ↦ W ω t) P := by
  obtain ⟨h1, h2, -⟩ := Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hW'
  refine Kallenberg.Internal.Brownian.isBrownianVec_iff.2 ⟨fun n t ht ↦ ?_, fun t ↦ ?_, ae_of_all _ fun ω ↦ (W ω).continuous⟩
  · refine Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib (IdentDistrib.symm ?_) (h1 n t ht)
    exact h.comp (u := fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin n) ↦ w (t i.succ) - w (t i.castSucc))
      (measurable_pi_iff.2 fun i ↦ (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
  · have h3 := h.comp (ContinuousMap.measurable_eval t)
    exact ⟨h3.aemeasurable_fst, h3.map_eq.trans (h2 t).map_eq⟩

/-- [kallenberg2021], Proposition 27.15 (ii) on `ℝ≥0`: a process `X` in `ℝᵈ` is rotatable iff on
some extension of the probability space `X_t = σ B_t` almost surely, for every `t`, for a random
`d × d` matrix `σ` and a Brownian motion `B` in `ℝᵈ` independent of `σ`. -/
theorem isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVec [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ t, Measurable (X t)) :
    IsRotatableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBrownianVec B P' ∧ IsIndepMatrixTransform (fun t ω ↦ X t (π ω)) σ B P' := by
  constructor
  · intro hrot
    obtain ⟨Ω₀, m₀, P₀, W, hP₀, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
    let W' : Ω₀ → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦ ⟨fun t ↦ W t ω, hWc ω⟩
    have hW'm : Measurable W' := ContinuousMap.measurable_iff_eval.2 hWm
    obtain ⟨Ω', mΩ', P', π, σ, w, hP', hπ, hsurj, hw, hσ⟩ := exists_extension_of_isRotatableProcess isDyadicGrid_nnreal hX hrot hW'm
      (isBrownianDriver_of_isBrownianVec hW)
    exact ⟨Ω', mΩ', P', π, σ, fun t ω ↦ w ω t, hP', hπ, hsurj, isBrownianVec_of_identDistrib hw hW, hσ⟩
  · rintro ⟨Ω', mΩ', P', π, σ, B, hP', hπ, -, hB, hσ⟩
    exact isRotatableProcess_of_comp_measurePreserving hπ hX
      (isRotatableProcess_of_isBrownianDriver (isBrownianDriver_of_isBrownianVec hB) hσ)

/-- [kallenberg2021], Proposition 27.15 (ii) on `[0, 1]`: a process `X` in `ℝᵈ` is rotatable iff on
some extension of the probability space `X_t = σ B_t` almost surely, for every `t`, for a random
`d × d` matrix `σ` and a Brownian motion `B` in `ℝᵈ` on `[0, 1]` independent of `σ`. -/
theorem isRotatableProcess_iff_exists_isIndepMatrixTransform_isBrownianVecOnUnitInterval [IsProbabilityMeasure P]
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, Measurable (X t)) :
    IsRotatableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsBrownianVecOnUnitInterval B P' ∧ IsIndepMatrixTransform (fun t ω ↦ X t (π ω)) σ B P' := by
  constructor
  · intro hrot
    obtain ⟨Ω₀, m₀, P₀, W, hP₀, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
    let W' : Ω₀ → C(I, EuclideanSpace ℝ (Fin d)) :=
      fun ω ↦ ⟨fun t ↦ W (unitInterval.toNNReal t) ω, (hWc ω).comp unitInterval.toNNReal_continuous⟩
    have hW'm : Measurable W' := ContinuousMap.measurable_iff_eval.2 fun t ↦ hWm _
    have hpath : Measurable fun (f : C(I, EuclideanSpace ℝ (Fin d))) t ↦ f t := measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
    have hWI : IsBrownianVecOnUnitInterval (fun t ω ↦ W' ω t) P₀ := (isBrownianVecOnUnitInterval_iff_identDistrib hW).2
      ⟨.of_forall fun ω ↦ (W' ω).continuous, IdentDistrib.refl (hpath.comp hW'm).aemeasurable⟩
    obtain ⟨Ω', mΩ', P', π, σ, w, hP', hπ, hsurj, hw, hσ⟩ := exists_extension_of_isRotatableProcess isDyadicGrid_unitInterval hX hrot hW'm
      (isBrownianDriver_of_isBrownianVecOnUnitInterval hWI)
    exact ⟨Ω', mΩ', P', π, σ, fun t ω ↦ w ω t, hP', hπ, hsurj, (isBrownianVecOnUnitInterval_iff_identDistrib hW).2
      ⟨.of_forall fun ω ↦ (w ω).continuous, hw.comp hpath⟩, hσ⟩
  · rintro ⟨Ω', mΩ', P', π, σ, B, hP', hπ, -, hB, hσ⟩
    exact isRotatableProcess_of_comp_measurePreserving hπ hX
      (isRotatableProcess_of_isBrownianDriver (isBrownianDriver_of_isBrownianVecOnUnitInterval hB) hσ)

end Representation

end Kallenberg.Internal.Exchangeability
