/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.JumpProcess.Points

/-! # The Poisson law, and elementary properties of Poisson processes

The mean of the Poisson law, random variables with a Poisson law, the images and restrictions of a
Poisson process, and the mean of the integral of a function with respect to a Poisson process. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### The Poisson law -/

/-- The weight `e^{-r} r^n / n!` of the integer `n` under the Poisson law with mean `r`. -/
noncomputable def poissonWeight (r : ℝ≥0) (n : ℕ) : ℝ :=
  Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / ((n.factorial : ℕ) : ℝ)

/-- The Poisson weights are nonnegative. -/
lemma poissonWeight_nonneg (r : ℝ≥0) (n : ℕ) : 0 ≤ poissonWeight r n := by
  unfold poissonWeight
  positivity

/-- The Poisson weights have sum `1`. -/
lemma hasSum_poissonWeight (r : ℝ≥0) : HasSum (poissonWeight r) 1 :=
  hasSum_one_poissonMeasure r

/-- The integral with respect to a Poisson law, as a series. -/
lemma lintegral_poissonMeasure (r : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂poissonMeasure r = ∑' n, ENNReal.ofReal (poissonWeight r n) * f n := by
  rw [poissonMeasure, lintegral_sum_measure]
  congr with n
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

/-- The relation `(n + 1) p (n + 1) = r p n` between consecutive Poisson weights. -/
lemma poissonWeight_succ_mul (r : ℝ≥0) (n : ℕ) :
    poissonWeight r (n + 1) * ((n : ℝ) + 1) = poissonWeight r n * (r : ℝ) := by
  unfold poissonWeight
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp

/-- The mean of the Poisson law with parameter `r` is `r`. -/
lemma lintegral_natCast_poissonMeasure (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r = r := by
  have hstep (n : ℕ) : ENNReal.ofReal (poissonWeight r (n + 1)) * ((n + 1 : ℕ) : ℝ≥0∞) =
      r * (ENNReal.ofReal (poissonWeight r n) * 1) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (poissonWeight_nonneg r _), Nat.cast_add_one,
      poissonWeight_succ_mul, ENNReal.ofReal_mul (poissonWeight_nonneg r n), ENNReal.ofReal_coe_nnreal,
      mul_one, mul_comm]
  rw [lintegral_poissonMeasure, tsum_eq_zero_add' ENNReal.summable]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_left, ← lintegral_poissonMeasure r fun _ ↦ 1]
  simp

/-- The mean of the Poisson law with parameter `r`, as a law on `[0, ∞]`, is `r`. -/
lemma lintegral_map_poissonMeasure (r : ℝ≥0) :
    ∫⁻ x : ℝ≥0∞, x ∂((poissonMeasure r).map fun n : ℕ ↦ (n : ℝ≥0∞)) = r := by
  rw [lintegral_map (f := fun x : ℝ≥0∞ ↦ x) measurable_id (measurable_of_countable _)]
  exact lintegral_natCast_poissonMeasure r

/-- The Poisson law with mean `0` is the unit mass at `0`. -/
lemma poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [poissonMeasure_singleton, Measure.dirac_apply]
  cases n <;> simp

/-! ### Images and restrictions of a Poisson process -/

/-- The image of a Poisson process under a measurable map is a Poisson process, if the image of the
intensity is σ-finite. -/
lemma isPoissonProcess_map_of_measurable {Ω S T : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    {g : S → T} (hg : Measurable g) [SigmaFinite (μ.map g)] (hξ : IsPoissonProcess ξ μ P) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map g) (μ.map g) P := by
  refine ⟨(Measure.measurable_map g hg).comp hξ.measurable, inferInstance, fun B hB hfin ↦ ?_,
    fun n B hB hfin hdisj ↦ ?_⟩
  · rw [Measure.map_apply hg hB] at hfin
    simpa only [Measure.map_apply hg hB] using hξ.hasLaw_apply (g ⁻¹' B) (hg hB) hfin
  · simp_rw [Measure.map_apply hg (hB _)] at hfin ⊢
    exact hξ.iIndepFun_apply n (fun i ↦ g ⁻¹' B i) (fun i ↦ hg (hB i)) hfin fun i j hij ↦ (hdisj hij).preimage g

/-- The restriction of a Poisson process with intensity `μ` to a measurable set `A` is a Poisson
process with intensity `μ.restrict A`. -/
lemma isPoissonProcess_restrict {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} {A : Set S}
    (hξ : IsPoissonProcess ξ μ P) (hA : MeasurableSet A) :
    IsPoissonProcess (fun ω ↦ (ξ ω).restrict A) (μ.restrict A) P := by
  have := hξ.sigmaFinite
  refine ⟨(Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA).comp hξ.measurable, inferInstance, fun B hB hfin ↦ ?_,
    fun n B hB hfin hdisj ↦ ?_⟩
  · rw [Measure.restrict_apply hB] at hfin
    simpa only [Measure.restrict_apply hB] using hξ.hasLaw_apply (B ∩ A) (hB.inter hA) hfin
  · simp_rw [Measure.restrict_apply (hB _)] at hfin ⊢
    exact hξ.iIndepFun_apply n (fun i ↦ B i ∩ A) (fun i ↦ (hB i).inter hA) hfin
      fun i j hij ↦ (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left

/-- The image of a Poisson process under a measurable embedding is a Poisson process, whose
intensity is the image of the intensity. -/
lemma isPoissonProcess_map {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    {g : S → T} (hg : MeasurableEmbedding g) (hξ : IsPoissonProcess ξ μ P) :
    IsPoissonProcess (fun ω ↦ (ξ ω).map g) (μ.map g) P := by
  have := hξ.sigmaFinite
  have : SigmaFinite (μ.map g) := hg.sigmaFinite_map
  exact isPoissonProcess_map_of_measurable hg.measurable hξ

/-! ### The sum of two independent Poisson processes -/

/-- If the families `x` and `y` are independent of each other, and each consists of independent
variables, then the pairs `(x i, y i)` are independent. -/
lemma iIndepFun_pair_of_indepFun {Ω ι U V : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace U] [MeasurableSpace V] {P : Measure Ω}
    [IsProbabilityMeasure P] {x : ι → Ω → U} {y : ι → Ω → V}
    (hx : ∀ i, Measurable (x i)) (hy : ∀ i, Measurable (y i))
    (hxind : iIndepFun x P) (hyind : iIndepFun y P)
    (hxy : IndepFun (fun ω i ↦ x i ω) (fun ω i ↦ y i ω) P) :
    iIndepFun (fun i ω ↦ (x i ω, y i ω)) P := by
  have hX : Measurable fun ω i ↦ x i ω := measurable_pi_iff.2 hx
  have hY : Measurable fun ω i ↦ y i ω := measurable_pi_iff.2 hy
  let (i : ι) : IsFiniteMeasure (P.map (x i)) := Measure.isFiniteMeasure_map P _
  let (i : ι) : IsFiniteMeasure (P.map (y i)) := Measure.isFiniteMeasure_map P _
  let e := MeasurableEquiv.arrowProdEquivProdArrow U V ι
  have hp : MeasurePreserving e.symm
      ((Measure.pi fun i ↦ P.map (x i)).prod (Measure.pi fun i ↦ P.map (y i)))
      (Measure.pi fun i ↦ (P.map (x i)).prod (P.map (y i))) :=
    MeasurePreserving.symm e
      (measurePreserving_arrowProdEquivProdArrow U V ι (fun i ↦ P.map (x i)) (fun i ↦ P.map (y i)))
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hx i).prodMk (hy i)).aemeasurable]
  calc
    P.map (fun ω i ↦ (x i ω, y i ω)) =
        (P.map fun ω ↦ ((fun i ↦ x i ω), fun i ↦ y i ω)).map e.symm := by
      rw [Measure.map_map e.symm.measurable (hX.prodMk hY)]
      rfl
    _ = Measure.pi fun i ↦ (P.map (x i)).prod (P.map (y i)) := by
      rw [hxy.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
        hxind.map_fun_eq_pi_map fun i ↦ (hx i).aemeasurable,
        hyind.map_fun_eq_pi_map fun i ↦ (hy i).aemeasurable, hp.map_eq]
    _ = Measure.pi fun i ↦ P.map fun ω ↦ (x i ω, y i ω) :=
      congrArg Measure.pi (funext fun i ↦ ((hxy.comp (measurable_pi_apply i)
        (measurable_pi_apply i)).map_prod_eq_prod_map_map (hx i).aemeasurable
          (hy i).aemeasurable).symm)

/-- The sum of two independent Poisson processes is a Poisson process, whose intensity is the sum of
the intensities. -/
lemma isPoissonProcess_add {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ η : Ω → Measure S} {μ ν : Measure S}
    (hξ : IsPoissonProcess ξ μ P) (hη : IsPoissonProcess η ν P) (hind : IndepFun ξ η P) :
    IsPoissonProcess (fun ω ↦ ξ ω + η ω) (μ + ν) P := by
  have : IsProbabilityMeasure P := (hξ.hasLaw_apply ∅ .empty (by simp)).isProbabilityMeasure
  have := hξ.sigmaFinite
  have := hη.sigmaFinite
  have hfin {B : Set S} (h : (μ + ν) B ≠ ∞) : μ B ≠ ∞ ∧ ν B ≠ ∞ := by
    rwa [Measure.add_apply, ENNReal.add_ne_top] at h
  refine ⟨hξ.measurable.add hη.measurable, inferInstance, fun B hB h ↦ ?_, fun n B hB h hdisj ↦ ?_⟩
  · have hsum := (hind.comp (Measure.measurable_coe hB)
      (Measure.measurable_coe hB)).hasLaw_add_map_cast_poissonMeasure
        (hξ.hasLaw_apply B hB (hfin h).1) (hη.hasLaw_apply B hB (hfin h).2)
    rw [← ENNReal.toNNReal_add (hfin h).1 (hfin h).2] at hsum
    exact hsum
  · have hv : Measurable fun (ρ : Measure S) i ↦ ρ (B i) :=
      measurable_pi_iff.2 fun i ↦ Measure.measurable_coe (hB i)
    exact (iIndepFun_pair_of_indepFun (fun i ↦ (Measure.measurable_coe (hB i)).comp hξ.measurable)
      (fun i ↦ (Measure.measurable_coe (hB i)).comp hη.measurable)
      (hξ.iIndepFun_apply n B hB (fun i ↦ (hfin (h i)).1) hdisj)
      (hη.iIndepFun_apply n B hB (fun i ↦ (hfin (h i)).2) hdisj) (hind.comp hv hv)).comp
        (fun _ p ↦ p.1 + p.2) fun _ ↦ measurable_add

/-! ### The mean of a Poisson process -/

/-- The intensity of a Poisson process is its mean: `E (ξ B) = μ B` for every measurable `B`. -/
lemma lintegral_apply_of_isPoissonProcess {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω}
    (hξ : IsPoissonProcess ξ μ P) {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω, ξ ω B ∂P = μ B := by
  have hfin : ∀ C, MeasurableSet C → μ C ≠ ∞ → ∫⁻ ω, ξ ω C ∂P = μ C := fun C hC hCfin ↦ by
    have h := (hξ.hasLaw_apply C hC hCfin).lintegral_comp (f := fun x : ℝ≥0∞ ↦ x) aemeasurable_id
    rw [h, lintegral_map_poissonMeasure, ENNReal.coe_toNNReal hCfin]
  have : SigmaFinite μ := hξ.sigmaFinite
  have hmono : Monotone fun n ↦ B ∩ spanningSets μ n :=
    fun _ _ hmn ↦ Set.inter_subset_inter_right B (monotone_spanningSets μ hmn)
  have hmeas (n : ℕ) : MeasurableSet (B ∩ spanningSets μ n) := hB.inter (measurableSet_spanningSets μ n)
  have hsup (ν : Measure S) : ν B = ⨆ n, ν (B ∩ spanningSets μ n) := by
    rw [← hmono.measure_iUnion, ← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
  simp_rw [hsup]
  rw [lintegral_iSup (f := fun n ω ↦ ξ ω (B ∩ spanningSets μ n))
    (fun n ↦ (Measure.measurable_coe (hmeas n)).comp hξ.measurable)
    fun _ _ hmn ω ↦ measure_mono (hmono hmn)]
  exact iSup_congr fun n ↦ hfin _ (hmeas n)
    ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne

/-- A Poisson process with intensity zero is almost surely zero. -/
lemma ae_eq_zero_of_isPoissonProcess_zero {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ 0 P) :
    ∀ᵐ ω ∂P, ξ ω = 0 :=
  (Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ .univ rfl).mono
    fun _ h ↦ Measure.measure_univ_eq_zero.1 h

/-- The intensity of a Poisson process is its mean measure. -/
lemma bind_eq_of_isPoissonProcess {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P) :
    P.bind ξ = μ := by
  ext B hB
  rw [Measure.bind_apply hB hξ.measurable.aemeasurable]
  exact lintegral_apply_of_isPoissonProcess hξ hB

/-- The integral of a simple function, as a sum over its nonzero values. -/
lemma lintegral_eq_sum_erase_zero {α : Type*} [MeasurableSpace α]
    (φ : SimpleFunc α ℝ≥0∞) (ν : Measure α) :
    ∫⁻ s, φ s ∂ν = ∑ y ∈ φ.range.erase 0, y * ν (φ ⁻¹' {y}) := by
  rw [SimpleFunc.lintegral_eq_lintegral]
  unfold SimpleFunc.lintegral
  rw [Finset.sum_erase φ.range (f := fun x ↦ x * ν (φ ⁻¹' {x})) (by simp)]

/-- `E (ξ f) = μ f` for a Poisson process `ξ` with intensity `μ` and a measurable function `f ≥ 0`.
-/
lemma lintegral_lintegral_of_isPoissonProcess {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {P : Measure Ω} (hξ : IsPoissonProcess ξ μ P)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ s, f s ∂ξ ω ∂P = ∫⁻ s, f s ∂μ := by
  rw [← Measure.lintegral_bind hξ.measurable.aemeasurable hf.aemeasurable,
    bind_eq_of_isPoissonProcess hξ]

end Kallenberg.Internal.PointProcesses
