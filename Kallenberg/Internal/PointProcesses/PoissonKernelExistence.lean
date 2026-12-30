/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.FinitePoissonModel
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Prod
/-! # Auxiliary results: the Poisson kernel
Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/
@[expose] public section
open Filter MeasureTheory ProbabilityTheory Complex
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace Kallenberg.Internal.PointProcesses
section FiniteSigmaConstruction
open FiniteModel
open Kallenberg.Internal.InfinitelyDivisible (measurable_toLp_real measurable_ofLp_real measurable_natCast_pi_real
  measurable_natCast_pi_ennreal injective_natCast_pi_real measure_map_injective_of_injective)
attribute [local instance] isProbabilityMeasure_finP
variable {S : Type*} [MeasurableSpace S]
private noncomputable def part (ν : Measure S) [SigmaFinite ν] (n : ℕ) : Set S :=
  disjointed (spanningSets ν) n
private theorem measure_part_lt_top (ν : Measure S) [SigmaFinite ν] (n : ℕ) :
    ν (part ν n) < ∞ :=
  (measure_mono (disjointed_subset (spanningSets ν) n)).trans_lt (measure_spanningSets_lt_top ν n)
private local instance part_restrict_isFiniteMeasure (ν : Measure S) [SigmaFinite ν] (n : ℕ) :
    IsFiniteMeasure (ν.restrict (part ν n)) where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_part_lt_top ν n
private theorem sum_restrict_part (ν : Measure S) [SigmaFinite ν] :
    Measure.sum (fun n ↦ ν.restrict (part ν n)) = ν := by
  simpa [part] using sum_restrict_disjointed_spanningSets ν ν
private noncomputable def sigmaP (ν : Measure S) [SigmaFinite ν] : Measure (ℕ → FinModel S) :=
  Measure.infinitePi (fun n ↦ finP (ν.restrict (part ν n)))
private noncomputable def sigmaEta {S : Type*} [MeasurableSpace S] (ω : ℕ → FinModel S) : Measure S :=
  Measure.sum (fun n ↦ finEta (ω n))
private theorem sigmaEta_measurable {S : Type*} [MeasurableSpace S] :
    Measurable (sigmaEta (S := S)) := by
  refine Measure.measurable_of_measurable_coe sigmaEta fun B hB ↦ ?_
  have hterm : ∀ n : ℕ, Measurable (fun ω : ℕ → FinModel S ↦ finEta (ω n) B) := fun n ↦
    (Measure.measurable_coe hB).comp (finEta_measurable.comp (measurable_pi_apply n))
  have htsum : Measurable (fun ω : ℕ → FinModel S ↦ ∑' n : ℕ, finEta (ω n) B) :=
    Measurable.tsum (L := SummationFilter.unconditional ℕ) hterm
  have hfun : (fun ω : ℕ → FinModel S ↦ sigmaEta ω B) =
      fun ω ↦ ∑' n : ℕ, finEta (ω n) B := by
    funext ω
    exact Measure.sum_apply (fun n ↦ finEta (ω n)) hB
  rw [hfun]
  exact htsum
private noncomputable def poissonPM (r : ℝ≥0) : ProbabilityMeasure ℝ≥0∞ :=
  ⟨(poissonMeasure r).map (fun n : ℕ ↦ (n : ℝ≥0∞)), inferInstance⟩
private theorem tendsto_poissonMeasure_probabilityMeasure {α : Type*} {l : Filter α}
    {r : α → ℝ≥0} {r₀ : ℝ≥0} (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (fun a ↦ poissonPM (r a)) l (𝓝 (poissonPM r₀)) := by
  rw [ENNReal.tendsto_probabilityMeasure_iff_expNeg_pow]
  intro k
  have hIntegral (c : ℝ≥0) :
      ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k ∂(poissonPM c : Measure ℝ≥0∞) =
        Real.exp ((c : ℝ) * (Real.exp (-(k : ℝ)) - 1)) := by
    change ∫ x : ℝ≥0∞, ENNReal.expNeg x ^ k
      ∂((poissonMeasure c).map (fun n : ℕ ↦ (n : ℝ≥0∞))) = _
    rw [integral_map (f := fun x : ℝ≥0∞ ↦ x.expNeg ^ k)
      (measurable_from_nat (f := fun n : ℕ ↦ (n : ℝ≥0∞))).aemeasurable
      ((ENNReal.expNegBCF.continuous.pow k).aestronglyMeasurable)]
    exact integral_expNeg_pow_poissonMeasure c k
  simp_rw [hIntegral]
  have hrR : Tendsto (fun a ↦ ((r a : ℝ≥0) : ℝ)) l (𝓝 ((r₀ : ℝ≥0) : ℝ)) :=
    NNReal.tendsto_coe.2 hr
  have hlim : Tendsto (fun a ↦ ((r a : ℝ≥0) : ℝ) * (Real.exp (-(k : ℝ)) - 1)) l
      (𝓝 (((r₀ : ℝ≥0) : ℝ) * (Real.exp (-(k : ℝ)) - 1))) :=
    hrR.mul tendsto_const_nhds
  exact (Real.continuous_exp.tendsto _).comp hlim
private noncomputable def sigmaPartP (ν : Measure S) [SigmaFinite ν] (m : ℕ) : Measure (FinModel S) :=
  finP (ν.restrict (part ν m))
private local instance sigmaPartP_isProbabilityMeasure (ν : Measure S) [SigmaFinite ν] (m : ℕ) :
    IsProbabilityMeasure (sigmaPartP ν m) := isProbabilityMeasure_finP _
private local instance sigmaP_isProbabilityMeasure (ν : Measure S) [SigmaFinite ν] :
    IsProbabilityMeasure (sigmaP ν) := by
  unfold sigmaP
  infer_instance
private noncomputable def partRate (ν : Measure S) [SigmaFinite ν] (m : ℕ) (B : Set S) : ℝ≥0 :=
  ((ν.restrict (part ν m)) B).toNNReal
private theorem tendsto_sum_partRate (ν : Measure S) [SigmaFinite ν] {B : Set S} (hB : MeasurableSet B)
    (hfin : ν B ≠ ∞) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, partRate ν m B) atTop (𝓝 ((ν B).toNNReal)) := by
  have hsum_enn : (∑' m : ℕ, (ν.restrict (part ν m)) B) = ν B := by
    rw [← Measure.sum_apply _ hB, sum_restrict_part]
  have hterm_ne_top : ∀ m : ℕ, (ν.restrict (part ν m)) B ≠ ∞ := by
    intro m
    rw [Measure.restrict_apply hB]
    exact ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt (measure_part_lt_top ν m))
  have hsum_nn : (∑' m : ℕ, partRate ν m B) = (ν B).toNNReal := by
    simp only [partRate]
    rw [← ENNReal.tsum_toNNReal_eq hterm_ne_top, hsum_enn]
  have hsummable : Summable (fun m : ℕ ↦ partRate ν m B) := by
    refine ENNReal.summable_toNNReal_of_tsum_ne_top ?_
    rw [hsum_enn]
    exact hfin
  have ht := hsummable.hasSum.tendsto_sum_nat
  rwa [hsum_nn] at ht
private noncomputable abbrev partVec {S : Type*} {k : ℕ} (B : Fin k → Set S) (m : ℕ)
    (ω : ℕ → FinModel S) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) (ω m) : ℝ))
private noncomputable abbrev partSumVec {S : Type*} {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) : EuclideanSpace ℝ (Fin k) :=
  ∑ m ∈ Finset.range N, partVec B m ω
private noncomputable abbrev partCount {S : Type*} {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) : Fin k → ℕ :=
  fun i ↦ ∑ m ∈ Finset.range N, finCount (B i) (ω m)
private theorem toLp_partCount {S : Type*} {k : ℕ} (B : Fin k → Set S) (N : ℕ)
    (ω : ℕ → FinModel S) :
    WithLp.toLp 2 (fun i : Fin k ↦ (partCount B N ω i : ℝ)) = partSumVec B N ω := by
  ext i
  simp [partSumVec, partCount, partVec]
private theorem measurable_partVec {S : Type*} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (m : ℕ) :
    Measurable (partVec B m) := by
  refine (measurable_toLp_real k).comp ?_
  refine measurable_pi_iff.2 fun i ↦ ?_
  exact measurable_from_nat.comp ((measurable_finCount (hB i)).comp (measurable_pi_apply m))
private theorem measurable_partSumVec {S : Type*} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (N : ℕ) :
    Measurable (partSumVec B N) := by
  have hsum : Measurable (fun ω : ℕ → FinModel S ↦
      ∑ m ∈ Finset.range N, partVec B m ω) :=
    Finset.measurable_sum (Finset.range N) fun m _ ↦ measurable_partVec B hB m
  exact hsum
private theorem measurable_partCount {S : Type*} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) (N : ℕ) :
    Measurable (partCount B N) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
  exact (measurable_finCount (hB i)).comp (measurable_pi_apply m)
private theorem charFun_partVec (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (m : ℕ)
    (t : EuclideanSpace ℝ (Fin k)) :
    charFun ((sigmaP ν).map (partVec B m)) t =
      cexp (∑ i : Fin k, (partRate ν m (B i) : ℂ) * (cexp (t i * I) - 1)) := by
  classical
  let v : FinModel S → EuclideanSpace ℝ (Fin k) :=
    fun o ↦ WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) o : ℝ))
  have hv_meas : Measurable v := by
    refine (measurable_toLp_real k).comp ?_
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  have hmap_eval : (sigmaP ν).map (Function.eval m) = sigmaPartP ν m :=
    Measure.infinitePi_map_eval (fun m ↦ sigmaPartP ν m) m
  have hfun : partVec B m = v ∘ Function.eval m := rfl
  rw [hfun, ← Measure.map_map hv_meas (measurable_pi_apply m), hmap_eval]
  have hv_eq : v = (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) ∘
      (fun o : FinModel S ↦ fun i : Fin k ↦ (finCount (B i) o : ℝ)) := rfl
  have hcvec_meas : Measurable (fun o : FinModel S ↦
      fun i : Fin k ↦ (finCount (B i) o : ℝ)) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  change charFun ((finP (ν.restrict (part ν m))).map v) t = _
  rw [hv_eq, ← Measure.map_map (measurable_toLp_real k) hcvec_meas]
  rw [charFun_fin_countVec (ν.restrict (part ν m)) k B hB hdisj t]
  congr 1
private theorem iIndepFun_partVec (ν : Measure S) [SigmaFinite ν] {k : ℕ} (B : Fin k → Set S)
    (hB : ∀ i, MeasurableSet (B i)) :
    iIndepFun (partVec B) (sigmaP ν) := by
  classical
  let v : FinModel S → EuclideanSpace ℝ (Fin k) :=
    fun o ↦ WithLp.toLp 2 (fun i : Fin k ↦ (finCount (B i) o : ℝ))
  have hv_meas : Measurable v := by
    refine (measurable_toLp_real k).comp ?_
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact measurable_from_nat.comp (measurable_finCount (hB i))
  have hbase : iIndepFun (fun (m : ℕ) (ω : ℕ → FinModel S) ↦ v (ω m))
      (Measure.infinitePi (fun m : ℕ ↦ sigmaPartP ν m)) :=
    iIndepFun_infinitePi (P := fun m : ℕ ↦ sigmaPartP ν m) (X := fun _ : ℕ ↦ v)
      (fun _ ↦ hv_meas)
  simpa [partVec, v, sigmaP, sigmaPartP] using hbase
private theorem hasLaw_sigmaPartial_joint (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B)) (N : ℕ) :
    HasLaw (fun ω : ℕ → FinModel S ↦ fun i : Fin k ↦
        ∑ m ∈ Finset.range N, finEta (ω m) (B i))
      (Measure.pi (fun i : Fin k ↦
        (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map
          (fun n : ℕ ↦ (n : ℝ≥0∞)))) (sigmaP ν) := by
  classical
  let μR : Fin k → Measure ℝ := fun i ↦
    (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map (fun n : ℕ ↦ (n : ℝ))
  let μNat : Fin k → Measure ℕ := fun i ↦
    poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))
  let μEnn : Fin k → Measure ℝ≥0∞ := fun i ↦
    (poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  let toR : (Fin k → ℕ) → (Fin k → ℝ) := fun v i ↦ (v i : ℝ)
  let toEnn : (Fin k → ℕ) → (Fin k → ℝ≥0∞) := fun v i ↦ (v i : ℝ≥0∞)
  have htoR_meas : Measurable toR := measurable_natCast_pi_real k
  have htoEnn_meas : Measurable toEnn := measurable_natCast_pi_ennreal k
  have hpart_meas : Measurable (partCount B N) := measurable_partCount B hB N
  have hsum_meas : Measurable (partSumVec B N) := measurable_partSumVec B hB N
  have hEuclid : (sigmaP ν).map (partSumVec B N) =
      (Measure.pi μR).map (WithLp.toLp 2) := by
    apply Measure.ext_of_charFun
    funext t
    have hL : charFun ((sigmaP ν).map (partSumVec B N)) t =
        cexp (∑ i : Fin k, ((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
          (cexp (t i * I) - 1)) := by
      have hind : iIndepFun (((Finset.range N).restrict (partVec B))) (sigmaP ν) :=
        (iIndepFun_partVec ν B hB).restrict (Finset.range N)
      have hXmeas : ∀ m ∈ Finset.range N, AEMeasurable (partVec B m) (sigmaP ν) :=
        fun m _ ↦ (measurable_partVec B hB m).aemeasurable
      have hsum_fun : partSumVec B N = fun ω ↦ ∑ m ∈ Finset.range N, partVec B m ω := rfl
      rw [hsum_fun, iIndepFun.charFun_map_fun_finsetSum_eq_prod hXmeas hind]
      rw [Finset.prod_apply]
      rw [Finset.prod_congr rfl fun m _ ↦ charFun_partVec ν k B hB hdisj m t]
      rw [← Complex.exp_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      push_cast
      rfl
    have hR : charFun ((Measure.pi μR).map (WithLp.toLp 2)) t =
        cexp (∑ i : Fin k, ((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
          (cexp (t i * I) - 1)) := by
      rw [charFun_pi]
      have hprod : (∏ i : Fin k, charFun (μR i) (t i)) =
          ∏ i : Fin k, cexp (((∑ m ∈ Finset.range N, partRate ν m (B i) : ℝ≥0) : ℂ) *
            (cexp (t i * I) - 1)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change charFun ((poissonMeasure (∑ m ∈ Finset.range N, partRate ν m (B i))).map
          (fun n : ℕ ↦ (n : ℝ))) (t i) = _
        exact charFun_map_cast_poissonMeasure _ (t i)
      rw [hprod, ← Complex.exp_sum]
    rw [hL, hR]
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ)) :=
    measurable_ofLp_real k
  have hlawR : (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) = Measure.pi μR := by
    have h1 : ((sigmaP ν).map (partSumVec B N)).map WithLp.ofLp =
        (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) := by
      rw [Measure.map_map hofLp_meas hsum_meas]
      congr 1
      funext ω
      rw [Function.comp_apply, ← toLp_partCount B N ω]
    have h2 : ((Measure.pi μR).map (WithLp.toLp 2)).map WithLp.ofLp = Measure.pi μR := by
      rw [Measure.map_map hofLp_meas (measurable_toLp_real k)]
      have hid : WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) = id := rfl
      rw [hid, Measure.map_id]
    calc
      (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ))
          = ((sigmaP ν).map (partSumVec B N)).map WithLp.ofLp := h1.symm
      _ = (((Measure.pi μR).map (WithLp.toLp 2)).map WithLp.ofLp) := by rw [hEuclid]
      _ = Measure.pi μR := h2
  have hlawNat : (sigmaP ν).map (partCount B N) = Measure.pi μNat := by
    apply measure_map_injective_of_injective (f := toR)
      (injective_natCast_pi_real k) htoR_meas
    have hL : ((sigmaP ν).map (partCount B N)).map toR =
        (sigmaP ν).map (fun ω i ↦ (partCount B N ω i : ℝ)) := by
      rw [Measure.map_map htoR_meas hpart_meas]
      rfl
    have hR : (Measure.pi μNat).map toR = Measure.pi μR := by
      simpa [μNat, μR, toR] using
        (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ))
          (by intro i; exact measurable_from_nat.aemeasurable))
    rw [hL, hR]
    exact hlawR
  have hlawEnn : (sigmaP ν).map (toEnn ∘ partCount B N) = Measure.pi μEnn := by
    have hmap : (Measure.pi μNat).map toEnn = Measure.pi μEnn := by
      simpa [μNat, μEnn, toEnn] using
        (Measure.pi_map_pi (f := fun (_ : Fin k) ↦ (Nat.cast : ℕ → ℝ≥0∞))
          (by intro i; exact measurable_from_nat.aemeasurable))
    calc
      (sigmaP ν).map (toEnn ∘ partCount B N)
          = ((sigmaP ν).map (partCount B N)).map toEnn := by
            rw [Measure.map_map htoEnn_meas hpart_meas]
      _ = (Measure.pi μNat).map toEnn := by rw [hlawNat]
      _ = Measure.pi μEnn := hmap
  have hfun : (fun ω : ℕ → FinModel S ↦ fun i : Fin k ↦
      ∑ m ∈ Finset.range N, finEta (ω m) (B i)) = toEnn ∘ partCount B N := by
    funext ω i
    simp only [Function.comp_apply, toEnn, partCount]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [finEta_apply (hB i)]
  refine ⟨?_, ?_⟩
  · refine (measurable_pi_iff.2 fun i ↦ ?_).aemeasurable
    refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp (finEta_measurable.comp (measurable_pi_apply m))
  · rw [hfun]
    exact hlawEnn
private noncomputable abbrev sigmaPartialFun {S : Type*} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (N : ℕ) (ω : ℕ → FinModel S) : Fin k → ℝ≥0∞ :=
  fun i ↦ ∑ m ∈ Finset.range N, finEta (ω m) (B i)
private noncomputable abbrev sigmaLimitFun {S : Type*} [MeasurableSpace S] {k : ℕ} (B : Fin k → Set S)
    (ω : ℕ → FinModel S) : Fin k → ℝ≥0∞ :=
  fun i ↦ sigmaEta ω (B i)
private noncomputable def sigmaRatePM {k : ℕ} (r : Fin k → ℝ≥0) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ProbabilityMeasure.pi (fun i : Fin k ↦ poissonPM (r i))
private noncomputable def sigmaPartialPM {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {k : ℕ} (B : Fin k → Set S) (N : ℕ) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ⟨(sigmaP ν).map (sigmaPartialFun B N), inferInstance⟩
private noncomputable def sigmaLimitPM {S : Type*} [MeasurableSpace S] (ν : Measure S) [SigmaFinite ν]
    {k : ℕ} (B : Fin k → Set S) : ProbabilityMeasure (Fin k → ℝ≥0∞) :=
  ⟨(sigmaP ν).map (sigmaLimitFun B), inferInstance⟩
private theorem hasLaw_sigma_joint (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hfin : ∀ i, ν (B i) ≠ ∞) :
    HasLaw (sigmaLimitFun B)
      (Measure.pi (fun i : Fin k ↦
        (poissonMeasure ((ν (B i)).toNNReal)).map (fun n : ℕ ↦ (n : ℝ≥0∞)))) (sigmaP ν) := by
  classical
  have hlawPartial : ∀ N : ℕ, (sigmaP ν).map (sigmaPartialFun B N) =
      (sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i)) :
        Measure (Fin k → ℝ≥0∞)) := by
    intro N
    change (sigmaP ν).map (sigmaPartialFun B N) =
      Measure.pi (fun i : Fin k ↦
        (poissonPM (∑ m ∈ Finset.range N, partRate ν m (B i)) : Measure ℝ≥0∞))
    simpa [sigmaPartialFun, poissonPM] using
      (hasLaw_sigmaPartial_joint ν k B hB hdisj N).map_eq
  have hmu_tendsto : Tendsto (fun N : ℕ ↦
      sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i))) atTop
      (𝓝 (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal))) := by
    have hcoord : Tendsto (fun N : ℕ ↦ fun i : Fin k ↦
        poissonPM (∑ m ∈ Finset.range N, partRate ν m (B i))) atTop
        (𝓝 (fun i : Fin k ↦ poissonPM ((ν (B i)).toNNReal))) :=
      tendsto_pi_nhds.2 fun i ↦
        tendsto_poissonMeasure_probabilityMeasure (tendsto_sum_partRate ν (hB i) (hfin i))
    have hcomp := (ProbabilityMeasure.continuous_pi.tendsto
      (fun i : Fin k ↦ poissonPM ((ν (B i)).toNNReal))).comp hcoord
    simpa [sigmaRatePM, Function.comp_def] using hcomp
  have hpartial_meas : ∀ N : ℕ, Measurable (sigmaPartialFun B N) := by
    intro N
    refine measurable_pi_iff.2 fun i ↦ ?_
    refine Finset.measurable_sum (Finset.range N) fun m _ ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp (finEta_measurable.comp (measurable_pi_apply m))
  have hlimit_meas : Measurable (sigmaLimitFun B) := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    exact (Measure.measurable_coe (hB i)).comp sigmaEta_measurable
  have hcoord_lim : ∀ (ω : ℕ → FinModel S) (i : Fin k),
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, finEta (ω m) (B i)) atTop
        (𝓝 (sigmaEta ω (B i))) := by
    intro ω i
    have hsum : sigmaEta ω (B i) = ∑' m : ℕ, finEta (ω m) (B i) := by
      rw [sigmaEta, Measure.sum_apply _ (hB i)]
    rw [hsum]
    exact ENNReal.tendsto_nat_tsum (fun m : ℕ ↦ finEta (ω m) (B i))
  have hTID : TendstoInDistribution (fun N : ℕ ↦ sigmaPartialFun B N) atTop
      (sigmaLimitFun B) (fun _ : ℕ ↦ sigmaP ν) (sigmaP ν) :=
    tendstoInDistribution_of_ae_tendsto
      (fun N ↦ (hpartial_meas N).aemeasurable) hlimit_meas.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ tendsto_pi_nhds.2 fun i ↦ hcoord_lim ω i)
  have hmap_tendsto : Tendsto (fun N : ℕ ↦ sigmaPartialPM ν B N) atTop
      (𝓝 (sigmaLimitPM ν B)) := by
    simpa [sigmaPartialPM, sigmaLimitPM] using hTID.tendsto
  have hN_eq : ∀ N : ℕ,
      sigmaPartialPM ν B N =
        sigmaRatePM (fun i : Fin k ↦ ∑ m ∈ Finset.range N, partRate ν m (B i)) := by
    intro N
    apply ProbabilityMeasure.toMeasure_injective
    simpa [sigmaPartialPM] using hlawPartial N
  have hmu_tendsto' : Tendsto (fun N : ℕ ↦ sigmaPartialPM ν B N) atTop
      (𝓝 (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal))) := by
    refine hmu_tendsto.congr' ?_
    exact Filter.Eventually.of_forall fun N ↦ (hN_eq N).symm
  have hlim_eq : sigmaLimitPM ν B =
      sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal) :=
    tendsto_nhds_unique hmap_tendsto hmu_tendsto'
  have hmap_eq : (sigmaP ν).map (sigmaLimitFun B) =
      Measure.pi (fun i : Fin k ↦
        (poissonMeasure ((ν (B i)).toNNReal)).map (fun n : ℕ ↦ (n : ℝ≥0∞))) := by
    have h := congrArg (fun μ : ProbabilityMeasure (Fin k → ℝ≥0∞) ↦
      (μ : Measure (Fin k → ℝ≥0∞))) hlim_eq
    change (sigmaP ν).map (sigmaLimitFun B) =
      (sigmaRatePM (fun i : Fin k ↦ (ν (B i)).toNNReal) : Measure (Fin k → ℝ≥0∞)) at h
    rw [h]
    change _ = Measure.pi (fun i : Fin k ↦ (poissonPM ((ν (B i)).toNNReal) : Measure ℝ≥0∞))
    rfl
  refine ⟨hlimit_meas.aemeasurable, ?_⟩
  exact hmap_eq
private theorem hasLaw_sigma_apply (ν : Measure S) [SigmaFinite ν] {B : Set S} (hB : MeasurableSet B)
    (hfin : ν B ≠ ∞) :
    HasLaw (fun ω : ℕ → FinModel S ↦ sigmaEta ω B)
      ((poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))) (sigmaP ν) := by
  classical
  let μ0 : Measure ℝ≥0∞ := (poissonMeasure (ν B).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞))
  have hdisj : Pairwise (Function.onFun Disjoint (fun _ : Fin 1 ↦ B)) := by
    intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  have hjoint := hasLaw_sigma_joint ν 1 (fun _ : Fin 1 ↦ B) (fun _ ↦ hB) hdisj (fun _ ↦ hfin)
  have hEval : HasLaw (Function.eval (0 : Fin 1)) μ0 (Measure.pi (fun _ : Fin 1 ↦ μ0)) := by
    refine ⟨(measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).measurable.aemeasurable, ?_⟩
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ μ0) (0 : Fin 1)).map_eq
  have hcomp := hEval.comp hjoint
  simpa [Function.comp_def, sigmaLimitFun, μ0] using hcomp
private theorem iIndepFun_sigma_apply (ν : Measure S) [SigmaFinite ν] (k : ℕ)
    (B : Fin k → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hfin : ∀ i, ν (B i) ≠ ∞) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    iIndepFun (fun (i : Fin k) (ω : ℕ → FinModel S) ↦ sigmaEta ω (B i)) (sigmaP ν) := by
  have hjoint := hasLaw_sigma_joint ν k B hB hdisj hfin
  have hmeas : ∀ i : Fin k, AEMeasurable (fun ω : ℕ → FinModel S ↦ sigmaEta ω (B i)) (sigmaP ν) :=
    fun i ↦ ((Measure.measurable_coe (hB i)).comp sigmaEta_measurable).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
  have hmarg : ∀ i : Fin k, (sigmaP ν).map (fun ω : ℕ → FinModel S ↦ sigmaEta ω (B i)) =
      (poissonMeasure (ν (B i)).toNNReal).map (fun n : ℕ ↦ (n : ℝ≥0∞)) := fun i ↦
    (hasLaw_sigma_apply ν (hB i) (hfin i)).map_eq
  simp_rw [hmarg]
  exact hjoint.map_eq
end FiniteSigmaConstruction
section PoissonKernel
variable {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
omit [Bornology S] [LocalizedSpace S] in
private theorem isPoissonProcess_id_of_isPoissonProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) :
    IsPoissonProcess (fun m : Measure S => m) μ (P.map ξ) := by
  refine ⟨measurable_id, hξ.sigmaFinite, ?_, ?_⟩
  · intro B hB hfin
    refine ⟨(Measure.measurable_coe hB).aemeasurable, ?_⟩
    rw [Measure.map_map (Measure.measurable_coe hB) hξ.measurable]
    exact (hξ.hasLaw_apply B hB hfin).map_eq
  · intro n B hB hfin hdisj
    have hmeas : ∀ i : Fin n, AEMeasurable (fun m : Measure S => m (B i)) (P.map ξ) :=
      fun i => (Measure.measurable_coe (hB i)).comp measurable_id |>.aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hmeas]
    have hmap_left : (P.map ξ).map (fun m : Measure S => fun i : Fin n => m (B i)) =
        P.map (fun ω => fun i : Fin n => ξ ω (B i)) := by
      rw [Measure.map_map]
      · rfl
      · exact measurable_pi_iff.2 fun i => (Measure.measurable_coe (hB i))
      · exact hξ.measurable
    have hmap_right : ∀ i : Fin n,
        (P.map ξ).map (fun m : Measure S => m (B i)) =
          P.map (fun ω => ξ ω (B i)) := fun i => by
      rw [Measure.map_map (Measure.measurable_coe (hB i)) hξ.measurable]
      rfl
    rw [hmap_left]
    simp_rw [hmap_right]
    exact (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((Measure.measurable_coe (hB i)).comp hξ.measurable).aemeasurable)).1
      (hξ.iIndepFun_apply n B hB hfin hdisj)

attribute [local instance] sigmaP_isProbabilityMeasure

/-- The law of the Poisson process with σ-finite intensity `ν` constructed above. -/
private noncomputable def poissonProcessLaw (ν : Measure S) [SigmaFinite ν] : Measure (Measure S) :=
  (sigmaP ν).map sigmaEta
private local instance isProbabilityMeasure_poissonProcessLaw (ν : Measure S) [SigmaFinite ν] :
    IsProbabilityMeasure (poissonProcessLaw ν) := by
  unfold poissonProcessLaw
  exact (Measure.isProbabilityMeasure_map_iff sigmaEta_measurable.aemeasurable).2
    (inferInstance : IsProbabilityMeasure (sigmaP ν))
omit [Bornology S] [LocalizedSpace S] in
private theorem isPoissonProcess_poissonProcessLaw (ν : Measure S) [SigmaFinite ν] :
    IsPoissonProcess (fun m : Measure S => m) ν (poissonProcessLaw ν) := by
  have h : IsPoissonProcess sigmaEta ν (sigmaP ν) :=
    ⟨sigmaEta_measurable, inferInstance,
      fun B hB hfin => hasLaw_sigma_apply ν hB hfin,
      fun k B hB hfin hdisj => iIndepFun_sigma_apply ν k B hB hfin hdisj⟩
  exact isPoissonProcess_id_of_isPoissonProcess h
private lemma map_natCast_poissonMeasure_singleton (r : ℝ≥0) (l : ℕ) :
    ((poissonMeasure r).map (fun n : ℕ => (n : ℝ≥0∞))) {(l : ℝ≥0∞)} = poissonMeasure r {l} := by
  rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _)]
  congr 1
  ext n
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' := congrArg ENNReal.toReal h
    simpa using h'
  · rintro rfl; rfl
private lemma continuous_poissonMeasure_singleton (l : ℕ) :
    Continuous (fun r : ℝ≥0 => poissonMeasure r {l}) := by
  have hfun : (fun r : ℝ≥0 => poissonMeasure r {l}) =
      fun r : ℝ≥0 => ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ l / (Nat.factorial l : ℝ)) := by
    funext r
    exact poissonMeasure_singleton r l
  rw [hfun]
  exact ENNReal.continuous_ofReal.comp (by fun_prop)
private lemma natCast_le_ennreal_iff (N : ℕ) (a : ℝ≥0∞) :
    (N : ℝ≥0∞) ≤ a ↔ a = ⊤ ∨ N ≤ ⌊a.toReal⌋₊ := by
  by_cases ha : a = ⊤
  · simp [ha]
  · rw [or_iff_right ha]
    have hle : (N : ℝ≥0∞) ≤ a ↔ (N : ℝ) ≤ a.toReal := by
      conv_lhs => rw [← ENNReal.ofReal_toReal ha]
      rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [hle]
    exact (Nat.le_floor_iff ENNReal.toReal_nonneg).symm
private noncomputable def pkerU (n : ℕ) (B : Fin n → Set S) : Set S := ⋃ i, B i
private noncomputable def pkerAtom (n : ℕ) (B : Fin n → Set S) (σ : Fin n → Bool) : Set S :=
  pkerU n B ∩ ⋂ i, (if σ i then B i else pkerU n B \ B i)
omit [Bornology S] [LocalizedSpace S] in
private lemma pkerU_measurable {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet (pkerU n B) :=
  MeasurableSet.iUnion fun i => hB i
omit [MeasurableSpace S] [LocalizedSpace S] in
private lemma pkerU_bounded {n : ℕ} {B : Fin n → Set S} (hBd : ∀ i, Bornology.IsBounded (B i)) :
    Bornology.IsBounded (pkerU n B) := by
  rw [pkerU, Bornology.isBounded_iUnion]
  exact hBd
omit [Bornology S] [LocalizedSpace S] in
private lemma pkerAtom_measurable {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, MeasurableSet (B i))
    (σ : Fin n → Bool) : MeasurableSet (pkerAtom n B σ) := by
  classical
  refine (pkerU_measurable hB).inter (MeasurableSet.iInter fun i => ?_)
  by_cases h : σ i = true
  · rw [ite_eq_left h]; exact hB i
  · rw [ite_eq_right h]; exact (pkerU_measurable hB).diff (hB i)
omit [MeasurableSpace S] [LocalizedSpace S] in
private lemma pkerAtom_bounded {n : ℕ} {B : Fin n → Set S} (hBd : ∀ i, Bornology.IsBounded (B i))
    (σ : Fin n → Bool) : Bornology.IsBounded (pkerAtom n B σ) :=
  (pkerU_bounded hBd).subset Set.inter_subset_left
omit [MeasurableSpace S] [Bornology S] [LocalizedSpace S] in
private lemma pkerAtom_disjoint {n : ℕ} (B : Fin n → Set S) :
    Pairwise (Function.onFun Disjoint (pkerAtom n B)) := by
  classical
  intro σ τ hne
  change Disjoint (pkerAtom n B σ) (pkerAtom n B τ)
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  funext i
  have hxi : x ∈ B i ∧ σ i = true ∨ x ∈ pkerU n B \ B i ∧ σ i = false := by
    have h := Set.mem_iInter.1 hx.2 i
    by_cases hσ : σ i <;> simp [hσ] at h ⊢ <;> tauto
  have hxi' : x ∈ B i ∧ τ i = true ∨ x ∈ pkerU n B \ B i ∧ τ i = false := by
    have h := Set.mem_iInter.1 hx'.2 i
    by_cases hτ : τ i <;> simp [hτ] at h ⊢ <;> tauto
  rcases hxi with ⟨hxB, hσ⟩ | ⟨hxnot, hσ⟩ <;> rcases hxi' with ⟨hxB', hτ⟩ | ⟨⟨_, hxnot'⟩, hτ⟩
  · exact hσ.trans hτ.symm
  · exfalso; exact hxnot' hxB
  · exfalso; exact hxnot.2 hxB'
  · exact hσ.trans hτ.symm
omit [MeasurableSpace S] [Bornology S] [LocalizedSpace S] in
private lemma pkerAtom_cover_B {n : ℕ} (B : Fin n → Set S) (i : Fin n) :
    (⋃ σ : Fin n → Bool, if σ i then pkerAtom n B σ else ∅) = B i := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨σ, hx⟩
    by_cases h : σ i = true
    · rw [ite_eq_left h] at hx
      have hmem := Set.mem_iInter.1 hx.2 i
      rwa [ite_eq_left h] at hmem
    · rw [ite_eq_right h] at hx
      exact hx.elim
  · intro hx
    have hU : x ∈ pkerU n B := Set.mem_iUnion.2 ⟨i, hx⟩
    refine ⟨fun j => decide (x ∈ B j), ?_⟩
    have hσ : (fun j => decide (x ∈ B j)) i = true := by simp [hx]
    rw [ite_eq_left hσ]
    refine ⟨hU, Set.mem_iInter.2 fun j => ?_⟩
    by_cases hj : x ∈ B j
    · simp [hj]
    · simp [hj, show x ∈ pkerU n B \ B j from ⟨hU, hj⟩]
omit [Bornology S] [LocalizedSpace S] in
private lemma measure_B_eq_sum_atom {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, MeasurableSet (B i))
    (μ : Measure S) (i : Fin n) :
    μ (B i) = ∑ σ : Fin n → Bool, if σ i then μ (pkerAtom n B σ) else 0 := by
  classical
  rw [← pkerAtom_cover_B B i]
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun σ : Fin n → Bool => if σ i then pkerAtom n B σ else ∅)) := by
    intro σ τ hne
    change Disjoint _ _
    by_cases hσ : σ i = true
    · by_cases hτ : τ i = true
      · simp only [hσ, hτ, ↓reduceIte]
        exact pkerAtom_disjoint B hne
      · simp [hσ, hτ]
    · simp [hσ]
  have hmeas : ∀ σ : Fin n → Bool, MeasurableSet (if σ i then pkerAtom n B σ else ∅) := by
    intro σ; by_cases h : σ i <;> simp [h, pkerAtom_measurable hB]
  rw [measure_iUnion hdisj hmeas, tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : σ i <;> simp [h]
private noncomputable def pkerPred (n : ℕ) (a : Fin n → ℝ≥0∞)
    (l : (Fin n → Bool) → ℕ) : Prop :=
  ∀ i, a i = ⊤ ∨ (∑ σ : Fin n → Bool, if σ i = true then l σ else 0) ≤ ⌊(a i).toReal⌋₊
private noncomputable def pkerPlus (n : ℕ) (B : Fin n → Set S) (a : Fin n → ℝ≥0∞)
    (μ : Measure S) : ℝ≥0∞ := by
  classical
  exact ∑' l : (Fin n → Bool) → ℕ,
    if pkerPred n a l then
      ∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ}
    else 0
omit [Bornology S] [LocalizedSpace S] in
private lemma measurable_pkerPlus {n : ℕ} {B : Fin n → Set S}
    (hB : ∀ i, MeasurableSet (B i)) (a : Fin n → ℝ≥0∞) :
    Measurable (pkerPlus n B a) := by
  classical
  have hprod : ∀ l : (Fin n → Bool) → ℕ, Measurable (fun μ : Measure S =>
      ∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ}) := by
    intro l
    refine Finset.measurable_prod _ fun σ _ => ?_
    exact (continuous_poissonMeasure_singleton (l σ)).measurable.comp
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (pkerAtom_measurable hB σ)))
  have hterm : ∀ l : (Fin n → Bool) → ℕ, Measurable (fun μ : Measure S =>
      if pkerPred n a l then
        (∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ})
      else 0) := by
    intro l
    by_cases h : pkerPred n a l
    · simp only [h, ↓reduceIte]; exact hprod l
    · simp only [h, ↓reduceIte]; exact measurable_const
  unfold pkerPlus
  exact Measurable.tsum (L := SummationFilter.unconditional _) hterm
omit [Bornology S] [LocalizedSpace S] in
private lemma iIndepFun_of_isPoissonProcess_fintype {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) {ι : Type*} [Fintype ι]
    (A : ι → Set S) (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, μ (A i) ≠ ∞)
    (hdisj : Pairwise (Function.onFun Disjoint A)) :
    iIndepFun (fun i ω => ξ ω (A i)) P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hind := hξ.iIndepFun_apply (Fintype.card ι) (fun j => A (e.symm j))
    (fun j => hA _) (fun j => hfin _) (fun j k hjk =>
      hdisj (fun h => hjk (e.symm.injective h)))
  exact iIndepFun.of_precomp (f := fun i ω => ξ ω (A i)) e.symm.surjective (by
    simpa [Function.comp_def] using hind)
omit [LocalizedSpace S] in
private lemma measure_inter_atom_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) [μ.IsBoundedlyFinite]
    {n : ℕ} {B : Fin n → Set S} (hB : ∀ i, MeasurableSet (B i))
    (hBd : ∀ i, Bornology.IsBounded (B i)) (l : (Fin n → Bool) → ℕ) :
    P (⋂ σ : Fin n → Bool, {ω | ξ ω (pkerAtom n B σ) = (l σ : ℝ≥0∞)}) =
      ∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ} := by
  classical
  have hmeasAtom : ∀ σ, MeasurableSet (pkerAtom n B σ) := fun σ => pkerAtom_measurable hB σ
  have hboundedAtom : ∀ σ, Bornology.IsBounded (pkerAtom n B σ) := fun σ => pkerAtom_bounded hBd σ
  have hfin : ∀ σ, μ (pkerAtom n B σ) ≠ ∞ := fun σ =>
    ne_of_lt (‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded (hboundedAtom σ))
  have hind := iIndepFun_of_isPoissonProcess_fintype hξ (pkerAtom n B) hmeasAtom hfin
    (pkerAtom_disjoint B)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind
  have hset_eq : (⋂ σ : Fin n → Bool, {ω | ξ ω (pkerAtom n B σ) = (l σ : ℝ≥0∞)}) =
      ⋂ σ ∈ (Finset.univ : Finset (Fin n → Bool)),
        (fun ω => ξ ω (pkerAtom n B σ)) ⁻¹' {(l σ : ℝ≥0∞)} := by
    ext ω; simp
  rw [hset_eq]
  rw [hind Finset.univ (sets := fun σ => {(l σ : ℝ≥0∞)})
    (fun σ _ => measurableSet_singleton _)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  have hlaw := hξ.hasLaw_apply (pkerAtom n B σ) (hmeasAtom σ) (hfin σ)
  have hfmeas : Measurable (fun ω => ξ ω (pkerAtom n B σ)) :=
    (Measure.measurable_coe (hmeasAtom σ)).comp hξ.measurable
  rw [← Measure.map_apply hfmeas (measurableSet_singleton _), hlaw.map_eq,
    map_natCast_poissonMeasure_singleton]
private noncomputable def poissonProcessLawOfBoundedlyFinite (μ : Measure S)
    (h : μ.IsBoundedlyFinite) : Measure (Measure S) := by
  have : μ.IsBoundedlyFinite := h
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  exact poissonProcessLaw μ
private noncomputable def candidateFun (μ : Measure S) : Measure (Measure S) := by
  classical
  exact if h : μ.IsBoundedlyFinite then poissonProcessLawOfBoundedlyFinite μ h
    else Measure.dirac 0
private lemma isProbabilityMeasure_candidateFun (μ : Measure S) :
    IsProbabilityMeasure (candidateFun μ) := by
  classical
  unfold candidateFun
  by_cases h : μ.IsBoundedlyFinite
  · rw [dite_eq_left h]
    unfold poissonProcessLawOfBoundedlyFinite
    infer_instance
  · rw [dite_eq_right h]
    infer_instance
private lemma isPoissonProcess_candidateFun (μ : Measure S) (hμ : μ.IsBoundedlyFinite) :
    IsPoissonProcess (fun m : Measure S => m) μ (candidateFun μ) := by
  classical
  unfold candidateFun
  rw [dite_eq_left hμ]
  have : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  unfold poissonProcessLawOfBoundedlyFinite
  exact isPoissonProcess_poissonProcessLaw μ
private lemma candidateFun_apply_cyl {n : ℕ} {B : Fin n → Set S}
    (hB : ∀ i, MeasurableSet (B i)) (hBd : ∀ i, Bornology.IsBounded (B i))
    (a : Fin n → ℝ≥0∞) {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    candidateFun μ (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) =
      pkerPlus n B a μ := by
  classical
  have : IsProbabilityMeasure (candidateFun μ) := isProbabilityMeasure_candidateFun μ
  let t : Set (Measure S) := ⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)
  let E : ((Fin n → Bool) → ℕ) → Set (Measure S) := fun l =>
    ⋂ σ : Fin n → Bool, {m : Measure S | m (pkerAtom n B σ) = (l σ : ℝ≥0∞)}
  have hAtomMeas : ∀ σ, MeasurableSet (pkerAtom n B σ) := fun σ => pkerAtom_measurable hB σ
  have hEmeas : ∀ l, MeasurableSet (E l) := fun l =>
    MeasurableSet.iInter fun σ =>
      (measurableSet_singleton _).preimage (Measure.measurable_coe (hAtomMeas σ))
  have hEprob : ∀ l, candidateFun μ (E l) =
      ∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ} := fun l =>
    measure_inter_atom_eq (isPoissonProcess_candidateFun μ hμ) hB hBd l
  let G : Set (Measure S) :=
    ⋂ σ : Fin n → Bool, {m : Measure S | m (pkerAtom n B σ) ∈ Set.range (fun k : ℕ => (k : ℝ≥0∞))}
  have hrangeMeas : MeasurableSet (Set.range (fun k : ℕ => (k : ℝ≥0∞))) := by
    rw [show Set.range (fun k : ℕ => (k : ℝ≥0∞)) = ⋃ k : ℕ, {(k : ℝ≥0∞)} from by ext x; simp]
    exact MeasurableSet.iUnion fun k => measurableSet_singleton _
  have hGmeas : MeasurableSet G :=
    MeasurableSet.iInter fun σ =>
      hrangeMeas.preimage (Measure.measurable_coe (hAtomMeas σ))
  have hsingle (σ : Fin n → Bool) :
      candidateFun μ {m : Measure S | m (pkerAtom n B σ) ∈ Set.range (fun k : ℕ => (k : ℝ≥0∞))} = 1 := by
    have hcrossmeas : ∀ σ, μ (pkerAtom n B σ) ≠ ∞ := fun σ =>
      ne_of_lt (hμ.measure_lt_top_of_isBounded (pkerAtom_bounded hBd σ))
    have hlaw := (isPoissonProcess_candidateFun μ hμ).hasLaw_apply (pkerAtom n B σ) (hAtomMeas σ)
      (hcrossmeas σ)
    rw [show {m : Measure S | m (pkerAtom n B σ) ∈ Set.range (fun k : ℕ => (k : ℝ≥0∞))} =
        (fun m : Measure S => m (pkerAtom n B σ)) ⁻¹' Set.range (fun k : ℕ => (k : ℝ≥0∞)) from rfl,
      ← Measure.map_apply (Measure.measurable_coe (hAtomMeas σ)) hrangeMeas, hlaw.map_eq,
      Measure.map_apply measurable_from_nat hrangeMeas]
    have hpre : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' Set.range (fun k : ℕ => (k : ℝ≥0∞)) = Set.univ := by
      ext k; simp
    rw [hpre, measure_univ]
  have hGone : candidateFun μ G = 1 := by
    refine (prob_compl_eq_zero_iff hGmeas).1 ?_
    rw [show Gᶜ = ⋃ σ : Fin n → Bool,
      {m : Measure S | m (pkerAtom n B σ) ∈ Set.range (fun k : ℕ => (k : ℝ≥0∞))}ᶜ by
      rw [Set.compl_iInter]]
    exact measure_iUnion_null fun σ =>
      (prob_compl_eq_zero_iff (hrangeMeas.preimage (Measure.measurable_coe (hAtomMeas σ)))).2
        (hsingle σ)
  have hset : t ∩ G = ⋃ l : (Fin n → Bool) → ℕ, if pkerPred n a l then E l else ∅ := by
    ext m
    constructor
    · rintro ⟨hm_t, hm_G⟩
      have ht : ∀ i, m (B i) ≤ a i := fun i => Set.mem_iInter.1 hm_t i
      have hG : ∀ σ, m (pkerAtom n B σ) ∈ Set.range (fun k : ℕ => (k : ℝ≥0∞)) :=
        fun σ => Set.mem_iInter.1 hm_G σ
      choose l hl using hG
      have hl' : ∀ σ, m (pkerAtom n B σ) = (l σ : ℝ≥0∞) := fun σ => (hl σ).symm
      have hpred : pkerPred n a l := by
        intro i
        have hBi := ht i
        have hsum : m (B i) = ((∑ σ : Fin n → Bool, if σ i = true then l σ else 0 : ℕ) : ℝ≥0∞) := by
          rw [measure_B_eq_sum_atom hB m i, Nat.cast_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          by_cases hσ : σ i = true
          · simp only [hσ, ↓reduceIte, hl' σ]
          · simp [hσ]
        rw [hsum] at hBi
        exact (natCast_le_ennreal_iff _ _).1 hBi
      refine Set.mem_iUnion.2 ⟨l, ?_⟩
      rw [ite_eq_left hpred]
      exact Set.mem_iInter.2 fun σ => hl' σ
    · intro hm
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hm
      by_cases hpred : pkerPred n a l
      · rw [ite_eq_left hpred] at hl
        refine ⟨?_, ?_⟩
        · refine Set.mem_iInter.2 fun i => ?_
          have hsum : m (B i) = ((∑ σ : Fin n → Bool, if σ i = true then l σ else 0 : ℕ) : ℝ≥0∞) := by
            rw [measure_B_eq_sum_atom hB m i, Nat.cast_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hE := Set.mem_iInter.1 hl σ
            by_cases hσ : σ i = true
            · simp only [hσ, ↓reduceIte]
              simpa using hE
            · simp [hσ]
          change m (B i) ≤ a i
          rw [hsum]
          exact (natCast_le_ennreal_iff _ _).2 (hpred i)
        · refine Set.mem_iInter.2 fun σ => ?_
          exact ⟨l σ, (Set.mem_iInter.1 hl σ).symm⟩
      · rw [ite_eq_right hpred] at hl
        exact hl.elim
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun l : (Fin n → Bool) → ℕ => if pkerPred n a l then E l else ∅)) := by
    intro l l' hne
    change Disjoint _ _
    by_cases hl : pkerPred n a l
    · by_cases hl' : pkerPred n a l'
      · simp only [hl, hl', ↓reduceIte]
        rw [Set.disjoint_left]
        intro m hm hm'
        apply hne
        funext σ
        have h1 := Set.mem_iInter.1 hm σ
        have h2 := Set.mem_iInter.1 hm' σ
        have hcast : (l σ : ℝ≥0∞) = (l' σ : ℝ≥0∞) := by rw [← h1, h2]
        have h' := congrArg ENNReal.toReal hcast
        simpa using h'
      · simp [hl, hl']
    · simp [hl]
  have hmeas_if : ∀ l : (Fin n → Bool) → ℕ,
      MeasurableSet (if pkerPred n a l then E l else ∅) := by
    intro l; by_cases h : pkerPred n a l <;> simp [h, hEmeas l]
  have hGc_zero : candidateFun μ Gᶜ = 0 :=
    (prob_compl_eq_zero_iff hGmeas).2 hGone
  have hdiff : ∀ s : Set (Measure S), MeasurableSet s → candidateFun μ (s ∩ G) = candidateFun μ s := by
    intro s hs
    have hsub : s \ G ⊆ Gᶜ := by
      intro x hx; exact hx.2
    have hnull : candidateFun μ (s \ G) = 0 := measure_mono_null hsub hGc_zero
    have h := measure_inter_add_sdiff (μ := candidateFun μ) s hGmeas
    rw [hnull, add_zero] at h
    exact h
  have ht_meas : MeasurableSet t :=
    MeasurableSet.iInter fun i =>
      measurableSet_Iic.preimage (Measure.measurable_coe (hB i))
  calc
    candidateFun μ t = candidateFun μ (t ∩ G) := (hdiff t ht_meas).symm
    _ = candidateFun μ (⋃ l : (Fin n → Bool) → ℕ, if pkerPred n a l then E l else ∅) := by rw [hset]
    _ = ∑' l : (Fin n → Bool) → ℕ, candidateFun μ (if pkerPred n a l then E l else ∅) := by
        rw [measure_iUnion hdisj hmeas_if]
    _ = ∑' l : (Fin n → Bool) → ℕ,
        if pkerPred n a l then
          ∏ σ : Fin n → Bool, poissonMeasure ((μ (pkerAtom n B σ)).toNNReal) {l σ}
        else 0 := by
        refine tsum_congr fun l => ?_
        by_cases h : pkerPred n a l
        · simp only [h, ↓reduceIte]; exact hEprob l
        · simp only [h, ↓reduceIte, measure_empty]
    _ = pkerPlus n B a μ := rfl
private def pkerCyl : Set (Set (Measure S)) :=
  {t | ∃ (n : ℕ) (B : Fin n → Set S) (a : Fin n → ℝ≥0∞),
    (∀ i, MeasurableSet (B i)) ∧ (∀ i, Bornology.IsBounded (B i)) ∧
    t = ⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)}
omit [LocalizedSpace S] in
private lemma isPiSystem_pkerCyl : IsPiSystem (pkerCyl (S := S)) := by
  rintro t1 ⟨n, B1, a1, hB1, hBd1, rfl⟩ t2 ⟨m, B2, a2, hB2, hBd2, rfl⟩ _
  refine ⟨n + m, Fin.append B1 B2, Fin.append a1 a2, ?_, ?_, ?_⟩
  · intro i
    exact Fin.addCases (fun j => by simpa using hB1 j) (fun j => by simpa using hB2 j) i
  · intro i
    exact Fin.addCases (fun j => by simpa using hBd1 j) (fun j => by simpa using hBd2 j) i
  · ext ν
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩ k
      refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simpa using h1 j
      · simpa using h2 j
    · intro h
      constructor
      · intro j; simpa using h (Fin.castAdd m j)
      · intro j; simpa using h (Fin.natAdd n j)
private lemma measurableSpace_eq_generateFrom_pkerCyl :
    (inferInstance : MeasurableSpace (Measure S)) =
      MeasurableSpace.generateFrom (pkerCyl (S := S)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup₂_le fun B hB => ?_
    rw [borel_eq_generateFrom_Iic ℝ≥0∞, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro t ⟨u, ⟨a, rfl⟩, rfl⟩
    have hset : (fun ν : Measure S => ν B) ⁻¹' Set.Iic a =
        ⋂ k : ℕ, (fun ν : Measure S => ν (B ∩ LocalizedSpace.seq S k)) ⁻¹' Set.Iic a := by
      ext ν
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter]
      constructor
      · intro h k
        exact le_trans (measure_mono Set.inter_subset_left) h
      · intro h
        have hUnion : (⋃ k, B ∩ LocalizedSpace.seq S k) = B := by
          rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
        have hmono : Monotone (fun k => B ∩ LocalizedSpace.seq S k) :=
          fun j k hjk => Set.inter_subset_inter_right B (LocalizedSpace.monotone_seq hjk)
        rw [← hUnion, hmono.measure_iUnion]
        exact iSup_le h
    rw [hset]
    exact MeasurableSet.iInter (m := MeasurableSpace.generateFrom (pkerCyl (S := S))) fun k =>
      MeasurableSpace.measurableSet_generateFrom (s := pkerCyl (S := S))
        ⟨1, fun _ => B ∩ LocalizedSpace.seq S k, fun _ => a,
          fun _ => hB.inter (LocalizedSpace.measurableSet_seq k),
          fun _ => (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right,
          by ext ν; simp⟩
  · rintro t ⟨n, B, a, hB, hBd, rfl⟩
    refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_Iic.preimage (Measure.measurable_coe (hB i))
omit [Bornology S] [LocalizedSpace S] in
private lemma dirac_zero_apply_cyl {n : ℕ} {B : Fin n → Set S}
    (hB : ∀ i, MeasurableSet (B i)) (a : Fin n → ℝ≥0∞) :
    Measure.dirac (0 : Measure S)
      (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) = 1 := by
  have hmeas : MeasurableSet (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i)) :=
    MeasurableSet.iInter fun i =>
      measurableSet_Iic.preimage (Measure.measurable_coe (hB i))
  have hmem : (0 : Measure S) ∈
      ⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i) := by
    refine Set.mem_iInter.2 fun i => ?_
    simp
  rw [Measure.dirac_apply' _ hmeas]
  exact Set.indicator_of_mem hmem 1
private lemma measurable_candidateFun : Measurable (candidateFun (S := S)) := by
  classical
  have : ∀ μ : Measure S, IsProbabilityMeasure (candidateFun μ) := isProbabilityMeasure_candidateFun
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (μ := candidateFun) (S := pkerCyl (S := S))
    measurableSpace_eq_generateFrom_pkerCyl isPiSystem_pkerCyl ?_
  rintro t ⟨n, B, a, hB, hBd, rfl⟩
  have hfun : (fun μ : Measure S =>
      candidateFun μ (⋂ i, (fun ν : Measure S => ν (B i)) ⁻¹' Set.Iic (a i))) =
      fun μ => if μ.IsBoundedlyFinite then pkerPlus n B a μ else 1 := by
    funext μ
    by_cases h : μ.IsBoundedlyFinite
    · simp only [h, ↓reduceIte]
      exact candidateFun_apply_cyl hB hBd a h
    · simp only [h, ↓reduceIte]
      unfold candidateFun
      rw [dite_eq_right h]
      exact dirac_zero_apply_cyl hB a
  rw [hfun]
  exact Measurable.ite MeasureTheory.BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
    (measurable_pkerPlus hB a) measurable_const
private noncomputable def poissonKernelCandidate : Kernel (Measure S) (Measure S) where
  toFun := candidateFun
  measurable' := measurable_candidateFun
private lemma isMarkovKernel_poissonKernelCandidate :
    IsMarkovKernel (poissonKernelCandidate (S := S)) :=
  ⟨fun μ => isProbabilityMeasure_candidateFun μ⟩
private lemma isPoissonKernel_candidate : IsPoissonKernel (poissonKernelCandidate (S := S)) where
  isMarkovKernel := isMarkovKernel_poissonKernelCandidate
  isPoissonProcess := fun μ hμ => isPoissonProcess_candidateFun μ hμ
  eq_dirac_zero := by
    intro μ hμ
    change candidateFun μ = Measure.dirac 0
    unfold candidateFun
    exact dite_eq_right hμ
/-- [kallenberg2021], proof of Theorem 15.5 (i): the Poisson kernel exists and is unique. -/
theorem isPoissonKernel_poissonKernel :
    IsPoissonKernel (poissonKernel S) ∧
      ∀ κ : Kernel (Measure S) (Measure S), IsPoissonKernel κ → κ = poissonKernel S := by
  have huniq : ∀ κ₁ κ₂ : Kernel (Measure S) (Measure S),
      IsPoissonKernel κ₁ → IsPoissonKernel κ₂ → κ₁ = κ₂ := by
    intro κ₁ κ₂ h₁ h₂
    refine Kernel.ext fun μ => ?_
    by_cases hμ : μ.IsBoundedlyFinite
    · have : IsProbabilityMeasure (κ₁ μ) := h₁.isMarkovKernel.isProbabilityMeasure μ
      have : IsProbabilityMeasure (κ₂ μ) := h₂.isMarkovKernel.isProbabilityMeasure μ
      have hid := identDistrib_of_isPoissonProcess
        (h₁.isPoissonProcess μ hμ) (h₂.isPoissonProcess μ hμ)
      simpa using hid.map_eq
    · rw [h₁.eq_dirac_zero μ hμ, h₂.eq_dirac_zero μ hμ]
  have hex : ∃ κ : Kernel (Measure S) (Measure S), IsPoissonKernel κ :=
    ⟨poissonKernelCandidate (S := S), isPoissonKernel_candidate (S := S)⟩
  have hpk : poissonKernel S = hex.choose := by
    unfold poissonKernel
    exact dite_eq_left hex
  have hpk_spec : IsPoissonKernel (poissonKernel S) := by
    rw [hpk]
    exact hex.choose_spec
  exact ⟨hpk_spec, fun κ hκ => huniq κ (poissonKernel S) hκ hpk_spec⟩
end PoissonKernel
end Kallenberg.Internal.PointProcesses