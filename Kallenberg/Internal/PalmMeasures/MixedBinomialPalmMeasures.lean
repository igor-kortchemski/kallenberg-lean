/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions

import Kallenberg.Internal.PalmMeasures.PalmDeletion
import Kallenberg.Internal.PalmMeasures.PalmDiracShift
import Kallenberg.Internal.PalmMeasures.PalmExpNeg
import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
import Kallenberg.Internal.PalmMeasures.PalmKernelExistence
import Kallenberg.Internal.PalmMeasures.MixedLawLaplaceFunctionals
import Kallenberg.Internal.PalmMeasures.PoissonPalmCriterion
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.Internal.PointProcesses.BinomialLaw
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping

/-! # Palm measures of mixed binomial processes

Proof of Theorem 31.10 of [kallenberg2021] for mixed binomial processes, stated in
`Kallenberg.PalmMeasures.PalmCriteria`: Campbell's formula for `n` independent points is integrated
over the number of points, and the Poisson law is recognized by its size-biased law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}

/-- The integral with respect to a measure is almost everywhere measurable on a set of
boundedly finite measures. -/
private lemma aemeasurable_lintegral_self {M : Measure (Measure S)}
    (hM : ∀ᵐ μ ∂M, μ.IsBoundedlyFinite) {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun μ : Measure S ↦ ∫⁻ s, f (s, μ) ∂μ) M := by
  have hG : Measurable (fun μ : Measure S ↦
      ∫⁻ s, f (s, μ) ∂(evalKernelVersion (S := S) μ)) :=
    measurable_lintegral_evalKernelComap measurable_id (hf.comp measurable_swap)
  refine ⟨_, hG, hM.mono fun μ hμ ↦ ?_⟩
  change (∫⁻ s, f (s, μ) ∂μ) = ∫⁻ s, f (s, μ) ∂(evalKernelVersion μ)
  rw [evalKernelVersion_apply_of_isBoundedlyFinite hμ]

/-- Every binomial process law is concentrated on boundedly finite measures. -/
private lemma ae_isBoundedlyFinite_binomialProcessLaw {ν : Measure S} (n : ℕ) :
    ∀ᵐ μ ∂(binomialProcessLaw ν n), μ.IsBoundedlyFinite := by
  rw [binomialProcessLaw, ae_map_iff (Kallenberg.Internal.Measure.measurable_sum_dirac n).aemeasurable
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
  exact ae_of_all _ fun x ↦ isBoundedlyFinite_finsetSum_dirac x Finset.univ

omit [Bornology S] [LocalizedSpace S] in
/-- The law of a mixed binomial process is the mixed binomial law. -/
private lemma map_eq_mixedBinomialLaw {ν : Measure S} {N : Ω → ℕ} (hξ : IsMixedBinomialProcess ξ ν N P) :
    P.map ξ = mixedBinomialLaw ν (P.map N) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure
  have : IsMarkovKernel (Kernel.ofFunOfCountable (binomialProcessLaw ν)) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_binomialProcessLaw ν
  have h := congrArg Measure.snd hξ.hasCondDistrib.map_eq
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (hξ.measurable_mixing.prodMk hξ.measurable)] at h
  exact h

/-- Campbell's formula for a fixed binomial process, before mixing over its number of points. -/
private lemma lintegral_campbell_binomialProcessLaw {ν : Measure S} [IsProbabilityMeasure ν]
    (n : ℕ) {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ μ, ∫⁻ s, f (s, μ) ∂μ ∂(binomialProcessLaw ν n) =
      (n : ℝ≥0∞) * ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(binomialProcessLaw ν (n - 1)) ∂ν := by
  have hsum (k : ℕ) : Measurable (fun x : Fin k → S ↦ ∑ i, Measure.dirac (x i)) :=
    Kallenberg.Internal.Measure.measurable_sum_dirac k
  have hadd : Measurable (fun q : S × Measure S ↦ f (q.1, q.2 + Measure.dirac q.1)) :=
    hf.comp (measurable_fst.prodMk (measurable_add_dirac measurable_id))
  have hF : AEMeasurable (fun μ : Measure S ↦ ∫⁻ s, f (s, μ) ∂μ) (binomialProcessLaw ν n) :=
    aemeasurable_lintegral_self (ae_isBoundedlyFinite_binomialProcessLaw n) hf
  rw [binomialProcessLaw] at hF
  rw [binomialProcessLaw, lintegral_map' hF (hsum n).aemeasurable]
  · cases n with
    | zero => simp
    | succ n =>
      have : IsProbabilityMeasure (binomialProcessLaw ν n) :=
        Kallenberg.Internal.PointProcesses.isProbabilityMeasure_binomialProcessLaw ν n
      simp only [Nat.add_sub_cancel]
      have hterm (i : Fin (n + 1)) :
          ∫⁻ x : Fin (n + 1) → S, f (x i, ∑ j, Measure.dirac (x j))
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) =
            ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν n) ∂ν := by
        have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) i
        have hmp₂ : MeasurePreserving (fun x : Fin n → S ↦ ∑ j, Measure.dirac (x j))
            (Measure.pi fun _ : Fin n ↦ ν) (binomialProcessLaw ν n) := ⟨hsum n, rfl⟩
        have hmp : MeasurePreserving (fun x : Fin (n + 1) → S ↦
            (x i, ∑ j : Fin n, Measure.dirac (x (i.succAbove j))))
            (Measure.pi fun _ : Fin (n + 1) ↦ ν) (ν.prod (binomialProcessLaw ν n)) :=
          ((MeasurePreserving.id ν).prod hmp₂).comp hmp₁
        have hmap : Measurable (fun x : Fin (n + 1) → S ↦
            (x i, ∑ j : Fin n, Measure.dirac (x (i.succAbove j)))) := hmp.measurable
        calc
          ∫⁻ x : Fin (n + 1) → S, f (x i, ∑ j, Measure.dirac (x j))
              ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) =
              ∫⁻ x : Fin (n + 1) → S,
                f (x i, (∑ j : Fin n, Measure.dirac (x (i.succAbove j))) +
                  Measure.dirac (x i)) ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) := by
            refine lintegral_congr fun x ↦ ?_
            rw [Fin.sum_univ_succAbove (fun j ↦ Measure.dirac (x j)) i, add_comm]
          _ = ∫⁻ q : S × Measure S, f (q.1, q.2 + Measure.dirac q.1)
              ∂(ν.prod (binomialProcessLaw ν n)) := by
            rw [← hmp.map_eq, lintegral_map hadd hmap]
          _ = _ := lintegral_prod _ hadd.aemeasurable
      simp_rw [lintegral_finsetSum_measure]
      have hdirac (a : Fin (n + 1) → S) (i : Fin (n + 1)) :
          ∫⁻ s, f (s, ∑ j, Measure.dirac (a j)) ∂Measure.dirac (a i) =
            f (a i, ∑ j, Measure.dirac (a j)) :=
        lintegral_dirac' _ (hf.comp (measurable_id.prodMk measurable_const))
      simp_rw [hdirac]
      rw [lintegral_finsetSum (μ := Measure.pi fun _ : Fin (n + 1) ↦ ν) Finset.univ
        (f := fun i a ↦ f (a i, ∑ j, Measure.dirac (a j))) fun i _ ↦
        hf.comp ((measurable_pi_apply i).prodMk (hsum (n + 1)))]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]

/-- Every mixed binomial law is concentrated on boundedly finite measures. -/
private lemma ae_isBoundedlyFinite_mixedBinomialLaw {ν : Measure S} (m : Measure ℕ) [SFinite m] :
    ∀ᵐ μ ∂(mixedBinomialLaw ν m), μ.IsBoundedlyFinite := by
  rw [ae_iff, mixedBinomialLaw]
  calc
    (m.bind (binomialProcessLaw ν)) {a | ¬a.IsBoundedlyFinite} =
        ∫⁻ n, binomialProcessLaw ν n {a | ¬a.IsBoundedlyFinite} ∂m :=
      Measure.bind_apply (show MeasurableSet {a : Measure S | ¬a.IsBoundedlyFinite} from
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl)
        (measurable_of_countable _).aemeasurable
    _ = 0 := by
      simp only [ae_iff.mp (ae_isBoundedlyFinite_binomialProcessLaw (ν := ν) _), lintegral_zero]

/-- Campbell's formula for a mixed binomial process, with its mixing law still unweighted. -/
private lemma lintegral_campbell_of_isMixedBinomialProcess [StandardBorelSpace S]
    {ν : Measure S} {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ν N P) {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
      ∫⁻ n, (n : ℝ≥0∞) * ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(binomialProcessLaw ν (n - 1)) ∂ν ∂(P.map N) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure
  have hξrandom : IsRandomMeasure ξ P :=
    (Kallenberg.Internal.PointProcesses.ae_apply_univ_of_isMixedBinomialProcess hξ).2.toIsRandomMeasure
  have hlaw : P.map ξ = mixedBinomialLaw ν (P.map N) := map_eq_mixedBinomialLaw hξ
  have hmapbf : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite :=
    (ae_map_iff hξ.measurable.aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2 hξrandom.ae_isBoundedlyFinite
  have hF : AEMeasurable (fun μ : Measure S ↦ ∫⁻ s, f (s, μ) ∂μ) (P.map ξ) :=
    aemeasurable_lintegral_self hmapbf hf
  calc
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
        ∫⁻ μ, ∫⁻ s, f (s, μ) ∂μ ∂(P.map ξ) :=
      (lintegral_map' hF hξ.measurable.aemeasurable).symm
    _ = ∫⁻ μ, ∫⁻ s, f (s, μ) ∂μ ∂(mixedBinomialLaw ν (P.map N)) := by rw [hlaw]
    _ = ∫⁻ n, ∫⁻ μ, ∫⁻ s, f (s, μ) ∂μ ∂(binomialProcessLaw ν n) ∂(P.map N) := by
      rw [mixedBinomialLaw]
      exact Measure.lintegral_bind (measurable_of_countable _).aemeasurable
        (aemeasurable_lintegral_self
          (ae_isBoundedlyFinite_mixedBinomialLaw (ν := ν) (P.map N)) hf)
    _ = _ := lintegral_congr fun n ↦ lintegral_campbell_binomialProcessLaw n hf

omit [Bornology S] [LocalizedSpace S] in
/-- Joint measurability of the shifted binomial integral in the count and the spatial point. -/
private lemma measurable_lintegral_binomial_pred {ν : Measure S} [IsProbabilityMeasure ν]
    {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : ℕ × S ↦ ∫⁻ μ, f (p.2, μ + Measure.dirac p.2)
      ∂(binomialProcessLaw ν (p.1 - 1))) := by
  let K : Kernel ℕ (Measure S) :=
    Kernel.ofFunOfCountable (fun n ↦ binomialProcessLaw ν (n - 1))
  have : IsMarkovKernel K :=
    ⟨fun n ↦ Kallenberg.Internal.PointProcesses.isProbabilityMeasure_binomialProcessLaw ν (n - 1)⟩
  have hF : Measurable (fun z : (ℕ × S) × Measure S ↦
      f (z.1.2, z.2 + Measure.dirac z.1.2)) :=
    hf.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.add (Measure.measurable_dirac.comp (measurable_snd.comp measurable_fst))))
  exact hF.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)

omit [Bornology S] [LocalizedSpace S] in
/-- The size-biased mixing law gives the mixed Campbell integral with respect to `Λ • ν`. -/
private lemma lintegral_weighted_mixing {ν : Measure S} [IsProbabilityMeasure ν]
    (r : Measure ℕ) [SFinite r] (Λ : ℝ≥0∞) (hΛ0 : Λ ≠ 0) (hΛtop : Λ ≠ ∞)
    {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ n, (n : ℝ≥0∞) * ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(binomialProcessLaw ν (n - 1)) ∂ν ∂r =
      ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(mixedBinomialLaw ν ((r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ).map fun n ↦ n - 1))
        ∂(Λ • ν) := by
  have hadd : Measurable (fun q : S × Measure S ↦ f (q.1, q.2 + Measure.dirac q.1)) :=
    hf.comp (measurable_fst.prodMk (measurable_add_dirac measurable_id))
  have hjoint := measurable_lintegral_binomial_pred (ν := ν) hf
  have hsection (s : S) : Measurable (fun n : ℕ ↦ ∫⁻ μ, f (s, μ + Measure.dirac s)
      ∂(binomialProcessLaw ν (n - 1))) :=
    hjoint.comp (measurable_id.prodMk measurable_const)
  have hbase (s : S) : Measurable (fun n : ℕ ↦ ∫⁻ μ, f (s, μ + Measure.dirac s)
      ∂(binomialProcessLaw ν n)) := by
    simpa [Function.comp_def] using
      (hsection s).comp (measurable_of_countable (fun n : ℕ ↦ n + 1))
  have hswap : Measurable (fun p : ℕ × S ↦ ((p.1 : ℝ≥0∞) / Λ) *
      ∫⁻ μ, f (p.2, μ + Measure.dirac p.2) ∂(binomialProcessLaw ν (p.1 - 1))) :=
    (Measurable.of_discrete.comp measurable_fst).div measurable_const |>.mul hjoint
  have hbind (s : S) :
      (∫⁻ μ, f (s, μ + Measure.dirac s) ∂(((r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ).map
        fun n ↦ n - 1).bind (binomialProcessLaw ν))) =
        ∫⁻ n, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν n)
          ∂((r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ).map fun n ↦ n - 1) :=
    Measure.lintegral_bind (measurable_of_countable (binomialProcessLaw ν)).aemeasurable
      (hadd.comp measurable_prodMk_left).aemeasurable
  have hmap (s : S) :
      (∫⁻ n, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν n)
          ∂((r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ).map fun n ↦ n - 1)) =
        ∫⁻ n, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν (n - 1))
          ∂(r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ) :=
    lintegral_map (hbase s) (measurable_of_countable (fun n : ℕ ↦ n - 1))
  have hwd (s : S) :
      (∫⁻ n, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν (n - 1))
          ∂(r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ)) =
        ∫⁻ n, ((n : ℝ≥0∞) / Λ) * ∫⁻ μ, f (s, μ + Measure.dirac s)
          ∂(binomialProcessLaw ν (n - 1)) ∂r :=
    lintegral_withDensity_eq_lintegral_mul r (measurable_of_countable _) (hsection s)
  rw [lintegral_smul_measure, smul_eq_mul]
  simp only [mixedBinomialLaw]
  simp_rw [hbind]
  simp_rw [hmap]
  simp_rw [hwd]
  rw [lintegral_lintegral_swap (μ := ν) (ν := r)
    (f := fun s n ↦ ((n : ℝ≥0∞) / Λ) * ∫⁻ μ, f (s, μ + Measure.dirac s)
      ∂(binomialProcessLaw ν (n - 1))) (hswap.comp measurable_swap).aemeasurable]
  have hconst (n : ℕ) :
      (∫⁻ s, ((n : ℝ≥0∞) / Λ) * ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(binomialProcessLaw ν (n - 1)) ∂ν) = ((n : ℝ≥0∞) / Λ) *
        ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(binomialProcessLaw ν (n - 1)) ∂ν := by
    have : IsProbabilityMeasure (binomialProcessLaw ν (n - 1)) :=
      Kallenberg.Internal.PointProcesses.isProbabilityMeasure_binomialProcessLaw ν (n - 1)
    exact lintegral_const_mul _ (hadd.lintegral_prod_right')
  simp_rw [hconst]
  rw [← lintegral_const_mul]
  · refine lintegral_congr fun n ↦ ?_
    have hscalar : Λ * ((n : ℝ≥0∞) / Λ) = (n : ℝ≥0∞) := by
      rw [div_eq_mul_inv, mul_comm Λ ((n : ℝ≥0∞) * Λ⁻¹), mul_assoc,
        ENNReal.inv_mul_cancel hΛ0 hΛtop, mul_one]
    rw [← mul_assoc, hscalar]
  · exact (Measurable.of_discrete.div measurable_const).mul hjoint.lintegral_prod_right'

/-- The mixed-binomial Campbell identity in the form required for Palm uniqueness. -/
private lemma lintegral_campbell_weighted_of_isMixedBinomialProcess [StandardBorelSpace S]
    {lam : Measure S} [IsFiniteMeasure lam] (hlam : lam ≠ 0) {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P)
    {f : S × Measure S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
      ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
        (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1)) ∂lam := by
  have : IsProbabilityMeasure ((lam Set.univ)⁻¹ • lam) := hξ.isProbabilityMeasure
  have hΛ0 : lam Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hlam
  have hΛtop : lam Set.univ ≠ ∞ := measure_ne_top _ _
  have hlamν : lam = (lam Set.univ) • ((lam Set.univ)⁻¹ • lam) := by
    ext A hA
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel hΛ0 hΛtop, one_mul]
  calc
    ∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P =
        ∫⁻ n, (n : ℝ≥0∞) * ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
          ∂(binomialProcessLaw ((lam Set.univ)⁻¹ • lam) (n - 1))
          ∂((lam Set.univ)⁻¹ • lam) ∂(P.map N) :=
      lintegral_campbell_of_isMixedBinomialProcess hξ hf
    _ = ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s)
        ∂(mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
          (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1))
        ∂((lam Set.univ) • ((lam Set.univ)⁻¹ • lam)) :=
      lintegral_weighted_mixing (P.map N) (lam Set.univ) hΛ0 hΛtop hf
    _ = ∫⁻ s, ∫⁻ μ, f (s, μ + Measure.dirac s) ∂(mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
        (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1)) ∂lam := by
      rw [← hlamν]

/-- [kallenberg2021], Theorem 31.10 (i): existence and identification of the reduced Palm law of
a mixed binomial process. -/
theorem exists_isPalmKernel_and_map_sub_dirac_eq_mixedBinomialLaw [StandardBorelSpace S]
    {lam : Measure S} [IsFiniteMeasure lam] (hlam : lam ≠ 0) {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P) :
    (∃ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) ∧
      ∀ κ, IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P →
        ∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) =
          mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
            (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1) := by
  have hξrandom : IsRandomMeasure ξ P :=
    (Kallenberg.Internal.PointProcesses.ae_apply_univ_of_isMixedBinomialProcess hξ).2.toIsRandomMeasure
  have hbfv : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  let M := mixedBinomialLaw ((lam Set.univ)⁻¹ • lam)
    (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1)
  have : IsProbabilityMeasure ((lam Set.univ)⁻¹ • lam) := hξ.isProbabilityMeasure
  have : IsMarkovKernel (Kernel.ofFunOfCountable (binomialProcessLaw ((lam Set.univ)⁻¹ • lam))) :=
    Kallenberg.Internal.PointProcesses.isMarkovKernel_binomialProcessLaw _
  have : SFinite M := by
    change SFinite ((Kernel.ofFunOfCountable
      (binomialProcessLaw ((lam Set.univ)⁻¹ • lam))) ∘ₘ
      (((P.map N).withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1))
    infer_instance
  have := isSFiniteKernel_addDiracKernel M
  have hac : P.bind ξ ≪ lam := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [Measure.bind_apply hA hξ.measurable.aemeasurable]
    simp_rw [← lintegral_indicator_one hA]
    let f : S × Measure S → ℝ≥0∞ := fun p ↦ A.indicator (fun _ ↦ 1) p.1
    have hf : Measurable f := (measurable_const.indicator hA).comp measurable_fst
    change (∫⁻ ω, ∫⁻ s, f (s, ξ ω) ∂(ξ ω) ∂P) = 0
    rw [lintegral_campbell_weighted_of_isMixedBinomialProcess hlam hξ hf]
    have hae : ∀ᵐ s ∂lam, s ∉ A := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hA0
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with s hs
    simp [f, Set.indicator, hs]
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
  have := sigmaFinite_campbellMeasure_boundedlyFiniteVersion hξrandom
  obtain ⟨κ, hκ⟩ := exists_isPalmKernel_of_absolutelyContinuous hξrandom hbfv lam hac
  refine ⟨⟨κ, hκ⟩, fun κ' hκ' ↦ ?_⟩
  have hae := ae_eq_map_coe_of_forall_lintegral_eq hξrandom hκ' (L := addDiracKernel M)
    (ae_of_all _ (addDiracKernel_not_isBoundedlyFinite (ae_isBoundedlyFinite_mixedBinomialLaw _)))
    (fun f hf ↦ (lintegral_campbell_weighted_of_isMixedBinomialProcess hlam hξ hf).trans
      (lintegral_congr fun s ↦ (lintegral_addDiracKernel M s (hf.comp measurable_prodMk_left)).symm))
  exact hae.mono fun s hs ↦ map_coe_sub_dirac_eq_of_map_coe_eq (hs.trans (addDiracKernel_apply M s))

omit [Bornology S] [LocalizedSpace S] in
/-- The total-mass law of a binomial process with `n` points is a Dirac mass at `n`. -/
private lemma map_apply_univ_binomialProcessLaw {ν : Measure S} [IsProbabilityMeasure ν] (n : ℕ) :
    (binomialProcessLaw ν n).map (fun μ ↦ μ Set.univ) = Measure.dirac (n : ℝ≥0∞) := by
  have hsum : Measurable (fun x : Fin n → S ↦ ∑ i, Measure.dirac (x i)) :=
    Kallenberg.Internal.Measure.measurable_sum_dirac n
  rw [binomialProcessLaw, Measure.map_map (Measure.measurable_coe MeasurableSet.univ) hsum]
  have hconst : (fun x : Fin n → S ↦ (∑ i, Measure.dirac (x i)) Set.univ) =
      fun _ ↦ (n : ℝ≥0∞) := by
    funext x
    exact Kallenberg.Internal.Measure.sum_dirac_univ x
  change Measure.map (fun x : Fin n → S ↦ (∑ i, Measure.dirac (x i)) Set.univ)
    (Measure.pi fun _ : Fin n ↦ ν) = Measure.dirac (n : ℝ≥0∞)
  rw [hconst, Measure.map_const, measure_univ, one_smul]

omit [Bornology S] [LocalizedSpace S] in
/-- Total mass turns a mixed binomial law into its count law. -/
private lemma map_apply_univ_mixedBinomialLaw {ν : Measure S} [IsProbabilityMeasure ν]
    (m : Measure ℕ) [SFinite m] :
    (mixedBinomialLaw ν m).map (fun μ ↦ μ Set.univ) = m.map (fun n : ℕ ↦ (n : ℝ≥0∞)) := by
  rw [mixedBinomialLaw, Measure.map_bind (measurable_of_countable _).aemeasurable
    (Measure.measurable_coe MeasurableSet.univ).aemeasurable]
  simp_rw [map_apply_univ_binomialProcessLaw]
  exact Measure.bind_dirac_eq_map _ (measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0∞)))

/-- A probability law equal to its size-biased predecessor law is Poisson. -/
private lemma eq_poissonMeasure_of_withDensity_map_pred_eq (r : Measure ℕ) [IsProbabilityMeasure r]
    (Λ : ℝ≥0∞) (hΛ0 : Λ ≠ 0) (hΛtop : Λ ≠ ∞)
    (h : (r.withDensity fun n ↦ (n : ℝ≥0∞) / Λ).map (fun n ↦ n - 1) = r) :
    r = poissonMeasure Λ.toNNReal := by
  have hΛcoe : (Λ.toNNReal : ℝ≥0∞) = Λ := ENNReal.coe_toNNReal hΛtop
  have hsingleton (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0∞) * r {n + 1} = Λ * r {n} := by
    have hn := congrArg (fun m : Measure ℕ ↦ m {n}) h
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton n)] at hn
    cases n with
    | zero =>
      have hpre : (fun k : ℕ ↦ k - 1) ⁻¹' {0} = {0} ∪ {1} := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
        omega
      rw [hpre, measure_union (by simp) (measurableSet_singleton 1)] at hn
      simp only [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
        div_eq_mul_inv, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add] at hn
      have hmul := congrArg (fun x : ℝ≥0∞ ↦ Λ * x) hn
      rw [← mul_assoc, ENNReal.mul_inv_cancel hΛ0 hΛtop, one_mul] at hmul
      simpa using hmul
    | succ n =>
      have hpre : (fun k : ℕ ↦ k - 1) ⁻¹' {n + 1} = {n + 2} := by
        ext k
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [hpre, withDensity_apply _ (measurableSet_singleton (n + 2)), lintegral_singleton] at hn
      have hmul := congrArg (fun x : ℝ≥0∞ ↦ Λ * x) hn
      have hscalar : Λ * (((n + 2 : ℕ) : ℝ≥0∞) / Λ) = ((n + 2 : ℕ) : ℝ≥0∞) := by
        rw [div_eq_mul_inv, mul_comm Λ (((n + 2 : ℕ) : ℝ≥0∞) * Λ⁻¹), mul_assoc,
          ENNReal.inv_mul_cancel hΛ0 hΛtop, mul_one]
      rw [← mul_assoc, hscalar] at hmul
      convert hmul using 1
  let c : ℝ≥0∞ := r {0} * ENNReal.ofReal (Real.exp (Λ.toNNReal : ℝ))
  have hp (n : ℕ) : poissonMeasure Λ.toNNReal {n} =
      ENNReal.ofReal (Kallenberg.Internal.PointProcesses.poissonWeight Λ.toNNReal n) :=
    poissonMeasure_singleton _ _
  have hp0 : c * poissonMeasure Λ.toNNReal {0} = r {0} := by
    rw [hp, Kallenberg.Internal.PointProcesses.poissonWeight, Nat.factorial_zero, pow_zero]
    simp only [Nat.cast_one, div_one, mul_one]
    dsimp [c]
    calc
      r {0} * ENNReal.ofReal (Real.exp (Λ.toNNReal : ℝ)) *
          ENNReal.ofReal (Real.exp (-(Λ.toNNReal : ℝ))) =
          r {0} * (ENNReal.ofReal (Real.exp (Λ.toNNReal : ℝ)) *
            ENNReal.ofReal (Real.exp (-(Λ.toNNReal : ℝ)))) := by rw [mul_assoc]
      _ = r {0} := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp
  have hpoint (n : ℕ) : r {n} = c * poissonMeasure Λ.toNNReal {n} := by
    induction n with
    | zero => exact hp0.symm
    | succ n ih =>
      have hrecP : poissonMeasure Λ.toNNReal {n + 1} * ((n : ℝ≥0∞) + 1) =
          poissonMeasure Λ.toNNReal {n} * Λ := by
        rw [hp, hp, show (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) by
          calc
            (n : ℝ≥0∞) + 1 = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; rfl
            _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)) := (ENNReal.ofReal_natCast _).symm
            _ = ENNReal.ofReal ((n : ℝ) + 1) := by push_cast; rfl,
          ← ENNReal.ofReal_mul (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg _ _),
          Kallenberg.Internal.PointProcesses.poissonWeight_succ_mul,
          ENNReal.ofReal_mul (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg _ _),
          ENNReal.ofReal_coe_nnreal, hΛcoe]
      have hn := hsingleton n
      rw [ih] at hn
      have hcancel : c * poissonMeasure Λ.toNNReal {n + 1} * (((n + 1 : ℕ) : ℝ≥0∞)) =
          r {n + 1} * (((n + 1 : ℕ) : ℝ≥0∞)) := by
        calc
          c * poissonMeasure Λ.toNNReal {n + 1} * (((n + 1 : ℕ) : ℝ≥0∞)) =
              c * (poissonMeasure Λ.toNNReal {n + 1} * ((n : ℝ≥0∞) + 1)) := by
                push_cast
                rw [mul_assoc]
          _ = c * (poissonMeasure Λ.toNNReal {n} * Λ) := by rw [hrecP]
          _ = Λ * (c * poissonMeasure Λ.toNNReal {n}) := by ac_rfl
          _ = (((n + 1 : ℕ) : ℝ≥0∞)) * r {n + 1} := hn.symm
          _ = r {n + 1} * (((n + 1 : ℕ) : ℝ≥0∞)) := mul_comm _ _
      have hk0 : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hktop : (((n + 1 : ℕ) : ℝ≥0∞)) ≠ ∞ := by exact_mod_cast ENNReal.natCast_ne_top (n + 1)
      push_cast at hk0 hktop
      have hi := congrArg (fun x : ℝ≥0∞ ↦ x * (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) hcancel
      simpa [mul_assoc, ENNReal.mul_inv_cancel hk0 hktop] using hi.symm
  have heq : r = c • poissonMeasure Λ.toNNReal := by
    refine Measure.ext_of_singleton fun n ↦ ?_
    rw [hpoint, Measure.smul_apply, smul_eq_mul]
  have hc : c = 1 := by
    have hu := congrArg (fun m : Measure ℕ ↦ m Set.univ) heq
    rw [measure_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at hu
    exact hu.symm
  rw [hc, one_smul] at heq
  exact heq

/-- The generating function of the Poisson law. -/
private lemma lintegral_pow_poissonMeasure (r : ℝ≥0) {A : ℝ≥0∞} (hA : A ≠ ∞) :
    ∫⁻ n, A ^ n ∂poissonMeasure r = ENNReal.ofReal (Real.exp ((r : ℝ) * (A.toReal - 1))) := by
  rw [Kallenberg.Internal.PointProcesses.lintegral_poissonMeasure]
  have hterm (n : ℕ) : ENNReal.ofReal (Kallenberg.Internal.PointProcesses.poissonWeight r n) * A ^ n =
      ENNReal.ofReal (Kallenberg.Internal.PointProcesses.poissonWeight r n * A.toReal ^ n) := by
    rw [ENNReal.ofReal_mul (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg _ _),
      ENNReal.ofReal_pow A.toReal_nonneg, ENNReal.ofReal_toReal hA]
  have hs : HasSum (fun n ↦ Kallenberg.Internal.PointProcesses.poissonWeight r n * A.toReal ^ n)
      (Real.exp ((r : ℝ) * (A.toReal - 1))) := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * A.toReal)).mul_left
      (Real.exp (-(r : ℝ))) using 1
    · funext n
      simp only [Kallenberg.Internal.PointProcesses.poissonWeight, mul_pow]
      ring
    · simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
      congr 1
      ring
  calc
    ∑' n, ENNReal.ofReal (Kallenberg.Internal.PointProcesses.poissonWeight r n) * A ^ n =
        ∑' n, ENNReal.ofReal (Kallenberg.Internal.PointProcesses.poissonWeight r n * A.toReal ^ n) :=
      tsum_congr hterm
    _ = ENNReal.ofReal (∑' n, Kallenberg.Internal.PointProcesses.poissonWeight r n * A.toReal ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg
        (Kallenberg.Internal.PointProcesses.poissonWeight_nonneg _ _) (pow_nonneg A.toReal_nonneg _)) hs.summable).symm
    _ = _ := by rw [hs.tsum_eq]

/-- [kallenberg2021], Theorem 31.10 (ii): invariance of the reduced Palm law characterizes the
Poisson processes among mixed binomial processes. -/
theorem ae_map_sub_dirac_eq_map_iff_isPoissonProcess_of_isMixedBinomialProcess [StandardBorelSpace S]
    {lam : Measure S} [IsFiniteMeasure lam] (hlam : lam ≠ 0) {N : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ ((lam Set.univ)⁻¹ • lam) N P)
    {κ : Kernel S (BoundedlyFiniteMeasure S)}
    (hκ : IsPalmKernel κ lam ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) :
    (∀ᵐ s ∂lam, ((κ s).map fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S) - Measure.dirac s) =
      P.map ξ) ↔ IsPoissonProcess ξ lam P := by
  let ν := (lam Set.univ)⁻¹ • lam
  let r := P.map N
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure
  have hξrandom : IsRandomMeasure ξ P :=
    (Kallenberg.Internal.PointProcesses.ae_apply_univ_of_isMixedBinomialProcess hξ).2.toIsRandomMeasure
  have hlaw : P.map ξ = mixedBinomialLaw ν r := map_eq_mixedBinomialLaw hξ
  constructor
  · intro hred
    let q := (r.withDensity fun n ↦ (n : ℝ≥0∞) / lam Set.univ).map fun n ↦ n - 1
    have hPalm := (exists_isPalmKernel_and_map_sub_dirac_eq_mixedBinomialLaw hlam hξ).2 κ hκ
    have hqmix : mixedBinomialLaw ν q = mixedBinomialLaw ν r := by
      have : NeZero lam := ⟨hlam⟩
      obtain ⟨s, hs, hs'⟩ := (hPalm.and hred).exists
      exact hs.symm.trans (hs'.trans hlaw)
    have hq : q = r := by
      have h := congrArg (Measure.map fun μ : Measure S ↦ μ Set.univ) hqmix
      rw [map_apply_univ_mixedBinomialLaw, map_apply_univ_mixedBinomialLaw] at h
      refine Measure.ext_of_singleton fun n ↦ ?_
      have hn := congrArg (fun m : Measure ℝ≥0∞ ↦ m {(n : ℝ≥0∞)}) h
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (n : ℝ≥0∞)),
        Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (n : ℝ≥0∞))] at hn
      have hpre : (fun k : ℕ ↦ (k : ℝ≥0∞)) ⁻¹' {(n : ℝ≥0∞)} = {n} := by
        ext k
        simp
      rw [hpre] at hn
      exact hn
    have hr : r = poissonMeasure (lam Set.univ).toNNReal :=
      eq_poissonMeasure_of_withDensity_map_pred_eq r (lam Set.univ)
        (Measure.measure_univ_ne_zero.mpr hlam) (measure_ne_top _ _) hq
    refine Kallenberg.Internal.LevyProcesses.isPoissonProcess_of_laplace hξ.measurable fun f hf hfin ↦ ?_
    let A : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (ENNReal.expNeg (f s)) ∂ν
    let B : ℝ≥0∞ := ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂ν
    have hB_le : B ≤ 1 := by
      calc
        B ≤ ∫⁻ _ : S, (1 : ℝ≥0∞) ∂ν := lintegral_mono fun s ↦
          Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _
        _ = 1 := by rw [lintegral_one, hξ.isProbabilityMeasure.measure_univ]
    have hBtop : B ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hB_le
    have hmeasB : Measurable fun s : S ↦ ENNReal.oneSubExpNeg (f s) :=
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hf
    have hA : A = 1 - B := by
      calc
        A = ∫⁻ s, (1 - ENNReal.oneSubExpNeg (f s)) ∂ν := lintegral_congr fun s ↦ ofReal_expNeg_eq_one_sub_oneSubExpNeg _
        _ = 1 - B := by
          rw [lintegral_sub hmeasB hBtop (Eventually.of_forall fun s ↦
            Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _), lintegral_one,
            hξ.isProbabilityMeasure.measure_univ]
    have hAtop : A ≠ ∞ := by rw [hA]; exact ENNReal.sub_ne_top ENNReal.one_ne_top
    have hmeasExp : Measurable fun μ : Measure S ↦
        ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂μ)) :=
      ENNReal.measurable_ofReal.comp
        (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf))
    have hlamν : lam = (lam Set.univ) • ν := by
      ext A' hA'
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hlam) (measure_ne_top _ _), one_mul]
    have hlamInt : (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂lam) = (lam Set.univ) * B := by
      conv_lhs => rw [hlamν]
      rw [lintegral_smul_measure, smul_eq_mul]
    have hreal : ((lam Set.univ).toNNReal : ℝ) * (A.toReal - 1) =
        -(∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂lam).toReal := by
      rw [hlamInt, hA,
        ENNReal.toReal_sub_of_le hB_le ENNReal.one_ne_top,
        ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.coe_toNNReal_eq_toReal]
      simp only [ν, B]
      ring
    calc
      ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, f s ∂ξ ω) ∂P =
          ∫⁻ μ, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, f s ∂μ) ∂(P.map ξ) := by
        symm
        refine lintegral_map ?_ hξ.measurable
        simpa only [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg] using hmeasExp
      _ = ∫⁻ μ, ENNReal.ofReal (ENNReal.expNeg (∫⁻ s, f s ∂μ)) ∂(mixedBinomialLaw ν r) := by
        rw [hlaw]
        refine lintegral_congr fun μ ↦ Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _
      _ = ∫⁻ n, A ^ n ∂r := lintegral_expNeg_mixedBinomialLaw ν r hf
      _ = ENNReal.ofReal (Real.exp (((lam Set.univ).toNNReal : ℝ) * (A.toReal - 1))) := by
        rw [hr]
        exact lintegral_pow_poissonMeasure _ hAtop
      _ = Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂lam) := by
        rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_exp_of_ne_top hfin, ← hreal]
  · exact fun hPois ↦ ae_map_sub_dirac_eq_map_of_isPoissonProcess hξrandom hPois hκ

end Kallenberg.Internal.PalmMeasures
