/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationEmpiricalDistributions
public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Kallenberg.Internal.LargeDeviations.EmpiricalMeasureEntropy
public import Kallenberg.Internal.LargeDeviations.ContinuousTestFunctions
public import Kallenberg.Internal.LargeDeviations.DonskerVaradhanFormula
public import Kallenberg.Internal.LargeDeviations.EmpiricalExponentialTightness
public import Kallenberg.Internal.LargeDeviations.CumulantChangeOfMeasure
public import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Sanov's theorem

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.EmpiricalDistributions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-! ### Empirical distributions and finite vectors -/

/-- Extend a vector indexed by `Fin (n + 1)` to a sequence by repeating one of its terms. -/
private def extendFin {S : Type*} (n : ℕ) (z : Fin (n + 1) → S) : ℕ → S :=
  fun k => if hk : k < n + 1 then z ⟨k, hk⟩ else z 0

/-- The empirical distribution of the first `n + 1` terms of an extended vector is that of the
vector. -/
private lemma empiricalDistribution_extendFin {S : Type*} [MeasurableSpace S] (n : ℕ) (x : ℕ → S) :
    empiricalDistribution (extendFin n (fun i : Fin (n + 1) => x i)) n = empiricalDistribution x n := by
  apply empiricalDistribution_congr
  intro k hk
  have hk' : k < n + 1 := Finset.mem_range.1 hk
  simp [extendFin, hk']

/-- The empirical distribution of an extended vector is measurable. -/
private lemma measurable_empiricalDistribution_extendFin {S : Type*} [MeasurableSpace S] (n : ℕ) :
    Measurable (fun z : Fin (n + 1) → S => empiricalDistribution (extendFin n z) n) := by
  refine (measurable_empiricalDistribution n).comp ?_
  apply measurable_pi_iff.mpr
  intro k
  by_cases hk : k < n + 1
  · simp only [extendFin, hk]
    change Measurable (fun z : Fin (n + 1) → S => z ⟨k, hk⟩)
    exact measurable_pi_apply _
  · simp only [extendFin, hk]
    change Measurable (fun z : Fin (n + 1) → S => z 0)
    exact measurable_pi_apply _

/-! ### Weak topology on probability measures -/

/-- For a nonnegative bounded continuous function, the weak-dual evaluation is its real integral. -/
private lemma toWeakDualBCNN_coe_eq_integral {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] (ν : ProbabilityMeasure S) (f : S →ᵇ ℝ≥0) :
    ((ν.toWeakDualBCNN f : ℝ≥0) : ℝ) = ∫ s, (f s : ℝ) ∂(ν : Measure S) := by
  rw [ProbabilityMeasure.toWeakDualBCNN_apply]
  change (((∫⁻ s, (f s : ℝ≥0∞) ∂(ν : Measure S)).toNNReal : ℝ)) = _
  rw [ENNReal.coe_toNNReal_eq_toReal]
  have hf_meas : Measurable (fun s => (f s : ℝ)) := f.continuous.measurable.coe_nnreal_real
  obtain ⟨C, hC⟩ := f.bounded
  let x0 : S := Classical.choice (ProbabilityMeasure.nonempty ν)
  have hbound : ∀ s, ‖(f s : ℝ)‖ ≤ (f x0 : ℝ) + C := by
    intro s
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (f s : ℝ) from (f s).2)]
    have hd : dist (f s) (f x0) ≤ C := hC s x0
    have hd' : |(f s : ℝ) - (f x0 : ℝ)| ≤ C := by
      rw [← NNReal.dist_eq]
      exact hd
    have hle : (f s : ℝ) - (f x0 : ℝ) ≤ |(f s : ℝ) - (f x0 : ℝ)| := le_abs_self _
    linarith
  have hint : Integrable (fun s => (f s : ℝ)) (ν : Measure S) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable _ (ae_of_all _ hbound)
  have hnn : (fun _ : S => (0 : ℝ)) ≤ᵐ[(ν : Measure S)] (fun s => (f s : ℝ)) :=
    ae_of_all _ fun s => (f s).2
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn
  have hcongr : (∫⁻ s, ENNReal.ofReal (f s : ℝ) ∂(ν : Measure S)) =
      ∫⁻ s, (f s : ℝ≥0∞) ∂(ν : Measure S) := by
    apply lintegral_congr
    intro s
    exact ENNReal.ofReal_coe_nnreal
  rw [← hcongr, ← h, ENNReal.toReal_ofReal
    (show 0 ≤ ∫ s, (f s : ℝ) ∂(ν : Measure S) from integral_nonneg fun s => (f s).2)]

/-- A neighborhood of a probability measure in the weak topology contains a finite intersection of
sets defined by the integrals of nonnegative bounded continuous functions. -/
private lemma exists_finset_integral_nhds_subset {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [HasOuterApproxClosed S] [BorelSpace S] {ν : ProbabilityMeasure S}
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) (hνG : ν ∈ G) :
    ∃ (t : Finset (S →ᵇ ℝ≥0)) (δ : ℝ), 0 < δ ∧
      ∀ ν' : ProbabilityMeasure S,
        (∀ f ∈ t,
          |∫ s, (f s : ℝ) ∂(ν' : Measure S) - ∫ s, (f s : ℝ) ∂(ν : Measure S)| < δ) →
        ν' ∈ G := by
  let T : ProbabilityMeasure S → WeakDual ℝ≥0 (S →ᵇ ℝ≥0) := ProbabilityMeasure.toWeakDualBCNN
  have hT_emb : IsEmbedding T := by
    have h1 : IsEmbedding (ProbabilityMeasure.toFiniteMeasure : ProbabilityMeasure S → FiniteMeasure S) :=
      ProbabilityMeasure.toFiniteMeasure_isEmbedding S
    have h2 : IsEmbedding (FiniteMeasure.toWeakDualBCNN : FiniteMeasure S → WeakDual ℝ≥0 (S →ᵇ ℝ≥0)) :=
      FiniteMeasure.isEmbedding_toWeakDualBCNN S
    exact h2.comp h1
  have hcoe_emb : IsEmbedding (fun (x : WeakDual ℝ≥0 (S →ᵇ ℝ≥0)) (f : S →ᵇ ℝ≥0) => x f) := by
    let B := topDualPairing ℝ≥0 (S →ᵇ ℝ≥0)
    have h := WeakBilin.isEmbedding (B := B) ContinuousLinearMap.coe_injective
    change IsEmbedding (fun (x : WeakBilin B) (f : S →ᵇ ℝ≥0) => (B x) f)
    exact h
  let coeW : WeakDual ℝ≥0 (S →ᵇ ℝ≥0) → ((S →ᵇ ℝ≥0) → ℝ≥0) := fun x f => x f
  have hcomp_emb : IsEmbedding (coeW ∘ T) := hcoe_emb.comp hT_emb
  rw [hcomp_emb.isInducing.isOpen_iff] at hG
  rcases hG with ⟨W, hWopen, hWpre⟩
  let x0 : (S →ᵇ ℝ≥0) → ℝ≥0 := fun f => T ν f
  have hx0W : x0 ∈ W := by
    change ν ∈ (coeW ∘ T) ⁻¹' W
    rw [hWpre]
    exact hνG
  rcases isOpen_pi_iff.1 hWopen x0 hx0W with ⟨t, u, hu, hWsub⟩
  have hex : ∀ f : S →ᵇ ℝ≥0, f ∈ t → ∃ ε : ℝ, 0 < ε ∧
      ∀ y : ℝ≥0, |(y : ℝ) - (x0 f : ℝ)| < ε → y ∈ u f := by
    intro f hf
    have huopen : IsOpen (u f) := (hu f hf).1
    have hxmem : x0 f ∈ u f := (hu f hf).2
    have hval : IsInducing (Subtype.val : ℝ≥0 → ℝ) := IsInducing.subtypeVal
    rcases hval.isOpen_iff.1 huopen with ⟨U, hUopen, hUpre⟩
    have hxU : (x0 f : ℝ) ∈ U := by
      have : x0 f ∈ Subtype.val ⁻¹' U := by rwa [hUpre]
      exact this
    rcases Metric.isOpen_iff.1 hUopen (x0 f : ℝ) hxU with ⟨ε, hεpos, hεsub⟩
    refine ⟨ε, hεpos, fun y hy => ?_⟩
    have hyU : (y : ℝ) ∈ U :=
      hεsub (by simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy)
    have : y ∈ Subtype.val ⁻¹' U := hyU
    rwa [hUpre] at this
  classical
  let εf : (S →ᵇ ℝ≥0) → ℝ := fun f => if hf : f ∈ t then (hex f hf).choose else 1
  have hεf_pos : ∀ f ∈ t, 0 < εf f := by
    intro f hf
    simp only [εf, hf]
    exact (hex f hf).choose_spec.1
  have hεf_bound : ∀ f ∈ t, ∀ y : ℝ≥0, |(y : ℝ) - (x0 f : ℝ)| < εf f → y ∈ u f := by
    intro f hf y hy
    simp only [εf, hf] at hy ⊢
    exact (hex f hf).choose_spec.2 y hy
  by_cases ht : t.Nonempty
  · let δ : ℝ := t.inf' ht εf
    have hδpos : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro f hf
      exact hεf_pos f hf
    refine ⟨t, δ, hδpos, fun ν' hν' => ?_⟩
    have hmemW : (coeW ∘ T) ν' ∈ W := by
      refine hWsub ?_
      intro f hf
      have hlt : |∫ s, (f s : ℝ) ∂(ν' : Measure S) - ∫ s, (f s : ℝ) ∂(ν : Measure S)| < δ :=
        hν' f hf
      have hδle : δ ≤ εf f := Finset.inf'_le εf hf
      have hdiff : |((ν'.toWeakDualBCNN f : ℝ≥0) : ℝ) - ((ν.toWeakDualBCNN f : ℝ≥0) : ℝ)| < δ := by
        rw [toWeakDualBCNN_coe_eq_integral ν' f, toWeakDualBCNN_coe_eq_integral ν f]
        exact hlt
      exact hεf_bound f hf (ν'.toWeakDualBCNN f) (lt_of_lt_of_le hdiff hδle)
    have : ν' ∈ (coeW ∘ T) ⁻¹' W := hmemW
    rwa [hWpre] at this
  · have htempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    refine ⟨t, 1, one_pos, fun ν' _ => ?_⟩
    have hmemW : (coeW ∘ T) ν' ∈ W := by
      refine hWsub ?_
      intro f hf
      simp [htempty] at hf
    have : ν' ∈ (coeW ∘ T) ⁻¹' W := hmemW
    rwa [hWpre] at this

/-- For independent samples with law `ν`, the empirical distributions are eventually in any open
neighborhood of `ν`, almost surely. -/
private lemma eventually_empiricalDistribution_mem_of_isOpen {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] [HasOuterApproxClosed S] [BorelSpace S]
    {ν : ProbabilityMeasure S} {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) (hνG : ν ∈ G) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure S)),
      ∀ᶠ n : ℕ in atTop, empiricalDistribution x n ∈ G := by
  obtain ⟨t, δ, hδpos, hsub⟩ := exists_finset_integral_nhds_subset hG hνG
  let μν : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => (ν : Measure S))
  have hslln : ∀ f : S →ᵇ ℝ≥0,
      ∀ᵐ x ∂μν, Tendsto
        (fun n : ℕ => ∫ s, (f s : ℝ) ∂(empiricalDistribution x n : Measure S)) atTop
        (𝓝 (∫ s, (f s : ℝ) ∂(ν : Measure S))) := by
    intro f
    let g : S → ℝ := fun s => (f s : ℝ)
    have hg_meas : Measurable g := f.continuous.measurable.coe_nnreal_real
    obtain ⟨C, hC⟩ := f.bounded
    let x0 : S := Classical.choice (ProbabilityMeasure.nonempty ν)
    have hg_bound : ∀ s, ‖g s‖ ≤ (f x0 : ℝ) + C := by
      intro s
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (show (0 : ℝ) ≤ g s from (f s).2)]
      have hd : dist (f s) (f x0) ≤ C := hC s x0
      have hd' : |g s - g x0| ≤ C := by
        rw [← NNReal.dist_eq]
        exact hd
      have hle : g s - g x0 ≤ |g s - g x0| := le_abs_self _
      linarith
    have hint0 : Integrable (fun x : ℕ → S => g (x 0)) μν := by
      refine Integrable.of_bound ?_ ((f x0 : ℝ) + C) (ae_of_all _ fun x => hg_bound (x 0))
      exact (hg_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
    have hind : Pairwise fun i j : ℕ =>
        (fun x : ℕ → S => g (x i)) ⟂ᵢ[μν] (fun x : ℕ → S => g (x j)) := by
      have hiind : iIndepFun (fun (i : ℕ) (x : ℕ → S) => g (x i)) μν :=
        iIndepFun_infinitePi (P := fun _ : ℕ => (ν : Measure S))
          (X := fun (_ : ℕ) => g) (fun _ => hg_meas)
      exact fun i j hij => hiind.indepFun hij
    have hmp := fun i : ℕ => measurePreserving_eval_infinitePi (fun _ : ℕ => (ν : Measure S)) i
    have hident : ∀ i : ℕ, IdentDistrib (fun x : ℕ → S => g (x i))
        (fun x : ℕ → S => g (x 0)) μν μν := fun i =>
      IdentDistrib.comp (u := g)
        ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable,
          (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩ hg_meas
    have hint_eq : ∫ x : ℕ → S, g (x 0) ∂μν = ∫ s, g s ∂(ν : Measure S) := by
      have h := integral_map (μ := μν) (hmp 0).measurable.aemeasurable
        (f := g) hg_meas.aestronglyMeasurable
      rw [(hmp 0).map_eq] at h
      exact h.symm
    have hslln_real := strong_law_ae_real (μ := μν) (fun (i : ℕ) (x : ℕ → S) => g (x i)) hint0 hind hident
    rw [hint_eq] at hslln_real
    filter_upwards [hslln_real] with x hx
    have hx' := hx.comp (Filter.tendsto_add_atTop_nat 1)
    refine hx'.congr' ?_
    filter_upwards with n
    dsimp only [Function.comp_apply]
    rw [integral_empiricalDistribution hg_meas x n, Nat.cast_add, Nat.cast_one, div_eq_inv_mul, mul_comm]
  have hall : ∀ᵐ x ∂μν, ∀ f ∈ t,
      Tendsto (fun n : ℕ => ∫ s, (f s : ℝ) ∂(empiricalDistribution x n : Measure S)) atTop
        (𝓝 (∫ s, (f s : ℝ) ∂(ν : Measure S))) := by
    rw [Finset.eventually_all]
    exact fun f _ => hslln f
  filter_upwards [hall] with x hx
  have hev : ∀ᶠ n : ℕ in atTop, ∀ f ∈ t,
      |∫ s, (f s : ℝ) ∂(empiricalDistribution x n : Measure S) -
        ∫ s, (f s : ℝ) ∂(ν : Measure S)| < δ := by
    rw [Finset.eventually_all]
    intro f hf
    have hball : ∀ᶠ n : ℕ in atTop,
        dist (∫ s, (f s : ℝ) ∂(empiricalDistribution x n : Measure S))
          (∫ s, (f s : ℝ) ∂(ν : Measure S)) < δ :=
      (hx f hf).eventually (Metric.ball_mem_nhds _ hδpos)
    filter_upwards [hball] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [hev] with n hn
  exact hsub (empiricalDistribution x n) hn

/-! ### Lower bound at an open set -/

/-- The change-of-measure lower bound at an open set around a probability measure with finite
relative entropy. -/
private lemma neg_klDiv_le_liminf_log_empiricalDistribution {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [PolishSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S} {μ : Measure S}
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P) {G : Set (ProbabilityMeasure S)}
    (hG : IsOpen G) {ν : ProbabilityMeasure S} (hνG : ν ∈ G)
    (hνfin : klDiv (ν : Measure S) μ ≠ ∞) :
    -((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map fun ω => empiricalDistribution (fun k => ξ k ω) n) G)) atTop := by
  have hBorel : BorelSpace (ProbabilityMeasure S) := borelSpace_probabilityMeasure
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_law_of_iIndepFun hξ (hμ 0)
  have hξmeas : ∀ k, AEMeasurable (ξ k) P := fun k => (hμ k).aemeasurable
  have hfin := klDiv_ne_top_iff.mp hνfin
  have h_ac : (ν : Measure S) ≪ μ := hfin.1
  have h_int : Integrable (llr (ν : Measure S) μ) (ν : Measure S) := hfin.2
  let g : S → ℝ≥0 := fun s => ((ν : Measure S).rnDeriv μ s).toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv (ν : Measure S) μ).ennreal_toNNReal
  have hν_eq : (ν : Measure S) = μ.withDensity fun s => (g s : ℝ≥0∞) := by
    symm
    calc μ.withDensity (fun s => (g s : ℝ≥0∞))
        = μ.withDensity ((ν : Measure S).rnDeriv μ) := by
            refine withDensity_congr_ae ?_
            filter_upwards [Measure.rnDeriv_lt_top (ν : Measure S) μ] with s hs
            change (((∂(ν : Measure S)/∂μ) s).toNNReal : ℝ≥0∞) = (∂(ν : Measure S)/∂μ) s
            exact ENNReal.coe_toNNReal (ne_of_lt hs)
      _ = (ν : Measure S) := Measure.withDensity_rnDeriv_eq (ν : Measure S) μ h_ac
  have hlog_eq : (fun s => Real.log (g s)) =ᵐ[(ν : Measure S)] llr (ν : Measure S) μ := by
    refine ae_of_all _ fun s => ?_
    simp only [g, llr_def, ENNReal.coe_toNNReal_eq_toReal]
  have hlog_int : Integrable (fun s => Real.log (g s)) (ν : Measure S) :=
    h_int.congr hlog_eq.symm
  have hint_log : ∫ s, Real.log (g s) ∂(ν : Measure S) = (klDiv (ν : Measure S) μ).toReal := by
    rw [integral_congr_ae hlog_eq, toReal_klDiv_of_measure_eq h_ac (by simp)]
  let A : ∀ n : ℕ, Set (Fin (n + 1) → S) := fun n =>
    {z | empiricalDistribution (extendFin n z) n ∈ G}
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    exact hG.measurableSet.preimage (measurable_empiricalDistribution_extendFin n)
  have hAν : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => (ν : Measure S)),
      ∀ᶠ n : ℕ in atTop, (fun i : Fin (n + 1) => x i) ∈ A n := by
    filter_upwards [eventually_empiricalDistribution_mem_of_isOpen hG hνG] with x hx
    filter_upwards [hx] with n hn
    change empiricalDistribution (extendFin n (fun i : Fin (n + 1) => x i)) n ∈ G
    rwa [empiricalDistribution_extendFin n x]
  have hkey := neg_integral_log_le_liminf_log_measure_succ (S := S) (μ := μ) (ν := (ν : Measure S))
    (g := g) (hξ := hξ) (hμ := hμ) (hg := hg) (hν := hν_eq) (hlog := hlog_int)
    (A := A) (hA := hA) (hAν := hAν)
  have hleft : ((-∫ s, Real.log (g s) ∂(ν : Measure S) : ℝ) : EReal) =
      -((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) := by
    rw [hint_log]
    have hcoe : ((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) =
        (((klDiv (ν : Measure S) μ).toReal : ℝ) : EReal) :=
      (EReal.coe_ennreal_toReal hνfin).symm
    rw [hcoe, ← EReal.coe_neg]
  have hmeasure_eq : ∀ n : ℕ, P {ω | (fun i : Fin (n + 1) => ξ i ω) ∈ A n} =
      (P.map fun ω => empiricalDistribution (fun k => ξ k ω) n) G := by
    intro n
    rw [Measure.map_apply_of_aemeasurable (aemeasurable_empiricalDistribution hξmeas n)
      hG.measurableSet]
    congr 1
    ext ω
    change (empiricalDistribution (extendFin n (fun i : Fin (n + 1) => ξ i ω)) n ∈ G) ↔
      (empiricalDistribution (fun k => ξ k ω) n ∈ G)
    rw [empiricalDistribution_extendFin n (fun k => ξ k ω)]
  rw [hleft] at hkey
  simpa only [hmeasure_eq] using hkey

/-! ### Upper bound on compact sets -/

/-- The Chernoff upper bound on compact sets for the empirical distributions, using the
Legendre–Fenchel representation of the rate. -/
private lemma limsup_log_empiricalDistribution_le_of_isCompact {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [PolishSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    {μ : Measure S} (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    (hleg : ∀ ν : ProbabilityMeasure S,
      legendreFenchel (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) => ∫ s, f s ∂(ν : Measure S))
          (fun f => cumulantFunctional μ f) ν = ((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal))
    {K : Set (ProbabilityMeasure S)} (hK : IsCompact K) :
    limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map fun ω => empiricalDistribution (fun k => ξ k ω) n) K)) atTop ≤
      -((⨅ ν ∈ K, klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) := by
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let μn : ℕ → Measure (ProbabilityMeasure S) := fun n =>
    P.map fun ω => empiricalDistribution (fun k => ξ k ω) n
  let I : ProbabilityMeasure S → ℝ≥0∞ := fun ν => klDiv (ν : Measure S) μ
  let m : ℝ≥0∞ := ⨅ ν ∈ K, I ν
  have hBorel : BorelSpace (ProbabilityMeasure S) := borelSpace_probabilityMeasure
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_law_of_iIndepFun hξ (hμ 0)
  have hξmeas : ∀ k, AEMeasurable (ξ k) P := fun k => (hμ k).aemeasurable
  have hε : Tendsto ε atTop (𝓝[>] 0) := by
    have hshift : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
      tendsto_inv_natCast_nhdsGT_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hfun : (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) = ε := by
      funext n
      simp [ε, Nat.cast_add, Nat.cast_one]
    rwa [hfun] at hshift
  change limsup (fun n : ℕ => (ε n : EReal) * ENNReal.log (μn n K)) atTop ≤
    -((m : ℝ≥0∞) : EReal)
  refine EReal.le_of_forall_lt_iff_le.1 ?_
  intro z hz
  set r : ℝ := -z with hr
  have hr_lt_m : (r : EReal) < ((m : ℝ≥0∞) : EReal) := by
    have h := (EReal.neg_lt_neg_iff (a := (z : EReal))
      (b := -((m : ℝ≥0∞) : EReal))).2 hz
    have h' : ((-z : ℝ) : EReal) < ((m : ℝ≥0∞) : EReal) := by
      simpa [EReal.coe_neg] using h
    simpa [r] using h'
  by_cases hKne : K.Nonempty
  · have hcov : ∀ ν₀ : {ν : ProbabilityMeasure S // ν ∈ K},
        ∃ (U : Set (ProbabilityMeasure S)) (f : S →ᵇ ℝ),
          IsOpen U ∧ (ν₀ : ProbabilityMeasure S) ∈ U ∧
            ∀ n : ℕ, μn n U ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) := by
      intro ν₀
      let ν : ProbabilityMeasure S := ν₀.1
      have hm_le : m ≤ I ν := by
        change (⨅ ν ∈ K, I ν) ≤ I ν₀.1
        exact iInf₂_le ν₀.1 ν₀.2
      have hr_lt_I : (r : EReal) < ((I ν : ℝ≥0∞) : EReal) :=
        hr_lt_m.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hm_le)
      have hlegν : legendreFenchel
          (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) => ∫ s, f s ∂(ν : Measure S))
          (fun f => cumulantFunctional μ f) ν = ((I ν : ℝ≥0∞) : EReal) := by
        simpa [I] using hleg ν
      rw [legendreFenchel] at hlegν
      have hlt_sup : (r : EReal) <
          ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂(ν : Measure S) : ℝ) : EReal) - cumulantFunctional μ f := by
        rw [hlegν]
        exact hr_lt_I
      obtain ⟨f, hf⟩ := (lt_iSup_iff (a := (r : EReal))
        (f := fun f : S →ᵇ ℝ => ((∫ s, f s ∂(ν : Measure S) : ℝ) : EReal) - cumulantFunctional μ f)).1 hlt_sup
      have hf_bound : ∀ s, |f s| ≤ ‖f‖ := fun s => by
        rw [← Real.norm_eq_abs]
        exact f.norm_coe_le_norm s
      have hcf : cumulantFunctional μ f = ((Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) :=
        cumulantFunctional_eq_log_integral_exp μ f.continuous.measurable ⟨‖f‖, hf_bound⟩
      let L : ℝ := Real.log (∫ s, Real.exp (f s) ∂μ)
      have hf_real : r + L < ∫ s, f s ∂(ν : Measure S) := by
        have hf' : (r : EReal) < ((∫ s, f s ∂(ν : Measure S) - L : ℝ) : EReal) := by
          rw [hcf] at hf
          simpa only [EReal.coe_sub] using hf
        have : r < ∫ s, f s ∂(ν : Measure S) - L := EReal.coe_lt_coe_iff.1 hf'
        linarith
      let U : Set (ProbabilityMeasure S) :=
        {ν' | r + L < ∫ s, f s ∂(ν' : Measure S)}
      have hUopen : IsOpen U :=
        isOpen_lt continuous_const (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)
      have hνU : ν ∈ U := hf_real
      have hbound : ∀ n : ℕ, μn n U ≤ ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) := by
        intro n
        have hmap : μn n U = P {ω | empiricalDistribution (fun k => ξ k ω) n ∈ U} := by
          exact Measure.map_apply_of_aemeasurable (aemeasurable_empiricalDistribution hξmeas n)
            hUopen.measurableSet
        have hsubset : {ω | empiricalDistribution (fun k => ξ k ω) n ∈ U} ⊆
            {ω | ((n + 1 : ℕ) : ℝ) * (r + L) ≤
              ∑ k ∈ Finset.range (n + 1), f (ξ k ω)} := by
          intro ω hω
          have hω' : r + L <
              ∫ s, f s ∂(empiricalDistribution (fun k => ξ k ω) n : Measure S) := hω
          rw [integral_empiricalDistribution f.continuous.measurable
            (fun k => ξ k ω) n] at hω'
          have hNpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hmul := mul_lt_mul_of_pos_left hω' hNpos
          rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at hmul
          rw [Set.mem_ofPred_eq, Nat.cast_add_one]
          exact hmul.le
        calc μn n U = P {ω | empiricalDistribution (fun k => ξ k ω) n ∈ U} := hmap
          _ ≤ P {ω | ((n + 1 : ℕ) : ℝ) * (r + L) ≤
              ∑ k ∈ Finset.range (n + 1), f (ξ k ω)} := measure_mono hsubset
          _ ≤ ENNReal.ofReal (Real.exp ((n + 1 : ℕ) * (L - (r + L)))) :=
              measure_le_sum_le_exp hξ hμ f.continuous.measurable hcf.le (r + L) (n + 1)
          _ = ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) := by
              rw [Nat.cast_add_one]
              congr 2
              ring
      exact ⟨U, f, hUopen, hνU, hbound⟩
    choose U f hUopen hνU hbound using hcov
    have hcover : K ⊆ ⋃ ν₀ : {ν : ProbabilityMeasure S // ν ∈ K}, U ν₀ := by
      intro ν hν
      exact Set.mem_iUnion.2 ⟨⟨ν, hν⟩, hνU ⟨ν, hν⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun ν₀ : {ν : ProbabilityMeasure S // ν ∈ K} => U ν₀)
      (fun ν₀ => hUopen ν₀) hcover
    have hKbound : ∀ n : ℕ, μn n K ≤
        (t.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) := by
      intro n
      calc μn n K
          ≤ μn n (⋃ ν₀ ∈ t, U ν₀) := measure_mono ht
        _ ≤ ∑ ν₀ ∈ t, μn n (U ν₀) := measure_biUnion_finset_le t (fun ν₀ => U ν₀)
        _ ≤ ∑ _ν₀ ∈ t, ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) :=
            Finset.sum_le_sum fun ν₀ _ => hbound ν₀ n
        _ = (t.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-((n : ℝ) + 1) * r)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    let C : ℝ≥0∞ := (t.card : ℝ≥0∞)
    have hC : C ≠ ∞ := by
      simp [C]
    have hevent : ∀ᶠ n : ℕ in atTop,
        μn n K ≤ C * ENNReal.ofReal (Real.exp ((-r) / ε n)) := by
      refine Eventually.of_forall fun n => ?_
      refine (hKbound n).trans_eq ?_
      have hexp : -((n : ℝ) + 1) * r = (-r) / ε n := by
        rw [show ε n = ((n : ℝ) + 1)⁻¹ from rfl, div_eq_mul_inv, inv_inv]
        ring
      rw [hexp]
    have hlim := limsup_mul_log_le_of_eventually_le (a := fun n : ℕ => μn n K) hε hC hevent
    have hz_eq : ((-r : ℝ) : EReal) = (z : EReal) := by
      simp [r]
    simpa [hz_eq] using hlim
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    have hzero : ∀ n : ℕ, μn n K = 0 := by
      intro n
      simp [μn, hKempty]
    have hL : limsup (fun n : ℕ => (ε n : EReal) * ENNReal.log (μn n K)) atTop = ⊥ := by
      have hfun : (fun n : ℕ => (ε n : EReal) * ENNReal.log (μn n K)) =
          fun n : ℕ => (ε n : EReal) * ENNReal.log 0 := by
        funext n
        rw [hzero n]
      rw [hfun]
      exact limsup_mul_log_zero hε
    rw [hL]
    exact bot_le

/-! ### Legendre–Fenchel representation and lower semicontinuity -/

/-- The relative entropy is the Legendre–Fenchel transform of the cumulant functional over bounded
continuous test functions. -/
private lemma legendreFenchel_cumulantFunctional_eq_klDiv {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [MetrizableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure S) :
    legendreFenchel (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) => ∫ s, f s ∂(ν : Measure S))
      (fun f => cumulantFunctional μ f) ν = ((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) := by
  rw [legendreFenchel]
  exact (iSup_boundedContinuousFunction_eq_iSup_measurable μ (ν : Measure S)).trans
    (iSup_measurable_eq_klDiv μ (ν : Measure S))

/-- Relative entropy with respect to a fixed probability measure is lower semicontinuous in the
weak topology on probability measures. -/
private lemma lowerSemicontinuous_klDiv_probabilityMeasure {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [MetrizableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] :
    LowerSemicontinuous (fun ν : ProbabilityMeasure S => klDiv (ν : Measure S) μ) := by
  let I : ProbabilityMeasure S → ℝ≥0∞ := fun ν => klDiv (ν : Measure S) μ
  let IE : ProbabilityMeasure S → EReal := fun ν => ((I ν : ℝ≥0∞) : EReal)
  have hIE : LowerSemicontinuous IE := by
    have hfun : IE = fun ν : ProbabilityMeasure S =>
        ⨆ f : S →ᵇ ℝ, ((∫ s, f s ∂(ν : Measure S) : ℝ) : EReal) - cumulantFunctional μ f := by
      funext ν
      exact (legendreFenchel_cumulantFunctional_eq_klDiv ν).symm
    rw [hfun]
    apply lowerSemicontinuous_iSup
    intro f
    have hf_bound : ∀ s, |f s| ≤ ‖f‖ := fun s => by
      rw [← Real.norm_eq_abs]
      exact f.norm_coe_le_norm s
    have hcf : cumulantFunctional μ f = ((Real.log (∫ s, Real.exp (f s) ∂μ) : ℝ) : EReal) :=
      cumulantFunctional_eq_log_integral_exp μ f.continuous.measurable ⟨‖f‖, hf_bound⟩
    have hcont : Continuous (fun ν : ProbabilityMeasure S =>
        ((∫ s, f s ∂(ν : Measure S) : ℝ) : EReal) - cumulantFunctional μ f) := by
      rw [hcf]
      have h1 : Continuous (fun ν : ProbabilityMeasure S => ∫ s, f s ∂(ν : Measure S)) :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
      have h2 : Continuous (fun ν : ProbabilityMeasure S =>
          ∫ s, f s ∂(ν : Measure S) - Real.log (∫ s, Real.exp (f s) ∂μ)) :=
        h1.sub continuous_const
      convert continuous_coe_real_ereal.comp h2 using 1
      ext ν
      simp only [Function.comp_apply, EReal.coe_sub]
    exact hcont.lowerSemicontinuous
  have hcomp : LowerSemicontinuous (EReal.toENNReal ∘ IE) :=
    EReal.continuous_toENNReal.comp_lowerSemicontinuous hIE
      (fun _ _ h => EReal.toENNReal_le_toENNReal h)
  simpa [I, IE, Function.comp_def] using hcomp

/-- The lower bound of the weak large deviation principle for open sets. -/
private lemma neg_iInf_klDiv_le_liminf_log_empiricalDistribution {S Ω : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [PolishSpace S] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    {μ : Measure S} (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P)
    {G : Set (ProbabilityMeasure S)} (hG : IsOpen G) :
    -((⨅ ν ∈ G, klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log ((P.map fun ω => empiricalDistribution (fun k => ξ k ω) n) G)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 ?_
  intro z hz
  by_cases hGne : G.Nonempty
  · let I : ProbabilityMeasure S → ℝ≥0∞ := fun ν => klDiv (ν : Measure S) μ
    let m : ℝ≥0∞ := ⨅ ν ∈ G, I ν
    have hz' : (z : EReal) < -((m : ℝ≥0∞) : EReal) := by simpa [I, m] using hz
    have hm_lt_a : ((m : ℝ≥0∞) : EReal) < ((-z : ℝ) : EReal) := by
      have h := (EReal.neg_lt_neg_iff (a := -((m : ℝ≥0∞) : EReal))
        (b := (z : EReal))).2 hz'
      simpa [EReal.coe_neg] using h
    have ha_pos : 0 < -z := by
      have h0 : (0 : EReal) ≤ ((m : ℝ≥0∞) : EReal) := EReal.coe_ennreal_nonneg _
      have hpos : (0 : EReal) < ((-z : ℝ) : EReal) := lt_of_le_of_lt h0 hm_lt_a
      exact EReal.coe_lt_coe_iff.1 hpos
    let b : ℝ≥0∞ := ENNReal.ofReal (-z)
    have hb_coe : (b : EReal) = ((-z : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left ha_pos.le]
    have hm_lt_b : (⨅ ν ∈ G, I ν) < b := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, hb_coe]
      exact hm_lt_a
    let G' := {ν : ProbabilityMeasure S // ν ∈ G}
    have hG'ne : Nonempty G' := ⟨⟨hGne.some, hGne.some_mem⟩⟩
    have hlt_sub : (⨅ ν : G', I ν) < b := by
      simpa [G', iInf_subtype] using hm_lt_b
    have hbdd : BddBelow (Set.range fun ν : G' => I ν) :=
      ⟨0, by rintro _ ⟨x, rfl⟩; exact zero_le⟩
    obtain ⟨ν₀, hν₀lt⟩ := (ciInf_lt_iff (f := fun ν : G' => I ν) hbdd).1 hlt_sub
    have hν₀fin : klDiv (ν₀.1 : Measure S) μ ≠ ∞ := by
      exact ne_top_of_lt hν₀lt
    have hI_lt : ((I ν₀.1 : ℝ≥0∞) : EReal) < ((-z : ℝ) : EReal) := by
      rw [← hb_coe]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hν₀lt
    have hz_lt : (z : EReal) < -((I ν₀.1 : ℝ≥0∞) : EReal) := by
      have h := (EReal.neg_lt_neg_iff (a := ((-z : ℝ) : EReal))
        (b := ((I ν₀.1 : ℝ≥0∞) : EReal))).2 hI_lt
      simpa [EReal.coe_neg] using h
    have hlow := neg_klDiv_le_liminf_log_empiricalDistribution (S := S) (Ω := Ω) (P := P) (ξ := ξ) (μ := μ)
      hξ hμ hG ν₀.2 hν₀fin
    exact hz_lt.le.trans hlow
  · exfalso
    have hGempty : G = ∅ := Set.not_nonempty_iff_eq_empty.mp hGne
    simp [hGempty] at hz

/-! ### Sanov's theorem -/

section Sanov

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {Ω : Type*}
  {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S} {μ : Measure S}

/-- [kallenberg2021], Theorem 24.15 (Sanov): let `ξ 0, ξ 1, …` be independent random elements with
law `μ` in a Polish space. Then their empirical distributions satisfy the large deviation principle
in the space of probability measures, for the weak topology, with the good rate `ν ↦ H(ν | μ)`,
which is also the transform `Λ*(ν) = sup_f (ν f - Λ(f))` of `Λ(f) = log μ(exp f)`, for `f` bounded
and continuous. The `n`-th empirical distribution is that of `n + 1` variables, and the speed is
`1 / (n + 1)`. -/
theorem hasLargeDeviationPrinciple_empiricalDistribution [PolishSpace S] (hξ : iIndepFun ξ P)
    (hμ : ∀ n, HasLaw (ξ n) μ P) :
    HasLargeDeviationPrinciple (fun n ↦ P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n)
        (fun n ↦ ((n : ℝ) + 1)⁻¹) atTop (fun ν : ProbabilityMeasure S ↦ klDiv (ν : Measure S) μ) ∧
      (IsGoodRateFunction fun ν : ProbabilityMeasure S ↦ klDiv (ν : Measure S) μ) ∧
      ∀ ν : ProbabilityMeasure S,
        legendreFenchel (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) ↦ ∫ s, f s ∂(ν : Measure S))
            (fun f ↦ cumulantFunctional μ f) ν =
          ((klDiv (ν : Measure S) μ : ℝ≥0∞) : EReal) := by
  have hBorel : BorelSpace (ProbabilityMeasure S) := borelSpace_probabilityMeasure
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_law_of_iIndepFun hξ (hμ 0)
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  let μn : ℕ → Measure (ProbabilityMeasure S) := fun n =>
    P.map fun ω => empiricalDistribution (fun k => ξ k ω) n
  let I : ProbabilityMeasure S → ℝ≥0∞ := fun ν => klDiv (ν : Measure S) μ
  have hleg : ∀ ν : ProbabilityMeasure S,
      legendreFenchel (fun (f : S →ᵇ ℝ) (ν : ProbabilityMeasure S) => ∫ s, f s ∂(ν : Measure S))
          (fun f => cumulantFunctional μ f) ν = ((I ν : ℝ≥0∞) : EReal) := by
    intro ν
    exact legendreFenchel_cumulantFunctional_eq_klDiv ν
  have hI_lsc : LowerSemicontinuous I := lowerSemicontinuous_klDiv_probabilityMeasure
  have hε : Tendsto ε atTop (𝓝[>] 0) := by
    have hshift : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝[>] 0) :=
      tendsto_inv_natCast_nhdsGT_zero.comp (Filter.tendsto_add_atTop_nat 1)
    have hfun : (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) = ε := by
      funext n
      simp [ε, Nat.cast_add, Nat.cast_one]
    rwa [hfun] at hshift
  have hweak : HasWeakLargeDeviationPrinciple μn ε atTop I := by
    refine ⟨hε, ?_, ?_⟩
    · intro G hG
      have h := neg_iInf_klDiv_le_liminf_log_empiricalDistribution (S := S) (Ω := Ω) (P := P) (ξ := ξ) (μ := μ)
        hξ hμ hG
      simpa [ε, μn, I] using h
    · intro K hK
      have h := limsup_log_empiricalDistribution_le_of_isCompact (S := S) (Ω := Ω) (P := P) (ξ := ξ) (μ := μ)
        hξ hμ (fun ν => by simpa [I] using hleg ν) hK
      simpa [ε, μn, I] using h
  have htight : IsExponentiallyTight μn ε atTop := by
    have h := isExponentiallyTight_empiricalDistribution (S := S) (Ω := Ω) (P := P)
      (ξ := ξ) (μ := μ) hξ hμ
    simpa [ε, μn] using h
  have hgood_full := isGoodRateFunction_and_hasLargeDeviationPrinciple_of_weak_of_isExponentiallyTight
    (S := ProbabilityMeasure S) (μ := μn) (ε := ε) (l := atTop) (I := I) hI_lsc hweak htight
  refine ⟨?_, ?_, ?_⟩
  · simpa [ε, μn, I] using hgood_full.2
  · simpa [ε, μn, I] using hgood_full.1
  · intro ν
    simpa [I] using hleg ν

end Sanov

end Kallenberg.Internal.LargeDeviations
