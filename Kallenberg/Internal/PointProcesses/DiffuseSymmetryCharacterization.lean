/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.Atomless
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.SymmetricUnder
public import Kallenberg.Internal.PointProcesses.SimpleSymmetryCharacterization
public import Mathlib.Logic.Equiv.Finset

/-! # Auxiliary results ([kallenberg2021], 15.14 (ii))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.PointProcesses

/-! ### Scalar multiples and extraction of the scalar -/

/-- The set of scalar multiples of a nonzero measure is measurable in `Measure S`. -/
private lemma measurableSet_scalarMultiples {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {μ : Measure S} [μ.IsBoundedlyFinite] (hμ : μ ≠ 0) :
    MeasurableSet {m : Measure S | ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • μ} := by
  classical
  obtain ⟨n0, hn0⟩ := exists_localized_seq_positive (S := S) hμ
  let K : Set S := LocalizedSpace.seq S n0
  have hKm : MeasurableSet K := LocalizedSpace.measurableSet_seq n0
  have hKb : Bornology.IsBounded K := LocalizedSpace.isBounded_seq n0
  have hKpos : 0 < μ K := hn0
  have hKfin : μ K < ∞ := ‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded hKb
  have hK0 : 0 < (μ K).toNNReal := ENNReal.toNNReal_pos hKpos.ne' hKfin.ne
  let baseIdx : ℕ → ℕ ⊕ ℕ := fun n => if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  let base : ℕ → Set S := fun n =>
    match baseIdx n with
    | Sum.inl k => MeasurableSpace.natGeneratingSequence S k
    | Sum.inr k => LocalizedSpace.seq S k
  have hbase_meas : ∀ n, MeasurableSet (base n) := by
    intro n
    dsimp [base, baseIdx]
    split_ifs
    · exact MeasurableSpace.measurableSet_natGeneratingSequence _
    · exact LocalizedSpace.measurableSet_seq _
  have : Countable (Finset ℕ) := inferInstance
  obtain ⟨e, he⟩ := (Set.countable_univ (α := Finset ℕ)).exists_eq_range ⟨∅, Set.mem_univ _⟩
  have he_surj : ∀ F : Finset ℕ, ∃ n, e n = F := by
    intro F
    have hmem : F ∈ Set.range e := by rw [← he]; exact Set.mem_univ F
    exact Set.mem_range.mp hmem
  let C : ℕ → Set S := fun n => ⋂ i ∈ e n, base i
  have hCmeas : ∀ n, MeasurableSet (C n) := fun n =>
    Finset.measurableSet_biInter (e n) (fun i _ => hbase_meas i)
  have hbase_mem_C : ∀ j, ∃ n, C n = base j := by
    intro j
    obtain ⟨n, hn⟩ := he_surj {j}
    refine ⟨n, ?_⟩
    simp [C, hn]
  have hseq_mem_C : ∀ j, ∃ n, C n = LocalizedSpace.seq S j := by
    intro j
    obtain ⟨n, hn⟩ := hbase_mem_C (2 * j + 1)
    refine ⟨n, ?_⟩
    rw [hn]
    have hev : ¬ Even (2 * j + 1) := by
      rintro ⟨k, hk⟩
      omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp [base, baseIdx, hev, hdiv]
  have hK_mem_C : ∃ n, C n = K := by
    obtain ⟨n, hn⟩ := hseq_mem_C n0
    exact ⟨n, by simpa [K] using hn⟩
  have hCpi : IsPiSystem (Set.range C) := by
    rintro s ⟨m, rfl⟩ t ⟨n, rfl⟩ -
    obtain ⟨k, hk⟩ := he_surj (e m ∪ e n)
    refine ⟨k, ?_⟩
    ext x
    simp only [C, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, or_imp, forall_and, hk]
  have hCgen : MeasurableSpace.generateFrom (Set.range C) = (inferInstance : MeasurableSpace S) := by
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_le (by
        rintro s ⟨n, rfl⟩
        exact hCmeas n)
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence S]
      refine MeasurableSpace.generateFrom_mono ?_
      intro s hs
      obtain ⟨j, rfl⟩ := hs
      obtain ⟨n, hn⟩ := hbase_mem_C (2 * j)
      refine ⟨n, ?_⟩
      rw [hn]
      have hev : Even (2 * j) := ⟨j, by ring⟩
      have hdiv : (2 * j) / 2 = j := by omega
      simp [base, baseIdx, hev, hdiv]
  let α : Measure S → ℝ≥0 := fun m => (m K).toNNReal / (μ K).toNNReal
  have hα_meas : Measurable α :=
    (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe hKm)).div_const _
  let A : Set (Measure S) := {m | ∀ n, m (C n) = (α m : ℝ≥0∞) * μ (C n)}
  have hA_meas : MeasurableSet A := by
    have hAeq : A = ⋂ n, {m : Measure S | m (C n) = (α m : ℝ≥0∞) * μ (C n)} := by
      ext m; simp [A]
    rw [hAeq]
    refine MeasurableSet.iInter fun n => ?_
    have h1 : Measurable fun m : Measure S => m (C n) := Measure.measurable_coe (hCmeas n)
    have h2 : Measurable fun m : Measure S => (α m : ℝ≥0∞) * μ (C n) :=
      (measurable_coe_nnreal_ennreal.comp hα_meas).mul_const _
    exact measurableSet_eq_fun h1 h2
  have hAiff : ∀ m : Measure S, m ∈ A ↔ ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • μ := by
    intro m
    constructor
    · intro hmem
      let c : ℝ≥0 := α m
      have hm_eq : (c : ℝ≥0∞) • μ = m := by
        refine Measure.ext_of_generateFrom_of_iUnion (Set.range C) (fun i => LocalizedSpace.seq S i)
          hCgen.symm hCpi LocalizedSpace.iUnion_seq ?_ ?_ ?_
        · intro i
          obtain ⟨n, hn⟩ := hseq_mem_C i
          exact ⟨n, hn⟩
        · intro i
          rw [Measure.smul_apply, smul_eq_mul]
          exact (ENNReal.mul_lt_top ENNReal.coe_lt_top
            (‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded
              (LocalizedSpace.isBounded_seq i))).ne
        · intro s hs
          obtain ⟨n, rfl⟩ := hs
          rw [Measure.smul_apply, smul_eq_mul]
          exact (hmem n).symm
      exact ⟨c, hm_eq.symm⟩
    · rintro ⟨c, rfl⟩
      intro n
      have hαc : α ((c : ℝ≥0∞) • μ) = c := by
        dsimp [α]
        rw [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, mul_comm c (μ K).toNNReal]
        exact mul_div_cancel_left₀ c hK0.ne'
      rw [Measure.smul_apply, smul_eq_mul, hαc]
  have hEq : {m : Measure S | ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • μ} = A := by
    ext m
    exact (hAiff m).symm
  rw [hEq]
  exact hA_meas

private lemma exists_measurable_scalar_of_ae_mem {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] (hξ : IsRandomMeasure ξ P) (hμ : μ ≠ 0)
    (h : ∀ᵐ ω ∂P, ∃ c : ℝ≥0, ξ ω = (c : ℝ≥0∞) • μ) :
    ∃ α : Ω → ℝ≥0, Measurable α ∧ ∀ᵐ ω ∂P, ξ ω = (α ω : ℝ≥0∞) • μ := by
  obtain ⟨n0, hn0⟩ := exists_localized_seq_positive (S := S) hμ
  let K : Set S := LocalizedSpace.seq S n0
  have hKm : MeasurableSet K := LocalizedSpace.measurableSet_seq n0
  have hKb : Bornology.IsBounded K := LocalizedSpace.isBounded_seq n0
  have hKpos : 0 < μ K := hn0
  have hKfin : μ K < ∞ := ‹μ.IsBoundedlyFinite›.measure_lt_top_of_isBounded hKb
  have hK0 : 0 < (μ K).toNNReal := ENNReal.toNNReal_pos hKpos.ne' hKfin.ne
  let α : Ω → ℝ≥0 := fun ω => (ξ ω K).toNNReal / (μ K).toNNReal
  refine ⟨α, ?_, ?_⟩
  · exact (ENNReal.measurable_toNNReal.comp ((Measure.measurable_coe hKm).comp hξ.measurable)).div_const _
  · filter_upwards [h] with ω ⟨c, hc⟩
    rw [hc]
    have hαc : α ω = c := by
      dsimp [α]
      rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe,
        mul_comm c (μ K).toNNReal]
      exact mul_div_cancel_left₀ c hK0.ne'
    rw [hαc]

/-! ### Pulling back and pushing forward almost-sure statements -/

private lemma ae_of_ae_comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {s : Set Ω} (hs : MeasurableSet s)
    (h : ∀ᵐ ω ∂P', π ω ∈ s) : ∀ᵐ ω ∂P, ω ∈ s := by
  rw [← hπ.map_eq]
  exact (ae_map_iff hπ.measurable.aemeasurable hs).2 h

private lemma ae_comp_of_ae_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {s : Set Ω} (hs : MeasurableSet s)
    (h : ∀ᵐ ω ∂P, ω ∈ s) : ∀ᵐ ω ∂P', π ω ∈ s := by
  rw [← hπ.map_eq] at h
  exact (ae_map_iff hπ.measurable.aemeasurable hs).1 h

/-! ### Mapping a Poisson process and a Cox process -/

private lemma poissonKernel_map_measurable {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {f : S → S} (hf : Measurable f) {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) (hμf : (μ.map f).IsBoundedlyFinite) :
    (poissonKernel S μ).map (fun m : Measure S => m.map f) = poissonKernel S (μ.map f) := by
  have : SigmaFinite (μ.map f) := Measure.sigmaFinite_of_isBoundedlyFinite (μ.map f)
  have hprob1 : IsProbabilityMeasure (poissonKernel S μ) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel.isProbabilityMeasure μ
  have hprob2 : IsProbabilityMeasure (poissonKernel S (μ.map f)) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel.isProbabilityMeasure (μ.map f)
  have h1 : IsPoissonProcess (fun m : Measure S => m) μ (poissonKernel S μ) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have h2 : IsPoissonProcess (fun m : Measure S => m.map f) (μ.map f) (poissonKernel S μ) :=
    isPoissonProcess_map_of_measurable hf h1
  have h3 : IsPoissonProcess (fun m : Measure S => m) (μ.map f) (poissonKernel S (μ.map f)) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess (μ.map f) hμf
  have hId : IdentDistrib (fun m : Measure S => m.map f) (fun m : Measure S => m)
      (poissonKernel S μ) (poissonKernel S (μ.map f)) :=
    identDistrib_of_isPoissonProcess h2 h3
  simpa using hId.map_eq

private lemma isCoxProcess_map {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {ξ η : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) {f : S → S} (hf : Measurable f)
    (hηf : ∀ᵐ ω ∂P, ((η ω).map f).IsBoundedlyFinite) :
    IsCoxProcess (fun ω => (ξ ω).map f) (fun ω => (η ω).map f) P := by
  let G : Measure S → Measure S := fun m => m.map f
  have hG : Measurable G := Measure.measurable_map f hf
  have hmarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have : IsMarkovKernel ((poissonKernel S).map G) := Kernel.IsMarkovKernel.map (poissonKernel S) hG
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hG.comp hξ.directing.measurable, ?_⟩
    filter_upwards [hηf] with ω hω
    exact hω
  · exact hG.comp hξ.measurable
  · have h1 : HasCondDistrib (G ∘ ξ) η ((poissonKernel S).map G) P :=
      hξ.hasCondDistrib.comp_left hG
    have hbf_eta : ∀ᵐ a ∂(P.map η), a.IsBoundedlyFinite := by
      exact (ae_map_iff hξ.directing.measurable.aemeasurable
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2 hξ.directing.ae_isBoundedlyFinite
    have hbf_etaG : ∀ᵐ a ∂(P.map η), (G a).IsBoundedlyFinite := by
      exact (ae_map_iff hξ.directing.measurable.aemeasurable
        (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage hG)).2 hηf
    have hae : ∀ᵐ a ∂(P.map η), ((poissonKernel S).map G) a = ((poissonKernel S).comap G hG) a := by
      filter_upwards [hbf_eta, hbf_etaG] with a ha haG
      rw [Kernel.map_apply _ hG, Kernel.comap_apply _ hG]
      exact poissonKernel_map_measurable hf ha haG
    have h2 : HasCondDistrib (G ∘ ξ) η ((poissonKernel S).comap G hG) P := by
      refine ⟨h1.aemeasurable, ?_⟩
      exact h1.map_eq.trans (Measure.compProd_congr hae)
    exact h2.comp_right

/-- In the finite case, a Cox process directed by `ξ` which is mixed binomial based on
`μ / μ S` forces the law of `ξ` to be that of `(ξ S) • (μ / μ S)`. -/
private lemma identDistrib_smul_univ_of_isMixedBinomialProcess
    {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {ξ' : Ω' → Measure S} {π : Ω' → Ω}
    (hξ : IsRandomMeasure ξ P) (hπ : MeasurePreserving π P' P)
    (hξ'cox : IsCoxProcess ξ' (fun ω => ξ (π ω)) P')
    {μ : Measure S}
    (hμ : μ ≠ 0) (hμfin : μ Set.univ < ∞)
    {κ : Ω' → ℕ} (hξ'mixed : IsMixedBinomialProcess ξ' ((μ Set.univ)⁻¹ • μ) κ P') :
    IdentDistrib ξ (fun ω => (ξ ω Set.univ : ℝ≥0∞) • ((μ Set.univ)⁻¹ • μ)) P P := by
  classical
  let μ_prob : Measure S := (μ Set.univ)⁻¹ • μ
  have hμpos : 0 < μ Set.univ := by
    by_contra h
    have h0 : μ Set.univ = 0 := le_antisymm (le_of_not_gt h) bot_le
    exact hμ (Measure.measure_univ_eq_zero.mp h0)
  have hμt : μ Set.univ ≠ ∞ := hμfin.ne
  have hμprob : IsProbabilityMeasure μ_prob := by
    constructor
    dsimp [μ_prob]
    exact ENNReal.inv_mul_cancel hμpos.ne' hμt
  let _ : IsProbabilityMeasure μ_prob := hμprob
  let T : Ω → ℝ≥0∞ := fun ω => ξ ω Set.univ
  have hTmeas : Measurable T := (Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable
  have hκuniv : ∀ᵐ ω ∂P', ξ' ω Set.univ = (κ ω : ℝ≥0∞) :=
    (ae_apply_univ_of_isMixedBinomialProcess hξ'mixed).1
  have hξ'univ_fin : ∀ᵐ ω ∂P', ξ' ω Set.univ < ∞ :=
    hκuniv.mono fun ω hω => by rw [hω]; exact ENNReal.coe_lt_top
  have hηuniv_fin : ∀ᵐ ω ∂P', (ξ (π ω)) Set.univ < ∞ := by
    have hiff := ae_lintegral_lt_top_iff_of_isCoxProcess hξ'cox
      (f := fun _ : S => (1 : ℝ≥0)) measurable_const
    filter_upwards [hiff, hξ'univ_fin] with ω hiffω hfin
    have hlinL : ∫⁻ s, ((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞) ∂ξ' ω = ξ' ω Set.univ := by
      rw [show (fun s : S => ((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) = fun _ => (1 : ℝ≥0∞) by rfl,
        lintegral_const, one_mul]
    have hlinR : ∫⁻ s, min (((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) 1
        ∂(fun ω => ξ (π ω)) ω = (ξ (π ω)) Set.univ := by
      have hmin : (fun s : S => min (((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) 1) =
          fun _ : S => (1 : ℝ≥0∞) := by ext s; simp
      rw [hmin, lintegral_const, one_mul]
    rw [hlinL, hlinR] at hiffω
    exact hiffω.mp hfin
  have hTfin : ∀ᵐ ω ∂P, T ω < ∞ := by
    have hset : MeasurableSet {ω : Ω | T ω < ∞} := measurableSet_lt hTmeas measurable_const
    exact ae_of_ae_comp_measurePreserving hπ hset
      (show ∀ᵐ ω ∂P', T (π ω) < ∞ from hηuniv_fin)
  have hTμ_rand : IsRandomMeasure (fun ω => T ω • μ_prob) P := by
    refine ⟨hTmeas.smul_measure μ_prob, ?_⟩
    filter_upwards [hTfin] with ω hω
    refine ⟨fun B _ => ?_⟩
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hω (measure_lt_top μ_prob B)
  let Cbounded : Set (Set S) := {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B}
  have hC : IsDissectingSemiring Cbounded := isDissectingSemiring_boundedMeasurable
  have hLaplace : ∀ g : S → ℝ≥0, IsSimpleOver Cbounded g → (∀ s, g s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(T ω • μ_prob)) ∂P := by
    intro g hg hg1
    let φ : S → ℝ≥0∞ := fun s => ENNReal.negLog (1 - (g s : ℝ))
    have hg_meas : Measurable g := ((isSimpleOver_spec hC).1 g hg).1
    have hg_real_meas : Measurable fun s : S => (g s : ℝ) := measurable_subtype_coe.comp hg_meas
    have hφ_meas : Measurable φ :=
      measurable_negLog.comp (measurable_const.sub hg_real_meas)
    have hφ_exp : ∀ s, ENNReal.expNeg (φ s) = 1 - (g s : ℝ) := by
      intro s
      have h0 : (0 : ℝ) ≤ (g s : ℝ) := (g s).2
      have h1 : (g s : ℝ) ≤ 1 := by exact_mod_cast hg1 s
      have hy : (1 - (g s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact (negLog_expNeg_and_expNeg_negLog).2 (1 - (g s : ℝ)) hy
    have hφ_rep : ∀ s, ENNReal.ofReal (1 - ENNReal.expNeg (φ s)) = (g s : ℝ≥0∞) := by
      intro s
      rw [hφ_exp s, show 1 - (1 - (g s : ℝ)) = (g s : ℝ) by ring, ENNReal.ofReal_coe_nnreal]
    let A : ℝ≥0∞ := ∫⁻ s, (g s : ℝ≥0∞) ∂μ_prob
    have hA_le_one : A ≤ 1 := by
      have h1 : (fun s : S => (g s : ℝ≥0∞)) ≤ fun _ : S => (1 : ℝ≥0∞) := fun s => by
        exact ENNReal.coe_le_coe.mpr (hg1 s)
      calc A ≤ ∫⁻ _ : S, (1 : ℝ≥0∞) ∂μ_prob := lintegral_mono h1
        _ = 1 := by simp
    have hA_ne_top : A ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hA_le_one
    let a : ℝ := A.toReal
    have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
    have ha1 : a ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top hA_le_one
      simpa [a] using h
    have hA_ofReal : ENNReal.ofReal a = A := ENNReal.ofReal_toReal hA_ne_top
    have hg_int : Integrable (fun s : S => (g s : ℝ)) μ_prob := by
      refine Integrable.of_bound hg_real_meas.aestronglyMeasurable 1 ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg (g s))]
      exact_mod_cast hg1 s
    have hg_int_eq : ∫ s, (g s : ℝ) ∂μ_prob = a := by
      have hnn : 0 ≤ ∫ s, (g s : ℝ) ∂μ_prob := integral_nonneg fun s => (g s).2
      have hlin : A = ENNReal.ofReal (∫ s, (g s : ℝ) ∂μ_prob) := by
        simpa [A] using (lintegral_coe_eq_integral (fun s : S => g s) hg_int)
      have h := congrArg ENNReal.toReal hlin
      rw [ENNReal.toReal_ofReal hnn] at h
      exact h.symm
    let b : ℝ := ∫ s, ENNReal.expNeg (φ s) ∂μ_prob
    have hb_eq : b = 1 - a := by
      have hfun : (fun s : S => ENNReal.expNeg (φ s)) = fun s => 1 - (g s : ℝ) :=
        funext hφ_exp
      have h1int : ∫ _ : S, (1 : ℝ) ∂μ_prob = 1 := by simp
      calc b = ∫ s, ENNReal.expNeg (φ s) ∂μ_prob := rfl
        _ = ∫ s, (1 - (g s : ℝ)) ∂μ_prob := by rw [hfun]
        _ = ∫ _ : S, (1 : ℝ) ∂μ_prob - ∫ s, (g s : ℝ) ∂μ_prob :=
            integral_sub (integrable_const 1) hg_int
        _ = 1 - a := by rw [h1int, hg_int_eq]
    have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let c : ℝ≥0∞ := ENNReal.negLog b
    have hc : ENNReal.expNeg c = b := (negLog_expNeg_and_expNeg_negLog).2 b hb_mem
    -- Step 1: Cox process with test function `φ`.
    have h1 : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) ∂P' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P := by
      have hcond1 := condExp_expNeg_of_isCoxProcess hξ'cox hφ_meas
      have h1a : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) ∂P' =
          ∫ ω, ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (φ s))
            ∂(fun ω => ξ (π ω)) ω) ∂P' := by
        rw [← integral_condExp (μ := P') (m := MeasurableSpace.comap (fun ω => ξ (π ω)) inferInstance)
          (f := fun ω => ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω)) hξ'cox.directing.measurable.comap_le]
        exact integral_congr_ae hcond1
      have h1b : ∫ ω, ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (φ s))
            ∂(fun ω => ξ (π ω)) ω) ∂P' =
          ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ (π ω)) ∂P' := by
        apply integral_congr_ae
        filter_upwards with ω
        have hfeq : (fun s : S => ENNReal.ofReal (1 - ENNReal.expNeg (φ s))) =
            fun s => (g s : ℝ≥0∞) := funext hφ_rep
        rw [hfeq]
      have h1c : ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ (π ω)) ∂P' =
          ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) ∂P := by
        have hFΩ_meas : Measurable fun ω : Ω =>
            ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂ξ ω) :=
          measurable_expNeg.comp
            ((Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp hg_meas)).comp
              hξ.measurable)
        exact integral_comp_measurePreserving hπ hFΩ_meas
      exact h1a.trans (h1b.trans h1c)
    -- Step 2: mixed binomial with test function `φ`.
    have h2 : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) ∂P' =
        ∫ ω, b ^ κ ω ∂P' := by
      have hcond2 := condExp_expNeg_of_isMixedBinomialProcess hξ'mixed hφ_meas
      have h2a : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) ∂P' =
          ∫ ω, P'[fun ω => ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) |
            MeasurableSpace.comap κ inferInstance] ω ∂P' := by
        rw [← integral_condExp (μ := P') (m := MeasurableSpace.comap κ inferInstance)
          (f := fun ω => ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω))
          hξ'mixed.measurable_mixing.comap_le]
      have h2b : ∫ ω, P'[fun ω => ENNReal.expNeg (∫⁻ s, φ s ∂ξ' ω) |
            MeasurableSpace.comap κ inferInstance] ω ∂P' =
          ∫ ω, (∫ s, ENNReal.expNeg (φ s) ∂μ_prob) ^ κ ω ∂P' :=
        integral_congr_ae hcond2
      exact h2a.trans (by simpa [b] using h2b)
    -- Step 3: rewrite the power as an exponential of a constant integral.
    have h3 : ∫ ω, b ^ κ ω ∂P' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) ∂P' := by
      apply integral_congr_ae
      filter_upwards [hκuniv] with ω hω
      calc b ^ κ ω = (ENNReal.expNeg c) ^ κ ω := by rw [hc]
        _ = ENNReal.expNeg ((κ ω : ℝ≥0∞) * c) := (ENNReal.expNeg_nat_mul (κ ω) c).symm
        _ = ENNReal.expNeg (c * (κ ω : ℝ≥0∞)) := by rw [mul_comm]
        _ = ENNReal.expNeg (c * ξ' ω Set.univ) := by rw [← hω]
        _ = ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) := by rw [lintegral_const]
    -- Step 4: Cox process with the constant test function `c`.
    have h4 : ∫ ω, ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) ∂P' =
        ∫ ω, ENNReal.expNeg (A * T ω) ∂P := by
      have hcond3 := condExp_expNeg_of_isCoxProcess hξ'cox
        (measurable_const : Measurable fun _ : S => c)
      have h4a : ∫ ω, ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) ∂P' =
          ∫ ω, P'[fun ω => ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) |
            MeasurableSpace.comap (fun ω => ξ (π ω)) inferInstance] ω ∂P' := by
        rw [← integral_condExp (μ := P') (m := MeasurableSpace.comap (fun ω => ξ (π ω)) inferInstance)
          (f := fun ω => ENNReal.expNeg (∫⁻ s, c ∂ξ' ω))
          hξ'cox.directing.measurable.comap_le]
      have h4b : ∫ ω, P'[fun ω => ENNReal.expNeg (∫⁻ s, c ∂ξ' ω) |
            MeasurableSpace.comap (fun ω => ξ (π ω)) inferInstance] ω ∂P' =
          ∫ ω, ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg c)
            ∂(fun ω => ξ (π ω)) ω) ∂P' :=
        integral_congr_ae hcond3
      have h4c : ∫ ω, ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg c)
            ∂(fun ω => ξ (π ω)) ω) ∂P' =
          ∫ ω, ENNReal.expNeg (A * (ξ (π ω) Set.univ)) ∂P' := by
        apply integral_congr_ae
        filter_upwards with ω
        have hconst : (fun s : S => ENNReal.ofReal (1 - ENNReal.expNeg c)) =
            fun _ : S => A := by
          funext s
          have hsub : (1 : ℝ) - (1 - a) = a := by ring
          rw [hc, hb_eq, hsub, hA_ofReal]
        rw [hconst, lintegral_const]
      have h4d : ∫ ω, ENNReal.expNeg (A * (ξ (π ω) Set.univ)) ∂P' =
          ∫ ω, ENNReal.expNeg (A * T ω) ∂P := by
        have hFΩ_meas : Measurable fun ω : Ω => ENNReal.expNeg (A * T ω) :=
          measurable_expNeg.comp (measurable_const.mul hTmeas)
        exact integral_comp_measurePreserving hπ hFΩ_meas
      exact h4a.trans (h4b.trans (h4c.trans h4d))
    -- Step 5: identify the right-hand side with the Laplace functional of `T • μ_prob`.
    have h5 : ∫ ω, ENNReal.expNeg (A * T ω) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂(T ω • μ_prob)) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      rw [lintegral_smul_measure, smul_eq_mul, mul_comm]
    exact h1.symm.trans (h2.trans (h3.trans (h4.trans h5)))
  exact identDistrib_of_integral_expNeg_eq_simple_le_one hξ hTμ_rand hC hLaplace

private lemma isSymmetricUnder_cox_of_isSymmetricUnder
    {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {ξ' : Ω' → Measure S} {π : Ω' → Ω} {μ : Measure S}
    (hξ : IsRandomMeasure ξ P) (hπ : MeasurePreserving π P' P)
    (hξ'cox : IsCoxProcess ξ' (fun ω => ξ (π ω)) P')
    (hsym : IsSymmetricUnder ξ μ P) :
    IsSymmetricUnder ξ' μ P' := by
  intro f hf
  let η : Ω' → Measure S := fun ω => ξ (π ω)
  have hG_meas : Measurable (fun m : Measure S => m.map f) :=
    Measure.measurable_map f hf.measurable
  have hξmap_bf : ∀ᵐ ω ∂P, ((ξ ω).map f).IsBoundedlyFinite :=
    (hsym f hf).symm.ae_snd BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
      hξ.ae_isBoundedlyFinite
  have hGΩ_meas : Measurable fun ω : Ω => (ξ ω).map f := hG_meas.comp hξ.measurable
  have hηf_bf : ∀ᵐ ω ∂P', ((η ω).map f).IsBoundedlyFinite :=
    ae_comp_of_ae_measurePreserving hπ
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage hGΩ_meas) hξmap_bf
  have hξ'fcox : IsCoxProcess (fun ω => (ξ' ω).map f) (fun ω => (η ω).map f) P' :=
    isCoxProcess_map hξ'cox hf.measurable hηf_bf
  have hη_sym : IdentDistrib (fun ω => (η ω).map f) η P' P' := by
    have hleft_meas : Measurable fun ω : Ω => (ξ ω).map f := hG_meas.comp hξ.measurable
    exact (identDistrib_comp_measurePreserving hπ hπ hleft_meas hξ.measurable).2
      (hsym f hf)
  exact (identDistrib_iff_of_isCoxProcess hξ'fcox hξ'cox).2 hη_sym

private lemma ae_mem_of_measure_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (h : P s = 1) :
    ∀ᵐ ω ∂P, ω ∈ s := by
  rw [ae_iff]
  rw [show {ω | ω ∉ s} = sᶜ from rfl, measure_compl hs (measure_ne_top P _), h]
  simp

private lemma ae_apply_univ_lt_top_of_isCoxProcess_of_isMixedBinomialProcess
    {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {ξ' : Ω' → Measure S} {π : Ω' → Ω} {ν : Measure S} {κ : Ω' → ℕ}
    (hξm : Measurable ξ) (hπ : MeasurePreserving π P' P)
    (hξ'cox : IsCoxProcess ξ' (fun ω => ξ (π ω)) P')
    (hξ'mixed : IsMixedBinomialProcess ξ' ν κ P') :
    ∀ᵐ ω ∂P, ξ ω Set.univ < ∞ := by
  have hκuniv : ∀ᵐ ω ∂P', ξ' ω Set.univ = (κ ω : ℝ≥0∞) :=
    (ae_apply_univ_of_isMixedBinomialProcess hξ'mixed).1
  have hξ'univ_fin : ∀ᵐ ω ∂P', ξ' ω Set.univ < ∞ :=
    hκuniv.mono fun ω hω => by rw [hω]; exact ENNReal.coe_lt_top
  have hηuniv_fin : ∀ᵐ ω ∂P', (ξ (π ω)) Set.univ < ∞ := by
    have hiff := ae_lintegral_lt_top_iff_of_isCoxProcess hξ'cox
      (f := fun _ : S => (1 : ℝ≥0)) measurable_const
    filter_upwards [hiff, hξ'univ_fin] with ω hiffω hfin
    have hlinL : ∫⁻ s, ((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞) ∂ξ' ω = ξ' ω Set.univ := by
      rw [show (fun s : S => ((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) = fun _ => (1 : ℝ≥0∞) by rfl,
        lintegral_const, one_mul]
    have hlinR : ∫⁻ s, min (((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) 1
        ∂(fun ω => ξ (π ω)) ω = (ξ (π ω)) Set.univ := by
      have hmin : (fun s : S => min (((fun _ : S => (1 : ℝ≥0)) s : ℝ≥0∞)) 1) =
          fun _ : S => (1 : ℝ≥0∞) := by ext s; simp
      rw [hmin, lintegral_const, one_mul]
    rw [hlinL, hlinR] at hiffω
    exact hiffω.mp hfin
  have hset : MeasurableSet {ω : Ω | ξ ω Set.univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp hξm) measurable_const
  exact ae_of_ae_comp_measurePreserving hπ hset hηuniv_fin

private lemma exists_measurable_scalar_of_isSymmetricUnder_of_univ_eq_top
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] [NullSingletonClass μ]
    (hξ : IsRandomMeasure ξ P) (hμ : μ ≠ 0) (hμtop : μ Set.univ = ∞)
    (hd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω))
    (hsym : IsSymmetricUnder ξ μ P) :
    ∃ α : Ω → ℝ≥0, Measurable α ∧ ∀ᵐ ω ∂P, ξ ω = (α ω : ℝ≥0∞) • μ := by
  obtain ⟨Ω', m', P', π, ξ', hP', hπ, _, _, hξ'cox⟩ :=
    exists_extension_isCoxProcess (S := S) (P := P) hξ
  let _ : MeasurableSpace Ω' := m'
  have : IsProbabilityMeasure P' := hP'
  have hξ'pt : IsPointProcess ξ' P' := isPointProcess_of_isCoxProcess hξ'cox
  have hd_bf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite ∧ NullSingletonClass (ξ ω) := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hd] with ω hbf hns
    exact ⟨hbf, hns⟩
  have hd'_bf : ∀ᵐ ω ∂P', (ξ (π ω)).IsBoundedlyFinite ∧ NullSingletonClass (ξ (π ω)) :=
    ae_comp_of_ae_measurePreserving hπ
      ((measurableSet_isBoundedlyFinite_and_nullSingletonClass (S := S)).preimage hξ.measurable) hd_bf
  have hd' : ∀ᵐ ω ∂P', NullSingletonClass (ξ (π ω)) :=
    hd'_bf.mono fun _ h => h.2
  have hs' : ∀ᵐ ω ∂P', (ξ' ω).IsSimplePointMeasure :=
    (ae_isSimplePointMeasure_iff_of_isCoxProcess hξ'cox).mpr hd'
  have hξ'sym : IsSymmetricUnder ξ' μ P' :=
    isSymmetricUnder_cox_of_isSymmetricUnder hξ hπ hξ'cox hsym
  have hiff := isSymmetricUnder_iff_of_simple hμ hξ'pt hs'
  obtain ⟨α', hα'⟩ := (hiff.1 hμtop).1 hξ'sym
  have hId : IdentDistrib ξ' ξ' P' P' := IdentDistrib.refl hξ'cox.measurable.aemeasurable
  have hDir : IdentDistrib (fun ω => (α' ω : ℝ≥0∞) • μ) (fun ω => ξ (π ω)) P' P' :=
    (identDistrib_iff_of_isCoxProcess hα'.isCoxProcess hξ'cox).1 hId
  have hmap_eq : P.map ξ = P'.map (fun ω => (α' ω : ℝ≥0∞) • μ) := by
    have h1 := hDir.map_eq
    have h2 : P'.map (fun ω => ξ (π ω)) = P.map ξ := by
      rw [← hπ.map_eq]
      exact (Measure.map_map hξ.measurable hπ.measurable).symm
    exact h2.symm.trans h1.symm
  let SM : Set (Measure S) := {m : Measure S | ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • μ}
  have hSM_meas : MeasurableSet SM := measurableSet_scalarMultiples (S := S) hμ
  have hα'meas : Measurable fun ω : Ω' => (α' ω : ℝ≥0∞) • μ :=
    (measurable_coe_nnreal_ennreal.comp hα'.measurable_mixing).smul_measure μ
  have hpre : (fun ω : Ω' => (α' ω : ℝ≥0∞) • μ) ⁻¹' SM = Set.univ := by
    ext ω
    simp only [SM, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨α' ω, rfl⟩
  have hmap1 : (P'.map (fun ω => (α' ω : ℝ≥0∞) • μ)) SM = 1 := by
    rw [Measure.map_apply hα'meas hSM_meas, hpre]
    exact measure_univ
  have hmem_ξ : ∀ᵐ ω ∂P, ξ ω ∈ SM := by
    apply (ae_map_iff hξ.measurable.aemeasurable hSM_meas).1
    have h1 : (P.map ξ) SM = 1 := by
      rw [hmap_eq]
      exact hmap1
    exact ae_mem_of_measure_eq_one hSM_meas h1
  exact exists_measurable_scalar_of_ae_mem hξ hμ hmem_ξ

private lemma exists_measurable_scalar_of_isSymmetricUnder_of_univ_lt_top
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] [NullSingletonClass μ]
    (hξ : IsRandomMeasure ξ P) (hμ : μ ≠ 0) (hμfin : μ Set.univ < ∞)
    (hd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω))
    (hsym : IsSymmetricUnder ξ μ P) :
    ∃ α : Ω → ℝ≥0, Measurable α ∧ ∀ᵐ ω ∂P, ξ ω = (α ω : ℝ≥0∞) • μ := by
  obtain ⟨Ω', m', P', π, ξ', hP', hπ, _, _, hξ'cox⟩ :=
    exists_extension_isCoxProcess (S := S) (P := P) hξ
  let _ : MeasurableSpace Ω' := m'
  have : IsProbabilityMeasure P' := hP'
  have hξ'pt : IsPointProcess ξ' P' := isPointProcess_of_isCoxProcess hξ'cox
  have hd_bf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite ∧ NullSingletonClass (ξ ω) := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hd] with ω hbf hns
    exact ⟨hbf, hns⟩
  have hd'_bf : ∀ᵐ ω ∂P', (ξ (π ω)).IsBoundedlyFinite ∧ NullSingletonClass (ξ (π ω)) :=
    ae_comp_of_ae_measurePreserving hπ
      ((measurableSet_isBoundedlyFinite_and_nullSingletonClass (S := S)).preimage hξ.measurable) hd_bf
  have hd' : ∀ᵐ ω ∂P', NullSingletonClass (ξ (π ω)) :=
    hd'_bf.mono fun _ h => h.2
  have hs' : ∀ᵐ ω ∂P', (ξ' ω).IsSimplePointMeasure :=
    (ae_isSimplePointMeasure_iff_of_isCoxProcess hξ'cox).mpr hd'
  have hξ'sym : IsSymmetricUnder ξ' μ P' :=
    isSymmetricUnder_cox_of_isSymmetricUnder hξ hπ hξ'cox hsym
  have hiff := isSymmetricUnder_iff_of_simple hμ hξ'pt hs'
  obtain ⟨κ, hκ⟩ := (hiff.2 hμfin).1 hξ'sym
  have hId := identDistrib_smul_univ_of_isMixedBinomialProcess
    (μ := μ) hξ hπ hξ'cox hμ hμfin hκ
  have hTfin : ∀ᵐ ω ∂P, ξ ω Set.univ < ∞ :=
    ae_apply_univ_lt_top_of_isCoxProcess_of_isMixedBinomialProcess
      hξ.measurable hπ hξ'cox hκ
  have hμpos : 0 < μ Set.univ := by
    by_contra h
    have h0 : μ Set.univ = 0 := le_antisymm (le_of_not_gt h) bot_le
    exact hμ (Measure.measure_univ_eq_zero.mp h0)
  let SM : Set (Measure S) := {m : Measure S | ∃ c : ℝ≥0, m = (c : ℝ≥0∞) • μ}
  have hSM_meas : MeasurableSet SM := measurableSet_scalarMultiples (S := S) hμ
  have hmem_T : ∀ᵐ ω ∂P, (ξ ω Set.univ : ℝ≥0∞) • ((μ Set.univ)⁻¹ • μ) ∈ SM := by
    filter_upwards [hTfin] with ω hω
    refine ⟨((ξ ω Set.univ) * (μ Set.univ)⁻¹).toNNReal, ?_⟩
    have hT_ne_top : (ξ ω Set.univ : ℝ≥0∞) ≠ ∞ := hω.ne
    have hinv_ne_top : (μ Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hμpos.ne'
    have hprod_ne_top : (ξ ω Set.univ : ℝ≥0∞) * (μ Set.univ)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top hT_ne_top hinv_ne_top
    calc (ξ ω Set.univ : ℝ≥0∞) • ((μ Set.univ)⁻¹ • μ)
        = ((ξ ω Set.univ : ℝ≥0∞) * (μ Set.univ)⁻¹) • μ := by rw [smul_smul]
      _ = ((((ξ ω Set.univ : ℝ≥0∞) * (μ Set.univ)⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) • μ := by
            congr 1
            exact (ENNReal.coe_toNNReal hprod_ne_top).symm
  have hmem_ξ : ∀ᵐ ω ∂P, ξ ω ∈ SM :=
    hId.symm.ae_snd hSM_meas hmem_T
  exact exists_measurable_scalar_of_ae_mem hξ hμ hmem_ξ

private lemma exists_measurable_scalar_of_isSymmetricUnder_of_eq_zero
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S]
    {ξ : Ω → Measure S}
    (hd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω))
    (hsym : IsSymmetricUnder ξ (0 : Measure S) P) :
    ∃ α : Ω → ℝ≥0, Measurable α ∧ ∀ᵐ ω ∂P, ξ ω = (α ω : ℝ≥0∞) • (0 : Measure S) := by
  classical
  have hzero : ∀ᵐ ω ∂P, ξ ω = 0 := by
    by_cases hsub : Subsingleton S
    · have hzero_univ : ∀ᵐ ω ∂P, ξ ω Set.univ = 0 := by
        filter_upwards [hd] with ω hns
        by_cases hne : Nonempty S
        · obtain ⟨x⟩ := hne
          have huniv : (Set.univ : Set S) = {x} := by
            ext y
            simp [Subsingleton.elim y x]
          rw [huniv]
          exact measure_singleton x
        · have hempty : (Set.univ : Set S) = ∅ :=
            Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
          rw [hempty]
          simp
      filter_upwards [hzero_univ] with ω hω
      exact Measure.measure_univ_eq_zero.mp hω
    · have hex : ∃ x0 x1 : S, x0 ≠ x1 := by
        by_contra h
        refine hsub ⟨fun x y => ?_⟩
        by_contra hxy
        exact h ⟨x, y, hxy⟩
      obtain ⟨x0, x1, hne01⟩ := hex
      let f0 : S → S := fun _ => x0
      let f1 : S → S := fun _ => x1
      have hf0 : MeasurePreserving f0 (0 : Measure S) (0 : Measure S) :=
        ⟨measurable_const, by simp [f0]⟩
      have hf1 : MeasurePreserving f1 (0 : Measure S) (0 : Measure S) :=
        ⟨measurable_const, by simp [f1]⟩
      have hId0 : IdentDistrib (fun ω => (ξ ω).map f0) ξ P P := hsym f0 hf0
      have hId1 : IdentDistrib (fun ω => (ξ ω).map f0) (fun ω => (ξ ω).map f1) P P :=
        hId0.trans (hsym f1 hf1).symm
      let u : Measure S → ℝ≥0∞ := fun ν => ν {x0}
      have hu : Measurable u := Measure.measurable_coe (measurableSet_singleton x0)
      have hcomp : IdentDistrib (u ∘ fun ω => (ξ ω).map f0)
          (u ∘ fun ω => (ξ ω).map f1) P P := hId1.comp hu
      have hleft : (fun ω => u ((ξ ω).map f0)) = fun ω => ξ ω Set.univ := by
        funext ω
        dsimp [u, f0]
        rw [Measure.map_apply measurable_const (measurableSet_singleton x0)]
        congr 1
        ext s
        simp
      have hright : (fun ω => u ((ξ ω).map f1)) = fun _ => (0 : ℝ≥0∞) := by
        funext ω
        dsimp [u, f1]
        rw [Measure.map_apply measurable_const (measurableSet_singleton x0)]
        have hempty : (fun _ : S => x1) ⁻¹' {x0} = ∅ := by
          ext s
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          exact hne01 h.symm
        rw [hempty, measure_empty]
      have hIdUniv : IdentDistrib (fun ω => ξ ω Set.univ) (fun _ => (0 : ℝ≥0∞)) P P := by
        have h := hcomp
        simp only [Function.comp_def] at h
        rw [hleft, hright] at h
        exact h
      have hzero_univ : ∀ᵐ ω ∂P, ξ ω Set.univ = 0 := by
        have hconst : ∀ᵐ ω ∂P, (fun _ : Ω => (0 : ℝ≥0∞)) ω = 0 :=
          Eventually.of_forall fun _ => rfl
        exact hIdUniv.symm.ae_snd (measurableSet_singleton 0) hconst
      filter_upwards [hzero_univ] with ω hω
      exact Measure.measure_univ_eq_zero.mp hω
  refine ⟨fun _ => 0, measurable_const, ?_⟩
  filter_upwards [hzero] with ω hω
  rw [hω]
  simp

/-- [kallenberg2021], Theorem 15.14 (ii) and closing sentence: let `μ` be a diffuse measure, finite
on bounded sets, and `ξ` a diffuse random measure. Equivalent are: `ξ` is `μ`-symmetric; `ξ = α μ`
almost surely, for a random variable `α` in `[0, ∞)`; the law of `ξ B` depends only on `μ B`, for
measurable sets `B`; the same, for bounded measurable sets `B` only. Here `μ = 0` is allowed: each
of the conditions then means that `ξ = 0` almost surely. -/
theorem isSymmetricUnder_tfae_of_diffuse {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hξ : IsRandomMeasure ξ P)
    (hd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω)) :
    [IsSymmetricUnder ξ μ P,
      ∃ α : Ω → ℝ≥0, Measurable α ∧ ∀ᵐ ω ∂P, ξ ω = (α ω : ℝ≥0∞) • μ,
      ∀ B B', MeasurableSet B → MeasurableSet B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P,
      ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' → Bornology.IsBounded B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P].TFAE := by
  tfae_have 1 → 2 := by
    intro hsym
    by_cases hμ0 : μ = 0
    · subst hμ0
      exact exists_measurable_scalar_of_isSymmetricUnder_of_eq_zero hd hsym
    · by_cases hμtop : μ Set.univ = ∞
      · exact exists_measurable_scalar_of_isSymmetricUnder_of_univ_eq_top hξ hμ0 hμtop hd hsym
      · have hμfin : μ Set.univ < ∞ := lt_top_iff_ne_top.mpr hμtop
        exact exists_measurable_scalar_of_isSymmetricUnder_of_univ_lt_top hξ hμ0 hμfin hd hsym
  tfae_have 2 → 3 := by
    rintro ⟨α, hαm, hαeq⟩ B B' hB hB' hμBB'
    have hEq : (fun ω => ξ ω B) =ᵐ[P] fun ω => ξ ω B' := by
      filter_upwards [hαeq] with ω hω
      simp [hω, Measure.smul_apply, hμBB']
    have hmeasB : Measurable fun ω => ξ ω B := (Measure.measurable_coe hB).comp hξ.measurable
    exact IdentDistrib.of_ae_eq hmeasB.aemeasurable hEq
  tfae_have 3 → 4 := by
    intro h B B' hB _ hB' _ hμBB'
    exact h B B' hB hB' hμBB'
  tfae_have 4 → 1 := by
    intro h4
    exact isSymmetricUnder_of_identDistrib_of_isBounded hξ (.inr hd) h4
  tfae_finish

end Kallenberg.Internal.PointProcesses
