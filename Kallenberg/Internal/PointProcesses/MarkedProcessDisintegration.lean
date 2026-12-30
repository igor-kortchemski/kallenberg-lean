/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.KernelTransformComposition
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Kallenberg.Internal.PointProcesses.KernelTransformExistence
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! # Auxiliary results ([kallenberg2021], 15.13)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

/-! ### General Poisson process helper lemmas -/

/-- The projection of a point process has a projection law obtained by `Measure.fst`. -/
private lemma bind_fst_apply {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] {P : Measure Ω} {ξ : Ω → Measure (S × T)} (hξ : Measurable ξ)
    {B : Set S} (hB : MeasurableSet B) :
    P.bind (fun ω => (ξ ω).fst) B = P.bind ξ (Prod.fst ⁻¹' B) := by
  rw [Measure.bind_apply (m := P) (f := fun ω => (ξ ω).fst) (s := B) hB
    ((Measure.measurable_map Prod.fst measurable_fst).comp hξ).aemeasurable]
  rw [Measure.bind_apply (m := P) (f := ξ) (s := Prod.fst ⁻¹' B) (measurable_fst hB) hξ.aemeasurable]
  exact lintegral_congr fun ω => Measure.fst_apply (ρ := ξ ω) hB

/-- If the projection of a point process is almost surely simple, the point process is marked. -/
private lemma isMarkedPointProcess_of_ae_fst_isSimplePointMeasure
    {Ω S T : Type*} [MeasurableSpace Ω] {P : Measure Ω} [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [MeasurableSpace T] [Bornology T] {ξ : Ω → Measure (S × T)}
    (hξ : IsPointProcess ξ P) (hs : ∀ᵐ ω ∂P, (ξ ω).fst.IsSimplePointMeasure) :
    IsMarkedPointProcess ξ P where
  toIsPointProcess := hξ
  ae_le_one := by
    filter_upwards [hs] with ω hω
    intro s
    have hfs : (ξ ω).fst {s} = ξ ω ({s} ×ˢ Set.univ) := by
      rw [Measure.fst_apply (measurableSet_singleton s)]
      congr 1
      ext x
      simp
    rw [← hfs]
    rcases hω.2 s with h | h <;> simp [h]

/-! ### Randomization kernels preserve the projection of a point measure -/

/-- The projection of a `ν`-randomization law of a sum of Dirac measures is the Dirac measure at
the original sum. -/
private lemma transformLaw_fst_randomizationKernel {S T : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace T]
    (ν : Kernel S T) [IsMarkovKernel ν] {ι : Type*} [Countable ι] (s : ι → S) :
    (transformLaw s (randomizationKernel ν)).map (fun μ : Measure (S × T) => μ.fst) =
      Measure.dirac (Measure.sum fun i => Measure.dirac (s i)) := by
  classical
  have : IsMarkovKernel (randomizationKernel ν) := by
    unfold randomizationKernel
    infer_instance
  let ρ : Kernel S (S × T) := randomizationKernel ν
  let Q : Measure (ι → S × T) := Measure.infinitePi fun i => ρ (s i)
  let Φ : (ι → S × T) → Measure (S × T) := fun t => Measure.sum fun i => Measure.dirac (t i)
  change (Q.map Φ).map (fun μ : Measure (S × T) => μ.fst) =
    Measure.dirac (Measure.sum fun i => Measure.dirac (s i))
  have hmeasΦ : Measurable Φ := measurable_sum_dirac (T := S × T) (ι := ι)
  have hmeasFst : Measurable (fun μ : Measure (S × T) => μ.fst) :=
    Measure.measurable_map Prod.fst measurable_fst
  rw [Measure.map_map hmeasFst hmeasΦ]
  have hΦfst : ∀ t, (Φ t).fst = Measure.sum fun i => Measure.dirac (t i).1 := by
    intro t
    change (Measure.sum fun i => Measure.dirac (t i)).fst = _
    rw [Measure.fst_sum]
    congr 1
    funext i
    exact Measure.map_dirac' measurable_fst (t i)
  have hQae : ∀ᵐ t ∂Q, ∀ i, (t i).1 = s i := by
    rw [ae_all_iff]
    intro i
    let B : Set (S × T) := {x | x.1 = s i}
    have hB : MeasurableSet B := (measurableSet_singleton (s i)).preimage measurable_fst
    have hmeasure : Q (Function.eval i ⁻¹' B) = 1 := by
      rw [show Q = Measure.infinitePi fun i => ρ (s i) from rfl,
        ← Measure.map_apply (measurable_pi_apply i) hB, Measure.infinitePi_map_eval]
      have hρfst : (ρ (s i)) B = 1 := by
        have hρapp : ρ (s i) = (Measure.dirac (s i)).prod (ν (s i)) :=
          randomizationKernel_apply ν (s i)
        have hBeq : B = {s i} ×ˢ Set.univ := by
          ext x
          simp [B]
        rw [hρapp, hBeq, Measure.prod_prod]
        have hdirac : (Measure.dirac (s i)) {s i} = 1 := by
          rw [Measure.dirac_apply' _ (measurableSet_singleton (s i))]
          simp
        rw [hdirac, measure_univ, mul_one]
      exact hρfst
    rw [ae_iff]
    have hcompl : {t : ι → S × T | ¬ (t i).1 = s i} = (Function.eval i ⁻¹' B)ᶜ := rfl
    have hQuniv : Q Set.univ = 1 := measure_univ
    rw [hcompl, measure_compl (measurable_pi_apply i hB) (measure_ne_top _ _), hmeasure, hQuniv,
      tsub_self]
  have hΦae : (fun t => (Φ t).fst) =ᵐ[Q] fun _ => Measure.sum fun i => Measure.dirac (s i) := by
    filter_upwards [hQae] with t ht
    rw [hΦfst t]
    rw [show (fun i => Measure.dirac (t i).1) = fun i => Measure.dirac (s i) by
      funext i
      rw [ht i]]
  change Q.map (fun t => (Φ t).fst) = _
  rw [Measure.map_congr hΦae, Measure.map_const]
  simp

/-- The projection of the `ν`-randomization kernel of a boundedly finite point measure is the
Dirac measure at that point measure. -/
private lemma transformKernel_randomizationKernel_fst {S T : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    (ν : Kernel S T) [IsMarkovKernel ν] {μ : Measure S}
    (hbf : μ.IsBoundedlyFinite) (hpt : μ.IsPointMeasure) :
    (transformKernel (randomizationKernel ν) μ).map (fun ζ : Measure (S × T) => ζ.fst) =
      Measure.dirac μ := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have : Countable ι := hι
  have : IsMarkovKernel (randomizationKernel ν) := by
    unfold randomizationKernel
    infer_instance
  have hTK : IsTransformKernel (randomizationKernel ν)
      (transformKernel (randomizationKernel ν)) :=
    (isTransformKernel_transformKernel (randomizationKernel ν)).1
  have hbfsum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
    rwa [hs]
  have hEq : transformKernel (randomizationKernel ν) μ = transformLaw s (randomizationKernel ν) := by
    rw [← hs]
    exact hTK.apply_sum_dirac ι s hbfsum
  rw [hEq, transformLaw_fst_randomizationKernel (ν := ν) (s := s), hs]

/-! ### Gluing a Markov kernel from a bounded exhaustion -/

/-- Each point of a localized space lies in a unique set of the disjointed exhaustion. -/
private lemma exists_unique_mem_disjointed_seq {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] (s : S) : ∃! k : ℕ, s ∈ disjointed (LocalizedSpace.seq S) k := by
  have hex : ∃ k, s ∈ disjointed (LocalizedSpace.seq S) k := by
    have hmem : s ∈ ⋃ k, disjointed (LocalizedSpace.seq S) k := by
      rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
      exact Set.mem_univ s
    simpa using hmem
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun j hj => ?_⟩
  by_contra hjk
  have hdisj := disjoint_disjointed (LocalizedSpace.seq S) hjk
  exact (Set.disjoint_left.1 hdisj hj) hk

open Classical in
/-- Glue a family of kernels indexed by the disjointed exhaustion of a localized space. -/
private noncomputable def gluedKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : ℕ → Kernel S T) (A : ℕ → Set S) (hA : ∀ k, MeasurableSet (A k)) : Kernel S T :=
  Kernel.sum fun k => Kernel.piecewise (hA k) (ν k) 0

/-- The glued kernel takes the value of the unique piece containing the point. -/
private lemma gluedKernel_apply_of_mem {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : ℕ → Kernel S T) (A : ℕ → Set S) (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A)) {s : S} {k : ℕ} (hk : s ∈ A k) :
    gluedKernel ν A hA s = ν k s := by
  classical
  apply Measure.ext
  intro C hC
  rw [gluedKernel, Kernel.sum_apply' _ s hC]
  have hterm : ∀ j, (Kernel.piecewise (hA j) (ν j) (0 : Kernel S T)) s C =
      if s ∈ A j then ν j s C else 0 := by
    intro j
    rw [Kernel.piecewise_apply']
    split_ifs <;> simp
  simp_rw [hterm]
  rw [tsum_eq_single k]
  · simp [hk]
  · intro j hjk
    have hnot : s ∉ A j := by
      intro hsj
      exact (Set.disjoint_left.1 (hdisj hjk) hsj) hk
    simp [hnot]

/-- The glued kernel is Markov when all its pieces are. -/
private lemma isMarkovKernel_gluedKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : ℕ → Kernel S T) (A : ℕ → Set S) (hA : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Function.onFun Disjoint A)) (huniq : ∀ s, ∃! k, s ∈ A k)
    (hν : ∀ k, IsMarkovKernel (ν k)) : IsMarkovKernel (gluedKernel ν A hA) where
  isProbabilityMeasure s := by
    obtain ⟨k, hk, -⟩ := huniq s
    rw [gluedKernel_apply_of_mem ν A hA hdisj hk]
    exact (hν k).isProbabilityMeasure s

/-- A boundedly finite measure on a product of localized spaces disintegrates as the
composition-product of its first marginal and a Markov kernel. -/
private lemma exists_markovKernel_disintegration {S T : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {lam : Measure (S × T)}
    (hμ : lam.fst.IsBoundedlyFinite) :
    ∃ ν : Kernel S T, IsMarkovKernel ν ∧ lam = lam.fst ⊗ₘ ν := by
  classical
  let A : ℕ → Set S := disjointed (LocalizedSpace.seq S)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    MeasurableSet.disjointed LocalizedSpace.measurableSet_seq k
  have hA_disj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed (LocalizedSpace.seq S)
  have hA_union : ⋃ k, A k = Set.univ := by
    rw [iUnion_disjointed, LocalizedSpace.iUnion_seq]
  have hA_bdd : ∀ k, Bornology.IsBounded (A k) := fun k =>
    (LocalizedSpace.isBounded_seq k).subset (disjointed_subset _ k)
  have huniq : ∀ s, ∃! k, s ∈ A k := fun s => exists_unique_mem_disjointed_seq s
  let ρ : ℕ → Measure (S × T) := fun k => lam.restrict (A k ×ˢ Set.univ)
  have hρ_fin : ∀ k, IsFiniteMeasure (ρ k) := by
    intro k
    refine ⟨?_⟩
    have hU : (A k ×ˢ Set.univ : Set (S × T)) = Prod.fst ⁻¹' A k := by
      ext x; simp
    rw [show (ρ k) Set.univ = lam (A k ×ˢ Set.univ) from Measure.restrict_apply_univ _,
      hU, ← Measure.fst_apply (ρ := lam) (hA_meas k)]
    exact hμ.measure_lt_top_of_isBounded (hA_bdd k)
  let νk : ℕ → Kernel S T := fun k => by
    have : IsFiniteMeasure (ρ k) := hρ_fin k
    exact (ρ k).condKernel
  have hνk_markov : ∀ k, IsMarkovKernel (νk k) := by
    intro k
    have : IsFiniteMeasure (ρ k) := hρ_fin k
    dsimp [νk]
    infer_instance
  have hρ_fst : ∀ k, (ρ k).fst = lam.fst.restrict (A k) := by
    intro k
    ext B hB
    change (lam.restrict (A k ×ˢ Set.univ)).fst B = (lam.fst.restrict (A k)) B
    rw [Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB),
      Measure.restrict_apply hB, Measure.fst_apply (hB.inter (hA_meas k))]
    congr 1
    ext x
    simp
  have hdis : ∀ k, (ρ k).fst ⊗ₘ νk k = ρ k := by
    intro k
    have : IsFiniteMeasure (ρ k) := hρ_fin k
    exact (ρ k).disintegrate (νk k)
  let ν : Kernel S T := gluedKernel νk A hA_meas
  have hν_markov : IsMarkovKernel ν :=
    isMarkovKernel_gluedKernel νk A hA_meas hA_disj huniq hνk_markov
  have hlam_sum : lam = Measure.sum ρ := by
    have hU : (⋃ k, A k ×ˢ Set.univ) = (Set.univ : Set (S × T)) := by
      ext x
      constructor
      · intro _; exact Set.mem_univ x
      · intro _
        have hx : x.1 ∈ ⋃ k, A k := by
          rw [hA_union]
          exact Set.mem_univ _
        simpa using hx
    calc lam = lam.restrict Set.univ := (Measure.restrict_univ).symm
      _ = lam.restrict (⋃ k, A k ×ˢ Set.univ) := by rw [hU]
      _ = Measure.sum ρ := Measure.restrict_iUnion (μ := lam)
            (s := fun k => A k ×ˢ Set.univ)
            (fun i j hij => Set.Disjoint.set_prod_left (hA_disj hij) _ _)
            (fun k => (hA_meas k).prod MeasurableSet.univ)
  have hlamfst_sum : lam.fst = Measure.sum (fun k => lam.fst.restrict (A k)) := by
    calc lam.fst = lam.fst.restrict Set.univ := (Measure.restrict_univ).symm
      _ = lam.fst.restrict (⋃ k, A k) := by rw [hA_union]
      _ = Measure.sum (fun k => lam.fst.restrict (A k)) :=
            Measure.restrict_iUnion (μ := lam.fst) hA_disj hA_meas
  have : IsMarkovKernel ν := hν_markov
  have : ∀ k, IsMarkovKernel (νk k) := hνk_markov
  have hμ_fin : ∀ k, IsFiniteMeasure (lam.fst.restrict (A k)) := by
    intro k
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hμ.measure_lt_top_of_isBounded (hA_bdd k)
  have : ∀ k, SFinite (lam.fst.restrict (A k)) := fun k => by
    have : IsFiniteMeasure (lam.fst.restrict (A k)) := hμ_fin k
    infer_instance
  have hprod_sum : lam.fst ⊗ₘ ν = Measure.sum ρ := by
    calc lam.fst ⊗ₘ ν = (Measure.sum fun k => lam.fst.restrict (A k)) ⊗ₘ ν := by
          rw [← hlamfst_sum]
      _ = Measure.sum (fun k => (lam.fst.restrict (A k)) ⊗ₘ ν) :=
          Measure.compProd_sum_left (μ := fun k => lam.fst.restrict (A k)) (κ := ν)
      _ = Measure.sum (fun k => (lam.fst.restrict (A k)) ⊗ₘ νk k) := by
          apply Measure.sum_congr
          intro k
          refine Measure.compProd_congr (μ := lam.fst.restrict (A k)) ?_
          refine (ae_restrict_iff' (hA_meas k)).2 (Filter.Eventually.of_forall fun s hs => ?_)
          exact gluedKernel_apply_of_mem νk A hA_meas hA_disj hs
      _ = Measure.sum ρ := by
          apply Measure.sum_congr
          intro k
          rw [← hρ_fst k, hdis k]
  refine ⟨ν, hν_markov, ?_⟩
  exact hlam_sum.trans hprod_sum.symm

/-! ### Computing the projection of randomizations -/

/-- Measurability of the map sending a measure on a product to its first marginal. -/
private lemma measurable_measure_fst {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] :
    Measurable (fun μ : Measure (S × T) => μ.fst) :=
  Measure.measurable_map Prod.fst measurable_fst

/-- Reactions of a `ρ`-randomization to evaluating the projection on a measurable set: the
projection and the source agree there almost surely. -/
private lemma ae_eval_fst_eq_of_isRandomization {Ω S T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T]
    {ν : Kernel S T} [IsMarkovKernel ν]
    {η : Ω → Measure (S × T)} {ξ : Ω → Measure S}
    (hR : IsRandomization η ξ ν P) {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, (η ω).fst B = ξ ω B := by
  classical
  let κ : Kernel (Measure S) (Measure (S × T)) := transformKernel (randomizationKernel ν)
  have hmarkovR : IsMarkovKernel (randomizationKernel ν) := by
    unfold randomizationKernel
    infer_instance
  have hmarkovκ : IsMarkovKernel κ :=
    (isTransformKernel_transformKernel (randomizationKernel ν)).1.isMarkovKernel
  have hCD : HasCondDistrib η ξ κ P := hR.hasCondDistrib
  let f : Measure (S × T) → ℝ≥0∞ := fun ζ => ζ.fst B
  have hf : Measurable f :=
    (Measure.measurable_coe hB).comp measurable_measure_fst
  have hCDB : HasCondDistrib (fun ω => (η ω).fst B) ξ (κ.map f) P :=
    hCD.comp_left hf
  let g : Measure S → ℝ≥0∞ := fun μ => μ B
  have hg : Measurable g := Measure.measurable_coe hB
  have hN : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
    measurableSet_isBoundedlyFinite_and_isPointMeasure
  have hξ_N : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := by
    rw [ae_map_iff hR.source.measurable.aemeasurable hN]
    exact hR.source.ae_isBoundedlyFinite.and hR.source.ae_isPointMeasure
  have hker_eq : (κ.map f) =ᵐ[P.map ξ] Kernel.deterministic g hg := by
    filter_upwards [hξ_N] with μ hμ
    rw [Kernel.map_apply κ hf μ]
    have hf_eq : f = g ∘ (fun ζ : Measure (S × T) => ζ.fst) := rfl
    rw [hf_eq, ← Measure.map_map hg measurable_measure_fst,
      transformKernel_randomizationKernel_fst ν hμ.1 hμ.2, Measure.map_dirac' hg]
    exact (Kernel.deterministic_apply hg μ).symm
  have hprod_eq : (P.map ξ) ⊗ₘ (κ.map f) =
      (P.map ξ) ⊗ₘ (Kernel.deterministic g hg) :=
    Measure.compProd_congr hker_eq
  let X : Ω → Measure S × ℝ≥0∞ := fun ω => (ξ ω, (η ω).fst B)
  have hLaw : HasLaw X ((P.map ξ) ⊗ₘ Kernel.deterministic g hg) P :=
    ⟨hCDB.aemeasurable, hCDB.map_eq.trans hprod_eq⟩
  let p : Measure S × ℝ≥0∞ → Prop := fun z => z.2 = g z.1
  have hpmeas : MeasurableSet {z : Measure S × ℝ≥0∞ | p z} :=
    measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  have hbad : P {ω | ¬ p (X ω)} = 0 := by
    have hset_bad : MeasurableSet {z : Measure S × ℝ≥0∞ | ¬ p z} := hpmeas.compl
    rw [hLaw.measure_eq (p := fun z => ¬ p z) hset_bad]
    have hgraph : Measurable (fun μ : Measure S => (μ, g μ)) := measurable_id.prodMk hg
    rw [Measure.compProd_deterministic hg, Measure.map_apply hgraph hset_bad]
    have hempty : (fun μ : Measure S => (μ, g μ)) ⁻¹' {z | ¬ p z} = ∅ := by
      ext μ
      simp [p]
    rw [hempty, measure_empty]
  exact ae_iff.mpr hbad

/-- A `ν`-randomization of a point process on `S` has almost surely the same projection as its
source. -/
private lemma ae_fst_eq_of_isRandomization {Ω S T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T]
    {ν : Kernel S T} [IsMarkovKernel ν]
    {η : Ω → Measure (S × T)} {ξ : Ω → Measure S}
    (hR : IsRandomization η ξ ν P) :
    ∀ᵐ ω ∂P, (η ω).fst = ξ ω := by
  classical
  let κ : Kernel (Measure S) (Measure (S × T)) := transformKernel (randomizationKernel ν)
  have hmarkovR : IsMarkovKernel (randomizationKernel ν) := by
    unfold randomizationKernel
    infer_instance
  have hmarkovκ : IsMarkovKernel κ :=
    (isTransformKernel_transformKernel (randomizationKernel ν)).1.isMarkovKernel
  have hCD : HasCondDistrib η ξ κ P := hR.hasCondDistrib
  have hξ_N : ∀ᵐ μ ∂(P.map ξ), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure := by
    have hN : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure} :=
      measurableSet_isBoundedlyFinite_and_isPointMeasure
    rw [ae_map_iff hR.source.measurable.aemeasurable hN]
    exact hR.source.ae_isBoundedlyFinite.and hR.source.ae_isPointMeasure
  -- Each bounded exhaustion set is a.s. finite for the projected randomization.
  have hseq_fin (k : ℕ) : ∀ᵐ ω ∂P, (η ω).fst (LocalizedSpace.seq S k) < ∞ := by
    let f : Measure (S × T) → ℝ≥0∞ := fun ζ => ζ.fst (LocalizedSpace.seq S k)
    have hf : Measurable f :=
      (Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)).comp measurable_measure_fst
    have hCDk : HasCondDistrib (fun ω => (η ω).fst (LocalizedSpace.seq S k)) ξ
        (κ.map f) P := hCD.comp_left hf
    let g : Measure S → ℝ≥0∞ := fun μ => μ (LocalizedSpace.seq S k)
    have hg : Measurable g := Measure.measurable_coe (LocalizedSpace.measurableSet_seq k)
    let hset : Set (Measure S × ℝ≥0∞) := {z | z.2 < ∞}
    have hset_meas : MeasurableSet hset := measurableSet_lt measurable_snd measurable_const
    have htarget_ae : ∀ᵐ z ∂((P.map ξ) ⊗ₘ (κ.map f)), z.2 < ∞ := by
      rw [Measure.ae_compProd_iff hset_meas]
      filter_upwards [hξ_N] with μ hμ
      have hval : ((κ.map f) μ) {y : ℝ≥0∞ | y < ∞} = 1 := by
        rw [Kernel.map_apply κ hf μ]
        have hf_eq : f = g ∘ (fun ζ : Measure (S × T) => ζ.fst) := rfl
        rw [hf_eq, ← Measure.map_map hg measurable_measure_fst,
          transformKernel_randomizationKernel_fst ν hμ.1 hμ.2]
        have hset' : MeasurableSet {m : Measure S | m (LocalizedSpace.seq S k) < ∞} :=
          measurableSet_lt (Measure.measurable_coe (LocalizedSpace.measurableSet_seq k))
            measurable_const
        have hset_lt : MeasurableSet {y : ℝ≥0∞ | y < ∞} :=
          measurableSet_lt measurable_id measurable_const
        rw [Measure.map_apply hg hset_lt]
        have hpre : g ⁻¹' {y : ℝ≥0∞ | y < ∞} =
            {m : Measure S | m (LocalizedSpace.seq S k) < ∞} := rfl
        rw [hpre, Measure.dirac_apply' _ hset']
        simp [hμ.1.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)]
      have hprob : IsProbabilityMeasure ((κ.map f) μ) :=
        (Kernel.IsMarkovKernel.map κ hf).isProbabilityMeasure μ
      have hcomp : ((κ.map f) μ) {y : ℝ≥0∞ | ¬ y < ∞} = 0 := by
        have hset_lt : MeasurableSet {y : ℝ≥0∞ | y < ∞} :=
          measurableSet_lt measurable_id measurable_const
        have huniv : ((κ.map f) μ) Set.univ = 1 := hprob.measure_univ
        rw [show {y : ℝ≥0∞ | ¬ y < ∞} = {y | y < ∞}ᶜ from rfl,
          measure_compl hset_lt (measure_ne_top _ _), huniv, hval, tsub_self]
      exact ae_iff.mpr hcomp
    have hbad : P {ω | ¬ (η ω).fst (LocalizedSpace.seq S k) < ∞} = 0 := by
      rw [hCDk.measure_eq (p := fun z : Measure S × ℝ≥0∞ => ¬ z.2 < ∞) hset_meas.compl]
      exact ae_iff.mp htarget_ae
    exact ae_iff.mpr hbad
  have hη_bf : ∀ᵐ ω ∂P, (η ω).fst.IsBoundedlyFinite := by
    filter_upwards [ae_all_iff.mpr hseq_fin] with ω hω
    exact (Measure.isBoundedlyFinite_iff_seq).2 hω
  -- A countable generating algebra separates boundedly finite measures.
  let C : Set (Set S) := generateSetAlgebra
    (MeasurableSpace.countableGeneratingSet S ∪ Set.range (LocalizedSpace.seq S))
  have hC_alg : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hC_pi : IsPiSystem C := fun s hs t ht _ => hC_alg.inter_mem hs ht
  have hC_count : C.Countable := countable_generateSetAlgebra
    ((MeasurableSpace.countable_countableGeneratingSet (α := S)).union (Set.countable_range _))
  have h_count_gen : MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet S) =
      (inferInstance : MeasurableSpace S) :=
    MeasurableSpace.generateFrom_countableGeneratingSet (α := S)
  have hgenA : MeasurableSpace.generateFrom
      (MeasurableSpace.countableGeneratingSet S ∪ Set.range (LocalizedSpace.seq S)) =
      (inferInstance : MeasurableSpace S) := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro B hB
      rcases hB with hB | ⟨k, rfl⟩
      · have hBm : MeasurableSet[MeasurableSpace.generateFrom
            (MeasurableSpace.countableGeneratingSet S)] B :=
          MeasurableSpace.measurableSet_generateFrom hB
        rwa [h_count_gen] at hBm
      · exact LocalizedSpace.measurableSet_seq k
    · have hle : MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet S) ≤
          MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet S ∪
            Set.range (LocalizedSpace.seq S)) :=
        MeasurableSpace.generateFrom_mono Set.subset_union_left
      rwa [h_count_gen] at hle
  have hgenC : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace S) := by
    change MeasurableSpace.generateFrom
      (generateSetAlgebra (MeasurableSpace.countableGeneratingSet S ∪
        Set.range (LocalizedSpace.seq S))) = _
    rw [generateFrom_generateSetAlgebra_eq]
    exact hgenA
  have hC_meas : ∀ B ∈ C, MeasurableSet B := fun B hB => by
    have hB' : MeasurableSet[MeasurableSpace.generateFrom C] B :=
      MeasurableSpace.measurableSet_generateFrom hB
    rwa [hgenC] at hB'
  have hC_nonempty : C.Nonempty := ⟨∅, hC_alg.empty_mem⟩
  obtain ⟨e, he⟩ := hC_count.exists_eq_range hC_nonempty
  have he_meas : ∀ n, MeasurableSet (e n) := fun n =>
    hC_meas (e n) (by rw [he]; exact Set.mem_range_self n)
  have he_ae : ∀ n, ∀ᵐ ω ∂P, (η ω).fst (e n) = ξ ω (e n) := fun n =>
    ae_eval_fst_eq_of_isRandomization hR (he_meas n)
  have hall : ∀ᵐ ω ∂P, ∀ n, (η ω).fst (e n) = ξ ω (e n) := ae_all_iff.mpr he_ae
  have hξ_bf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := hR.source.ae_isBoundedlyFinite
  filter_upwards [hall, hη_bf, hξ_bf] with ω hω hηbf hξbf
  apply Measure.ext_of_generateFrom_of_iUnion C (LocalizedSpace.seq S) hgenC.symm hC_pi
    LocalizedSpace.iUnion_seq
  · intro n
    exact self_subset_generateSetAlgebra (Set.mem_union_right _ ⟨n, rfl⟩)
  · intro n
    exact (hηbf.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
  · intro B hB
    rw [he] at hB
    obtain ⟨n, rfl⟩ := hB
    exact hω n

/-! ### The multivariate Poisson criteria -/

section MultivariateCriteria

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] [Bornology T] [LocalizedSpace T]

/-- [kallenberg2021], Corollary 15.13: let `ξ` be a point process on `S × T` whose projection
`ξ̄ = ξ (· × T)` on `S` is almost surely simple and finite on bounded sets, with `E ξ̄ {s} = 0` for
all `s`. Then `ξ` is a Poisson process (i) iff its `S`-increments are independent (ii), iff `ξ̄` is
a Poisson process and `ξ` is a `ν`-randomization of it for some probability kernel `ν` from `S` to
`T` (iii). The space `T` is not empty, since otherwise there is no such kernel. -/
theorem multivariatePoissonCriteria_tfae {ξ : Ω → Measure (S × T)} (hξ : IsPointProcess ξ P)
    (hfst : IsRandomMeasure (fun ω ↦ (ξ ω).fst) P) (hs : ∀ᵐ ω ∂P, (ξ ω).fst.IsSimplePointMeasure)
    (h0 : ∀ s, P.bind (fun ω ↦ (ξ ω).fst) {s} = 0) :
    [∃ μ : Measure (S × T), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P,
      HasIndepMarkedMasses ξ P,
      ∃ ν : Kernel S T, IsMarkovKernel ν ∧
        (∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess (fun ω ↦ (ξ ω).fst) μ P) ∧
          IsRandomization ξ (fun ω ↦ (ξ ω).fst) ν P].TFAE := by
  have hAB : (∃ μ : Measure (S × T), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) →
      HasIndepMarkedMasses ξ P := by
    rintro ⟨μ, hμbf, hPois⟩
    have : μ.IsBoundedlyFinite := hμbf
    exact hasIndepMarkedMasses_of_isPoissonProcess hPois
  have hBA : HasIndepMarkedMasses ξ P →
      ∃ μ : Measure (S × T), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P := by
    intro hInd
    have hmarked : IsMarkedPointProcess ξ P :=
      isMarkedPointProcess_of_ae_fst_isSimplePointMeasure hξ hs
    have hExt : IsExtendedPoissonProcess ξ P :=
      (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hmarked).1 hInd
    have h0' : ∀ s : S, P.bind ξ ({s} ×ˢ Set.univ) = 0 := by
      intro s
      have hpre : ({s} ×ˢ Set.univ : Set (S × T)) = Prod.fst ⁻¹' {s} := by
        ext y
        simp
      rw [hpre, ← bind_fst_apply hξ.measurable (measurableSet_singleton s)]
      exact h0 s
    have hPois : IsPoissonProcess ξ (P.bind ξ) P :=
      (isExtendedPoissonProcess_iff_isPoissonProcess hξ.toIsRandomMeasure h0').1 hExt
    have hbf : (P.bind ξ).IsBoundedlyFinite :=
      isBoundedlyFinite_of_isPoissonProcess_of_ae_isBoundedlyFinite hPois hξ.ae_isBoundedlyFinite
    exact ⟨P.bind ξ, hbf, hPois⟩
  have hCA : (∃ ν : Kernel S T, IsMarkovKernel ν ∧
        (∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess (fun ω ↦ (ξ ω).fst) μ P) ∧
          IsRandomization ξ (fun ω ↦ (ξ ω).fst) ν P) →
      ∃ μ : Measure (S × T), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P := by
    rintro ⟨ν, hνmk, ⟨μ, hμbf, hPois_fst⟩, hRand⟩
    have : IsMarkovKernel ν := hνmk
    have : μ.IsBoundedlyFinite := hμbf
    obtain ⟨hbf, hPois⟩ := isPoissonProcess_of_isRandomization hPois_fst hRand
    exact ⟨μ ⊗ₘ ν, hbf, hPois⟩
  have hAC : (∃ μ : Measure (S × T), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) →
      ∃ ν : Kernel S T, IsMarkovKernel ν ∧
        (∃ μ : Measure S, μ.IsBoundedlyFinite ∧ IsPoissonProcess (fun ω ↦ (ξ ω).fst) μ P) ∧
          IsRandomization ξ (fun ω ↦ (ξ ω).fst) ν P := by
    rintro ⟨lam, hlambf, hPois⟩
    let ξbar : Ω → Measure S := fun ω => (ξ ω).fst
    let mubar : Measure S := lam.fst
    have hmubar_bf : mubar.IsBoundedlyFinite := by
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hBb
      have hpre_meas : MeasurableSet (Prod.fst ⁻¹' B : Set (S × T)) := measurable_fst hB
      have hfin : ∀ᵐ ω ∂P, ξ ω (Prod.fst ⁻¹' B) < ∞ := by
        filter_upwards [hfst.ae_isBoundedlyFinite] with ω hω
        have h := hω.measure_lt_top_of_isBounded hBb
        rwa [Measure.fst_apply (ρ := ξ ω) hB] at h
      have hlt : lam (Prod.fst ⁻¹' B) < ∞ :=
        measure_lt_top_of_isPoissonProcess_of_ae_measure_lt_top hPois hpre_meas hfin
      change lam.fst B < ∞
      rwa [Measure.fst_apply (ρ := lam) hB]
    have hmubar_sf : SigmaFinite mubar := Measure.sigmaFinite_of_isBoundedlyFinite mubar
    have hlam_fst_sf : SigmaFinite (lam.map Prod.fst) := hmubar_sf
    have hPois_fst : IsPoissonProcess ξbar mubar P := by
      have h := isPoissonProcess_map_of_measurable (μ := lam) measurable_fst hPois
      simpa [ξbar, mubar, Measure.fst] using h
    have hmubar_fin : mubar.IsBoundedlyFinite := hmubar_bf
    have hξbar_pt : IsPointProcess ξbar P := isPointProcess_of_isPoissonProcess hPois_fst
    obtain ⟨ν, hνmk, hνdis⟩ := exists_markovKernel_disintegration (lam := lam) hmubar_bf
    have hνmkI : IsMarkovKernel ν := hνmk
    have hmubar_finI : mubar.IsBoundedlyFinite := hmubar_bf
    have hmarkovR : IsMarkovKernel (randomizationKernel ν) := by
      unfold randomizationKernel
      infer_instance
    let P0 : Measure (Measure S) := poissonKernel S mubar
    have hP0mk : IsMarkovKernel (poissonKernel S) :=
      (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
    have hP0prob : IsProbabilityMeasure P0 := hP0mk.isProbabilityMeasure mubar
    have hP0pois : IsPoissonProcess (fun m : Measure S => m) mubar P0 :=
      (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess mubar hmubar_bf
    have hP0pt : IsPointProcess (fun m : Measure S => m) P0 :=
      isPointProcess_of_isPoissonProcess hP0pois
    obtain ⟨Ω', m', P', π, η, hP'prob, hπmp, hπsurj, hRandη⟩ :=
      exists_extension_isRandomization (T := T) hP0pt ν
    have hP'probI : IsProbabilityMeasure P' := hP'prob
    have hRandη' : IsRandomization η (fun ω' => π ω') ν P' := hRandη
    have hP'pois_src : IsPoissonProcess (fun ω' => π ω') mubar P' :=
      Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving (f := π) (η := fun m : Measure S => m)
        hπmp hP0pois
    have hη_prod := isPoissonProcess_of_isRandomization hP'pois_src hRandη'
    have hη_pois : IsPoissonProcess η lam P' := by
      have h := hη_prod.2
      rwa [← hνdis] at h
    have hIdηξ : IdentDistrib η ξ P' P :=
      identDistrib_of_isPoissonProcess hη_pois hPois
    have hEqfst : ∀ᵐ ω' ∂P', (η ω').fst = π ω' :=
      ae_fst_eq_of_isRandomization (ξ := fun ω' => π ω') hRandη'
    let κ : Kernel (Measure S) (Measure (S × T)) := transformKernel (randomizationKernel ν)
    have hmarkovκ : IsMarkovKernel κ :=
      (isTransformKernel_transformKernel (randomizationKernel ν)).1.isMarkovKernel
    have hCDπη : HasCondDistrib η (fun ω' => π ω') κ P' := hRandη'.hasCondDistrib
    have hpair_ae : (fun ω' => ((η ω').fst, η ω')) =ᵐ[P'] (fun ω' => (π ω', η ω')) := by
      filter_upwards [hEqfst] with ω' hω'
      rw [hω']
    have hCDη_fst : HasCondDistrib η (fun ω' => (η ω').fst) κ P' := by
      refine ⟨hCDπη.aemeasurable.congr hpair_ae.symm, ?_⟩
      calc P'.map (fun ω' => ((η ω').fst, η ω'))
          = P'.map (fun ω' => (π ω', η ω')) := Measure.map_congr hpair_ae
        _ = (P'.map (fun ω' => π ω')) ⊗ₘ κ := hCDπη.map_eq
        _ = (P'.map (fun ω' => (η ω').fst)) ⊗ₘ κ := by rw [Measure.map_congr hEqfst]
    have hIdFst : IdentDistrib (fun ω' => (η ω').fst) (fun ω => (ξ ω).fst) P' P :=
      hIdηξ.comp measurable_measure_fst
    have hIdPair : IdentDistrib (fun ω' => ((η ω').fst, η ω'))
        (fun ω => ((ξ ω).fst, ξ ω)) P' P :=
      hIdηξ.comp (u := fun μ : Measure (S × T) => (μ.fst, μ))
        (measurable_measure_fst.prodMk measurable_id)
    have hpair_eq : P.map (fun ω => ((ξ ω).fst, ξ ω)) =
        (P.map (fun ω => (ξ ω).fst)) ⊗ₘ κ := by
      rw [← hIdPair.map_eq, hCDη_fst.map_eq, hIdFst.map_eq]
    have hCDξ : HasCondDistrib ξ (fun ω => (ξ ω).fst) κ P :=
      ⟨hIdPair.aemeasurable_snd, hpair_eq⟩
    have hRandξ : IsRandomization ξ ξbar ν P :=
      ⟨hmarkovR, hξbar_pt, hξ, hCDξ⟩
    exact ⟨ν, hνmk, ⟨lam.fst, hmubar_bf, hPois_fst⟩, hRandξ⟩
  tfae_have 1 → 2 := hAB
  tfae_have 2 → 1 := hBA
  tfae_have 1 → 3 := hAC
  tfae_have 3 → 1 := hCA
  tfae_finish

end MultivariateCriteria

end Kallenberg.Internal.PointProcesses
