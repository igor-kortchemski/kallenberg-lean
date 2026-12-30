/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.BinomialProcesses

/-! # Auxiliary results ([kallenberg2021], 15.5 (i))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.CoxAndThinning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] isMarkovKernel_binomialProcessLaw

/-! ### Poisson kernels and boundedly finite point measures -/

section BoundedlyFinitePointMeasures

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- Under the Poisson kernel, almost every measure is a boundedly finite point measure. -/
private lemma ae_mem_isBoundedlyFinite_and_isPointMeasure_poissonKernel (μ : Measure S) :
    ∀ᵐ ν ∂(poissonKernel S μ), ν.IsBoundedlyFinite ∧ ν.IsPointMeasure := by
  have hpk := isPoissonKernel_poissonKernel (S := S)
  by_cases hμ : μ.IsBoundedlyFinite
  · have hμ' : μ.IsBoundedlyFinite := hμ
    have hprob : IsProbabilityMeasure (poissonKernel S μ) :=
      hpk.1.isMarkovKernel.isProbabilityMeasure μ
    have hPP : IsPointProcess (fun m : Measure S => m) (poissonKernel S μ) :=
      isPointProcess_of_isPoissonProcess (hpk.1.isPoissonProcess μ hμ)
    filter_upwards [hPP.ae_isBoundedlyFinite, hPP.ae_isPointMeasure] with ν h1 h2
    exact ⟨h1, h2⟩
  · rw [hpk.1.eq_dirac_zero μ hμ]
    rw [ae_dirac_iff (p := fun ν : Measure S => ν.IsBoundedlyFinite ∧ ν.IsPointMeasure)
      measurableSet_isBoundedlyFinite_and_isPointMeasure]
    exact ⟨inferInstance, fun B _ _ => ⟨0, by simp⟩⟩

end BoundedlyFinitePointMeasures

/-! ### Existence of Cox processes -/

section CoxExistence

variable {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- Under a composition product with the Poisson kernel, the second coordinate is almost surely
a boundedly finite point measure. -/
private lemma ae_mem_isBoundedlyFinite_and_isPointMeasure_compProd_poissonKernel
    {η : Ω → Measure S} (hη : IsRandomMeasure η P) :
    ∀ᵐ z ∂(P ⊗ₘ (poissonKernel S).comap η hη.measurable),
      z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure := by
  have hκmarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hset : MeasurableSet {z : Ω × Measure S | z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure} :=
    (measurableSet_isBoundedlyFinite_and_isPointMeasure (S := S)).preimage measurable_snd
  rw [Measure.ae_compProd_iff hset]
  filter_upwards [hη.ae_isBoundedlyFinite] with ω _
  exact ae_mem_isBoundedlyFinite_and_isPointMeasure_poissonKernel (S := S) (η ω)

/-- [kallenberg2021], Theorem 15.5 (i): for every random measure `η` on `S` there is a Cox process
directed by `η`, on an extension of the probability space, whose values are boundedly finite point
measures for every sample point. -/
theorem exists_extension_isCoxProcess {η : Ω → Measure S} (hη : IsRandomMeasure η P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (ξ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ ω, (ξ ω).IsBoundedlyFinite ∧ (ξ ω).IsPointMeasure) ∧
        IsCoxProcess ξ (fun ω ↦ η (π ω)) P' := by
  classical
  have hκmarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let K : Kernel Ω (Measure S) := (poissonKernel S).comap η hη.measurable
  let P' : Measure (Ω × Measure S) := P ⊗ₘ K
  let π : Ω × Measure S → Ω := Prod.fst
  let N : Set (Measure S) := {μ | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure}
  have hN : MeasurableSet N := measurableSet_isBoundedlyFinite_and_isPointMeasure
  let ξ : Ω × Measure S → Measure S := fun z => if z.2 ∈ N then z.2 else 0
  have hξ_meas : Measurable ξ := by
    refine Measurable.ite (hN.preimage measurable_snd) measurable_snd measurable_const
  have hξ_mem : ∀ z : Ω × Measure S, (ξ z).IsBoundedlyFinite ∧ (ξ z).IsPointMeasure := by
    intro z
    by_cases hz : z.2 ∈ N
    · have hzg : z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure := hz
      simpa [ξ, hz] using hzg
    · simp only [ξ, hz, ↓reduceIte]
      exact ⟨inferInstance, fun B _ _ => ⟨0, by simp⟩⟩
  have hae_mem : ∀ᵐ z ∂P', z.2 ∈ N :=
    ae_mem_isBoundedlyFinite_and_isPointMeasure_compProd_poissonKernel (P := P) hη
  have hξ_eq : ξ =ᵐ[P'] Prod.snd := by
    filter_upwards [hae_mem] with z hz
    simp [ξ, hz]
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P :=
    ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hsurj : Function.Surjective π := fun ω => ⟨(ω, 0), rfl⟩
  refine ⟨Ω × Measure S, inferInstance, P', π, ξ, hP', hπ, hsurj, hξ_mem, ?_⟩
  refine ⟨?_, hξ_meas, ?_⟩
  · refine ⟨hη.measurable.comp measurable_fst, ?_⟩
    have hset : MeasurableSet {ω : Ω | (η ω).IsBoundedlyFinite} :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage hη.measurable
    have h := Measure.ae_compProd_of_ae_fst K (p := fun ω => (η ω).IsBoundedlyFinite)
      hset hη.ae_isBoundedlyFinite
    simpa [P', π, Function.comp_def] using h
  · unfold HasCondDistrib
    let f : Ω × Measure S → Measure S × Measure S := fun z => (η z.1, ξ z)
    have hf_meas : Measurable f :=
      (hη.measurable.comp measurable_fst).prodMk hξ_meas
    refine ⟨hf_meas.aemeasurable, ?_⟩
    have hmix : P'.map (fun z : Ω × Measure S => η z.1) = P.map η := by
      have hcomp : (fun z : Ω × Measure S => η z.1) = η ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hη.measurable measurable_fst, hπ.map_eq]
    have hmap_id : P'.map (fun z : Ω × Measure S => (η z.1, z.2)) =
        (P.map η) ⊗ₘ poissonKernel S := by
      have h := map_compProd_comap (P := P) (κ := poissonKernel S) (f := η) hη.measurable
      simpa [P', K, Prod.map_def] using h
    have hmap : P'.map f = P'.map (fun z : Ω × Measure S => (η z.1, z.2)) := by
      apply Measure.map_congr
      filter_upwards [hae_mem] with z hz
      simp [f, ξ, hz]
    change P'.map f = (P'.map (fun z : Ω × Measure S => η z.1)) ⊗ₘ poissonKernel S
    rw [hmap, hmap_id, hmix]

end CoxExistence

/-! ### The law of a Cox process -/

section CoxLaw

variable {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Theorem 15.5 (i), as a law: the coordinates of `Q ⊗ₘ poissonKernel S` are a
directing measure with law `Q` and a Cox process directed by it. -/
theorem isCoxProcess_snd_fst (Q : Measure (Measure S)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    HasLaw Prod.fst Q (Q ⊗ₘ poissonKernel S) ∧
      IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S) Prod.fst
        (Q ⊗ₘ poissonKernel S) := by
  have _ : StandardBorelSpace S := inferInstance
  have hκmarkov : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let P' := Q ⊗ₘ poissonKernel S
  have hfst : P'.map Prod.fst = Q := Measure.fst_compProd Q (poissonKernel S)
  have hfst_meas : Measurable (Prod.fst : Measure S × Measure S → Measure S) := measurable_fst
  have hlaw : HasLaw Prod.fst Q P' := ⟨hfst_meas.aemeasurable, hfst⟩
  refine ⟨hlaw, ?_⟩
  refine ⟨⟨measurable_fst, ?_⟩, measurable_snd, ?_⟩
  · have hset : MeasurableSet {μ : Measure S | μ.IsBoundedlyFinite} :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
    have h := Measure.ae_compProd_of_ae_fst (poissonKernel S) (p := fun μ => μ.IsBoundedlyFinite)
      hset hQ
    simpa [P'] using h
  · unfold HasCondDistrib
    refine ⟨(measurable_fst.prodMk measurable_snd).aemeasurable, ?_⟩
    change P'.map (fun z : Measure S × Measure S => (z.1, z.2)) =
      (P'.map Prod.fst) ⊗ₘ poissonKernel S
    rw [hfst]
    have hid : (fun z : Measure S × Measure S => (z.1, z.2)) = id := rfl
    rw [hid, Measure.map_id]

end CoxLaw

/-! ### Existence of mixed binomial processes -/

section MixedBinomialExistence

variable {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-- [kallenberg2021], before Theorem 15.5: for every probability measure `μ` on `S` and every
random variable `κ` in `ℤ₊` there is a mixed binomial process based on `μ` and `κ`, on an extension
of the probability space. -/
theorem exists_extension_isMixedBinomialProcess (μ : Measure S) [IsProbabilityMeasure μ]
    {κ : Ω → ℕ} (hκ : Measurable κ) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (ξ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsMixedBinomialProcess ξ μ (fun ω ↦ κ (π ω)) P' := by
  classical
  let Q : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ => μ)
  have hQ : IsProbabilityMeasure Q := inferInstance
  let P' : Measure (Ω × (ℕ → S)) := P.prod Q
  let π : Ω × (ℕ → S) → Ω := Prod.fst
  let ξ : Ω × (ℕ → S) → Measure S := fun z => initialEmpiricalMeasure (κ z.1) z.2
  have hpair_meas : Measurable (fun z : Ω × (ℕ → S) => (κ z.1, z.2)) :=
    Measurable.prodMk (hκ.comp measurable_fst) measurable_snd
  have hξ_meas : Measurable ξ := by
    have h := Measurable.comp (g := fun p : ℕ × (ℕ → S) => initialEmpiricalMeasure p.1 p.2)
      measurable_initialEmpiricalMeasure_joint hpair_meas
    simpa [ξ, Function.comp_def] using h
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P := measurePreserving_fst
  have hsurj : Function.Surjective π := by
    obtain ⟨s₀⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    intro ω
    exact ⟨(ω, fun _ => s₀), rfl⟩
  refine ⟨Ω × (ℕ → S), inferInstance, P', π, ξ, hP', hπ, hsurj, ?_⟩
  refine ⟨hξ_meas, hκ.comp measurable_fst, inferInstance, ?_⟩
  let K := Kernel.ofFunOfCountable (binomialProcessLaw μ)
  unfold HasCondDistrib
  have hmix : P'.map (fun z : Ω × (ℕ → S) => κ z.1) = P.map κ := by
    have hcomp : (fun z : Ω × (ℕ → S) => κ z.1) = κ ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hκ measurable_fst, hπ.map_eq]
  let Φ : ℕ × (ℕ → S) → ℕ × Measure S := fun q => (q.1, initialEmpiricalMeasure q.1 q.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk measurable_initialEmpiricalMeasure_joint
  have hstep : P'.map (fun z : Ω × (ℕ → S) => (κ z.1, z.2)) = (P.map κ).prod Q := by
    have h := Measure.map_prod_map P Q hκ measurable_id
    simpa [P', Q, Prod.map_def] using h.symm
  have hmap : P'.map (fun z : Ω × (ℕ → S) => (κ z.1, ξ z)) =
      (P.map κ) ⊗ₘ K := by
    have hcomp : (fun z : Ω × (ℕ → S) => (κ z.1, ξ z)) =
        Φ ∘ (fun z : Ω × (ℕ → S) => (κ z.1, z.2)) := rfl
    have hmeas : Measurable (fun z : Ω × (ℕ → S) => (κ z.1, z.2)) :=
      (hκ.comp measurable_fst).prodMk measurable_snd
    rw [hcomp, ← Measure.map_map hΦ hmeas, hstep]
    exact prod_map_initialEmpiricalMeasure_eq_compProd (μ := μ) (A := P.map κ)
  refine ⟨(((hκ.comp measurable_fst).prodMk hξ_meas)).aemeasurable, ?_⟩
  change P'.map (fun z : Ω × (ℕ → S) => (κ z.1, ξ z)) =
    (P'.map (fun z : Ω × (ℕ → S) => κ z.1)) ⊗ₘ K
  rw [hmix, hmap]

end MixedBinomialExistence

end Kallenberg.Internal.PointProcesses
