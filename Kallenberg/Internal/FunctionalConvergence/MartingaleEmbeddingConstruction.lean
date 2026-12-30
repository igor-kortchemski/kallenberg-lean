/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.FunctionalConvergence.DefinitionsMartingaleEmbedding
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingSequences
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Kallenberg.Internal.FunctionalConvergence.ConditionalLawChainEmbedding
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Auxiliary results: Embedding of a martingale in a Brownian motion on an extension

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MartingaleEmbedding`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Preorder
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

section MartingaleKernels

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The vector of values of a discrete-time process up to time `n`. -/
private def pastValues (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Finset.Iic n → ℝ :=
  fun k ↦ M k ω

/-- The increment of a discrete-time process between `n` and `n + 1`. -/
private def increment (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  M (n + 1) ω - M n ω

private lemma measurable_pastValues {M : ℕ → Ω → ℝ} (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (pastValues M n) :=
  measurable_pi_iff.2 fun k ↦ hM (k : ℕ)

private lemma measurable_increment {M : ℕ → Ω → ℝ} (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (increment M n) :=
  (hM (n + 1)).sub (hM n)

private lemma integrable_increment {𝓗 : Filtration ℕ m}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓗 P) (n : ℕ) :
    Integrable (increment M n) P :=
  (hM.integrable (n + 1)).sub (hM.integrable n)

private lemma condExp_increment_eq_zero {𝓗 : Filtration ℕ m}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓗 P) (n : ℕ) :
    P[increment M n | 𝓗 n] =ᵐ[P] 0 := by
  have hsub := condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (𝓗 n)
  have h1 : P[M (n + 1) | 𝓗 n] =ᵐ[P] M n := hM.condExp_ae_eq (Nat.le_succ n)
  have h2 : P[M n | 𝓗 n] =ᵐ[P] M n := hM.condExp_ae_eq le_rfl
  refine hsub.trans ?_
  filter_upwards [h1, h2] with ω h1ω h2ω
  simp [h1ω, h2ω]

private lemma comap_pastValues_le {𝓗 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓗 P) (n : ℕ) :
    MeasurableSpace.comap (pastValues M n) inferInstance ≤ 𝓗 n := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun k ↦ ?_
  rw [MeasurableSpace.comap_comp]
  have hMk : Measurable[𝓗 n] (M (k : ℕ)) :=
    ((hM.stronglyAdapted (k : ℕ)).mono (𝓗.mono (Finset.mem_Iic.mp k.property))).measurable
  exact measurable_iff_comap_le.1 hMk

private lemma condExp_increment_comap_values_eq_zero [IsProbabilityMeasure P] {𝓗 : Filtration ℕ m}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓗 P) (n : ℕ) :
    P[increment M n |
      MeasurableSpace.comap (pastValues M n) inferInstance] =ᵐ[P] 0 := by
  have hle : MeasurableSpace.comap (pastValues M n) inferInstance ≤ 𝓗 n :=
    comap_pastValues_le hM n
  have htower := condExp_condExp_of_le (μ := P) (f := increment M n) hle (𝓗.le n)
  have hzero : P[P[increment M n | 𝓗 n] |
      MeasurableSpace.comap (pastValues M n) inferInstance] =ᵐ[P] 0 := by
    refine (condExp_congr_ae (condExp_increment_eq_zero hM n)).trans ?_
    simp
  exact htower.symm.trans hzero

/-- The set of parameter values at which a kernel has an integrable identity with mean zero. -/
private def goodSet (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ) : Set (Finset.Iic n → ℝ) :=
  {h | Integrable id (κ h) ∧ ∫ y, y ∂κ h = 0}

private lemma measurableSet_goodSet (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ)
    [IsMarkovKernel κ] : MeasurableSet (goodSet n κ) := by
  classical
  unfold goodSet
  refine (measurableSet_kernel_integrable (κ := κ)
    (f := fun (_ : Finset.Iic n → ℝ) (y : ℝ) ↦ y)
    measurable_snd.stronglyMeasurable).inter ?_
  exact measurableSet_eq_fun
    (StronglyMeasurable.integral_kernel (κ := κ) (f := fun y : ℝ ↦ y)
      stronglyMeasurable_id).measurable
    stronglyMeasurable_const.measurable

open Classical in
/-- The kernel `κ` where good, and the Dirac mass at `0` elsewhere. -/
private noncomputable def goodKernel (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ)
    [IsMarkovKernel κ] : Kernel (Finset.Iic n → ℝ) ℝ :=
  Kernel.piecewise (measurableSet_goodSet n κ) κ
    (Kernel.deterministic (fun _ : Finset.Iic n → ℝ ↦ (0 : ℝ)) measurable_const)

private lemma isMarkovKernel_goodKernel (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ)
    [IsMarkovKernel κ] : IsMarkovKernel (goodKernel n κ) := by
  rw [goodKernel]
  infer_instance

open Classical in
private lemma goodKernel_apply (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ) [IsMarkovKernel κ]
    (h : Finset.Iic n → ℝ) :
    goodKernel n κ h = if h ∈ goodSet n κ then κ h else Measure.dirac (0 : ℝ) := by
  rw [goodKernel, Kernel.piecewise_apply, Kernel.deterministic_apply]

open Classical in
private lemma integrable_id_goodKernel (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ)
    [IsMarkovKernel κ] (h : Finset.Iic n → ℝ) :
    Integrable id (goodKernel n κ h) := by
  rw [goodKernel_apply]
  split_ifs with hh
  · exact hh.1
  · exact integrable_dirac (by simp)

open Classical in
private lemma integral_id_goodKernel (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ)
    [IsMarkovKernel κ] (h : Finset.Iic n → ℝ) :
    ∫ y, y ∂goodKernel n κ h = 0 := by
  rw [goodKernel_apply]
  split_ifs with hh
  · exact hh.2
  · simp

open Classical in
private lemma goodKernel_ae_eq (n : ℕ) (κ : Kernel (Finset.Iic n → ℝ) ℝ) [IsMarkovKernel κ]
    {ν : Measure (Finset.Iic n → ℝ)} (hgood : ∀ᵐ h ∂ν, h ∈ goodSet n κ) :
    goodKernel n κ =ᵐ[ν] κ := by
  filter_upwards [hgood] with h hh
  rw [goodKernel_apply]
  simp [hh]

/-- For a discrete-time martingale, the conditional laws of the increments given the past values
are, modified off a null set, centered probability kernels with integrable identity, and they
disintegrate the joint law of the past values and the increment. -/
private lemma exists_centered_kernel_law [IsProbabilityMeasure P] {𝓗 : Filtration ℕ m}
    {M : ℕ → Ω → ℝ} (hM : Martingale M 𝓗 P) :
    ∃ μ : ∀ n, Kernel (Finset.Iic n → ℝ) ℝ,
      (∀ n, IsMarkovKernel (μ n)) ∧
      (∀ n h, Integrable id (μ n h)) ∧
      (∀ n h, ∫ y, y ∂μ n h = 0) ∧
      ∀ n, P.map (fun ω ↦ (pastValues M n ω, increment M n ω)) =
        P.map (pastValues M n) ⊗ₘ μ n := by
  classical
  have hMmeas : ∀ n, Measurable (M n) := fun n =>
    ((hM.stronglyAdapted n).mono (𝓗.le n)).measurable
  let κ : ∀ n, Kernel (Finset.Iic n → ℝ) ℝ := fun n ↦
    condDistrib (increment M n) (pastValues M n) P
  let μ : ∀ n, Kernel (Finset.Iic n → ℝ) ℝ := fun n ↦ goodKernel n (κ n)
  have hμmarkov : ∀ n, IsMarkovKernel (μ n) := fun n ↦
    isMarkovKernel_goodKernel n (κ n)
  refine ⟨μ, hμmarkov, ?_, ?_, ?_⟩
  · intro n h
    exact integrable_id_goodKernel n (κ n) h
  · intro n h
    exact integral_id_goodKernel n (κ n) h
  · intro n
    have hV : Measurable (pastValues M n) := measurable_pastValues hMmeas n
    have hD : Measurable (increment M n) := measurable_increment hMmeas n
    have hDint : Integrable (increment M n) P := integrable_increment hM n
    have hpair_meas : Measurable fun ω ↦
        (pastValues M n ω, increment M n ω) := hV.prodMk hD
    have hf_int : Integrable (Prod.snd : (Finset.Iic n → ℝ) × ℝ → ℝ)
        (P.map fun ω ↦ (pastValues M n ω, increment M n ω)) := by
      refine (integrable_map_measure (f := fun ω ↦
          (pastValues M n ω, increment M n ω)) (g := Prod.snd)
        measurable_snd.stronglyMeasurable.aestronglyMeasurable hpair_meas.aemeasurable).2 ?_
      simpa [Function.comp_def] using hDint
    have hae_int : ∀ᵐ h ∂(P.map (pastValues M n)), Integrable id (κ n h) := by
      have h := hf_int.condDistrib_ae_map (X := pastValues M n)
        (Y := increment M n) (μ := P) hV.aemeasurable hD.aemeasurable
      filter_upwards [h] with x hx
      change Integrable (fun y : ℝ ↦ y) (κ n x)
      exact hx
    have hcondint : P[increment M n |
        MeasurableSpace.comap (pastValues M n) inferInstance] =ᵐ[P]
          fun ω ↦ ∫ y, y ∂κ n (pastValues M n ω) :=
      condExp_ae_eq_integral_condDistrib' (μ := P) (X := pastValues M n) hV hDint
    have hzero := condExp_increment_comap_values_eq_zero hM n
    have hfunc : (fun ω ↦ ∫ y, y ∂κ n (pastValues M n ω)) =ᵐ[P] 0 :=
      hcondint.symm.trans hzero
    have hae_mean : ∀ᵐ h ∂(P.map (pastValues M n)), ∫ y, y ∂κ n h = 0 := by
      have hmeas_int : Measurable fun h ↦ ∫ y, y ∂κ n h :=
        (StronglyMeasurable.integral_kernel (κ := κ n) (f := fun y : ℝ ↦ y)
          stronglyMeasurable_id).measurable
      rw [ae_map_iff hV.aemeasurable (measurableSet_eq_fun hmeas_int measurable_const)]
      exact hfunc
    have hgood : ∀ᵐ h ∂(P.map (pastValues M n)), h ∈ goodSet n (κ n) := by
      filter_upwards [hae_int, hae_mean] with h h1 h2 using ⟨h1, h2⟩
    have hdis : P.map (fun ω ↦ (pastValues M n ω, increment M n ω)) =
        P.map (pastValues M n) ⊗ₘ κ n :=
      (compProd_map_condDistrib hV.aemeasurable hD.aemeasurable).symm
    have hae_eq : μ n =ᵐ[P.map (pastValues M n)] κ n :=
      goodKernel_ae_eq n (κ n) hgood
    change P.map (fun ω ↦ (pastValues M n ω, increment M n ω)) =
      P.map (pastValues M n) ⊗ₘ μ n
    rw [hdis, ← Measure.compProd_congr hae_eq]

end MartingaleKernels

section SequenceLaws

/-- Extend a vector of values up to time `n` by one increment. -/
private def extendValues (n : ℕ) (p : (Finset.Iic n → ℝ) × ℝ) :
    Finset.Iic (n + 1) → ℝ :=
  fun k ↦ if h : (k : ℕ) ≤ n then p.1 ⟨(k : ℕ), Finset.mem_Iic.mpr h⟩
    else p.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩ + p.2

private lemma measurable_extendValues (n : ℕ) : Measurable (extendValues n) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases h : (k : ℕ) ≤ n <;> simp only [extendValues, h, ↓reduceDIte] <;> fun_prop

private lemma extendValues_pastValues {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    extendValues n (pastValues M n ω, increment M n ω) = pastValues M (n + 1) ω := by
  funext k
  by_cases h : (k : ℕ) ≤ n
  · simp [extendValues, h, pastValues]
  · have hk : (k : ℕ) = n + 1 := by
      have hk1 : (k : ℕ) ≤ n + 1 := Finset.mem_Iic.mp k.property
      omega
    simp [extendValues, pastValues, increment, hk]

private lemma map_pastValues_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ → Ω → ℝ}
    (h0 : M 0 =ᵐ[P] 0) : P.map (pastValues M 0) = Measure.dirac 0 := by
  have h : pastValues M 0 =ᵐ[P] fun _ ↦ 0 := by
    filter_upwards [h0] with ω hω
    funext k
    have hk : k.1 = 0 := Nat.le_zero.mp (Finset.mem_Iic.mp k.property)
    simp [pastValues, hk, hω]
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

private lemma map_pastValues_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ → Ω → ℝ} (hM : ∀ n, Measurable (M n))
    (n : ℕ) : P.map (pastValues M (n + 1)) = (P.map fun ω ↦ (pastValues M n ω, increment M n ω)).map (extendValues n) := by
  rw [Measure.map_map (measurable_extendValues n) ((measurable_pastValues hM n).prodMk (measurable_increment hM n))]
  exact congrArg P.map (funext fun ω ↦ (extendValues_pastValues M n ω).symm)

/-- Two sequences of variables have the same law if their vectors of values up to every time `n` do.
-/
private lemma identDistrib_of_map_pastValues {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {Q : Measure E} [IsProbabilityMeasure P] {M : ℕ → Ω → ℝ} {N : ℕ → E → ℝ} (hM : ∀ n, Measurable (M n))
    (hN : ∀ n, Measurable (N n)) (h : ∀ n, P.map (pastValues M n) = Q.map (pastValues N n)) :
    IdentDistrib (fun ω n ↦ M n ω) (fun x n ↦ N n x) P Q := by
  have hM' : Measurable fun ω n ↦ M n ω := measurable_pi_iff.2 hM
  have hN' : Measurable fun x n ↦ N n x := measurable_pi_iff.2 hN
  refine ⟨hM'.aemeasurable, hN'.aemeasurable, ?_⟩
  refine IsProjectiveLimit.unique (P := fun I ↦ (P.map fun ω n ↦ M n ω).map I.restrict) (fun I ↦ rfl) fun I ↦ ?_
  have hI : I ⊆ Finset.Iic (I.sup id) := fun i hi ↦ Finset.mem_Iic.2 (Finset.le_sup (f := id) hi)
  have hr : Measurable (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hI) := Finset.measurable_restrict₂ hI
  have h' := congrArg (fun ρ ↦ ρ.map (Finset.restrict₂ (π := fun _ : ℕ ↦ ℝ) hI)) (h (I.sup id))
  simp only [Measure.map_map hr (measurable_pastValues hM _), Measure.map_map hr (measurable_pastValues hN _)] at h'
  change (Q.map fun x n ↦ N n x).map I.restrict = (P.map fun ω n ↦ M n ω).map I.restrict
  rw [Measure.map_map (Finset.measurable_restrict I) hM', Measure.map_map (Finset.measurable_restrict I) hN']
  exact h'.symm

/-- The pairs `(N k, T k)`, `k ≤ n`, for a sequence of variables `N` and a sequence of times `T`. -/
private def pastPairs {E : Type*} (N : ℕ → E → ℝ) (T : ℕ → E → ℝ≥0) (n : ℕ) (x : E) :
    Finset.Iic n → ℝ × ℝ≥0 :=
  fun k ↦ (N k x, T k x)

/-- The increments of `T` and `N` between `n` and `n + 1`. -/
private def nextPair {E : Type*} (N : ℕ → E → ℝ) (T : ℕ → E → ℝ≥0) (n : ℕ) (x : E) : ℝ≥0 × ℝ :=
  (T (n + 1) x - T n x, increment N n x)

private def projectPastPairs (n : ℕ) (h : Finset.Iic n → ℝ × ℝ≥0) :
    Finset.Iic n → ℝ :=
  fun k ↦ (h k).1

private lemma measurable_projectPastPairs (n : ℕ) : Measurable (projectPastPairs n) :=
  measurable_pi_iff.2 fun k ↦ measurable_fst.comp (measurable_pi_apply k)

variable {E : Type*} [MeasurableSpace E] {Q : Measure E} {N : ℕ → E → ℝ} {T : ℕ → E → ℝ≥0}
  {μ : ∀ n : ℕ, Kernel (Finset.Iic n → ℝ) ℝ} {K : ∀ n : ℕ, Kernel (Finset.Iic n → ℝ) (ℝ≥0 × ℝ)}

private lemma measurable_pastPairs (hN : ∀ n, Measurable (N n)) (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    Measurable (pastPairs N T n) :=
  measurable_pi_iff.2 fun k ↦ (hN (k : ℕ)).prodMk (hT (k : ℕ))

private lemma measurable_nextPair (hN : ∀ n, Measurable (N n)) (hT : ∀ n, Measurable (T n)) (n : ℕ) :
    Measurable (nextPair N T n) :=
  ((hT (n + 1)).sub (hT n)).prodMk (measurable_increment hN n)

/-- If the increments of `T` and `N` have the conditional law `K n` given the past pairs, and the
second marginal of `K n` is `μ n`, then the increment of `N` has the conditional law `μ n` given the
past values of `N`. -/
private lemma map_pastValues_increment [SFinite Q] (hN : ∀ n, Measurable (N n)) (hT : ∀ n, Measurable (T n)) (n : ℕ)
    [IsMarkovKernel (K n)] (hKmap : ∀ h, (K n h).map Prod.snd = μ n h)
    (hKjoint : Q.map (fun x ↦ (pastPairs N T n x, nextPair N T n x)) =
      (Q.map (pastPairs N T n)) ⊗ₘ ((K n).comap (projectPastPairs n) (measurable_projectPastPairs n))) :
    Q.map (fun x ↦ (pastValues N n x, increment N n x)) = (Q.map (pastValues N n)) ⊗ₘ μ n := by
  have hpast := measurable_pastPairs hN hT n
  have hproj := measurable_projectPastPairs n
  have hK : (K n).map Prod.snd = μ n := by
    ext1 h
    rw [Kernel.map_apply _ measurable_snd, hKmap h]
  have h1 := congrArg (fun ρ ↦ (ρ.map (Prod.map (projectPastPairs n) id)).map (Prod.map id Prod.snd)) hKjoint
  simp only [Internal.PointProcesses.map_compProd_comap hproj, ← Measure.compProd_map measurable_snd, hK, Measure.map_map hproj hpast] at h1
  rw [Measure.map_map (hproj.prodMap measurable_id) (hpast.prodMk (measurable_nextPair hN hT n)),
    Measure.map_map (measurable_id.prodMap measurable_snd)
      ((hproj.prodMap measurable_id).comp (hpast.prodMk (measurable_nextPair hN hT n)))] at h1
  exact h1

/-- If `M` and `N` start at `0` and their increments have the same conditional laws `μ n` given the
past values, then the two sequences have the same law. -/
private lemma identDistrib_of_kernels {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {M : ℕ → Ω → ℝ} (hM : ∀ n, Measurable (M n)) (hN : ∀ n, Measurable (N n))
    (hT : ∀ n, Measurable (T n)) (hM0 : M 0 =ᵐ[P] 0) (hN0 : N 0 =ᵐ[Q] 0) (hKmarkov : ∀ n, IsMarkovKernel (K n))
    (hKmap : ∀ n h, (K n h).map Prod.snd = μ n h)
    (hμlaw : ∀ n, P.map (fun ω ↦ (pastValues M n ω, increment M n ω)) = P.map (pastValues M n) ⊗ₘ μ n)
    (hKjoint : ∀ n, Q.map (fun x ↦ (pastPairs N T n x, nextPair N T n x)) =
      (Q.map (pastPairs N T n)) ⊗ₘ ((K n).comap (projectPastPairs n) (measurable_projectPastPairs n))) :
    IdentDistrib (fun ω n ↦ M n ω) (fun x n ↦ N n x) P Q := by
  refine identDistrib_of_map_pastValues hM hN fun n ↦ ?_
  induction n with
  | zero => rw [map_pastValues_zero hM0, map_pastValues_zero hN0]
  | succ n ih =>
    have := hKmarkov n
    rw [map_pastValues_succ hM, map_pastValues_succ hN, hμlaw n, map_pastValues_increment hN hT n (hKmap n) (hKjoint n), ih]

end SequenceLaws

section ExtensionStep

/-- Conditional expectations, given the past pairs, of functions of the past pairs and the next
increments, for variables `M` and times `T n ∘ η` on a space that `η` maps to `E`. -/
private lemma condLExp_pair_pullback {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure E} {M : ℕ → Ω → ℝ} {N : ℕ → E → ℝ} {T : ℕ → E → ℝ≥0} {K : ∀ n, Kernel (Finset.Iic n → ℝ) (ℝ≥0 × ℝ)}
    {η : Ω → E} (hη : MeasurePreserving η P Q) (hM : ∀ n, Measurable (M n)) (hN : ∀ n, Measurable (N n))
    (hT : ∀ n, Measurable (T n)) (hKmarkov : ∀ n, IsMarkovKernel (K n))
    (hKjoint : ∀ n, Q.map (fun x ↦ (pastPairs N T n x, nextPair N T n x)) =
      (Q.map (pastPairs N T n)) ⊗ₘ ((K n).comap (projectPastPairs n) (measurable_projectPastPairs n)))
    (hMN : ∀ᵐ ω ∂P, ∀ n, M n ω = N n (η ω)) (n : ℕ)
    {f : (Finset.Iic n → ℝ × ℝ≥0) × (ℝ≥0 × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    P⁻[fun ω ↦ f (pastPairs M (fun k ω ↦ T k (η ω)) n ω, nextPair M (fun k ω ↦ T k (η ω)) n ω) |
      MeasurableSpace.comap (pastPairs M (fun k ω ↦ T k (η ω)) n) inferInstance] =ᵐ[P]
      fun ω ↦ ∫⁻ q, f (pastPairs M (fun k ω ↦ T k (η ω)) n ω, q) ∂K n (pastValues M n ω) := by
  have hTη (k : ℕ) : Measurable fun ω ↦ T k (η ω) := (hT k).comp hη.measurable
  have hpast : pastPairs M (fun k ω ↦ T k (η ω)) n =ᵐ[P] pastPairs N T n ∘ η := by
    filter_upwards [hMN] with ω hω
    exact funext fun k ↦ Prod.ext (hω k) rfl
  have hpair : (fun ω ↦ (pastPairs M (fun k ω ↦ T k (η ω)) n ω, nextPair M (fun k ω ↦ T k (η ω)) n ω)) =ᵐ[P]
      (fun x ↦ (pastPairs N T n x, nextPair N T n x)) ∘ η := by
    filter_upwards [hpast, hMN] with ω h1 h2
    exact Prod.ext h1 (Prod.ext rfl (congrArg₂ (· - ·) (h2 (n + 1)) (h2 n)))
  have h := hKjoint n
  rw [← hη.map_eq, Measure.map_map ((measurable_pastPairs hN hT n).prodMk (measurable_nextPair hN hT n)) hη.measurable,
    Measure.map_map (measurable_pastPairs hN hT n) hη.measurable, ← Measure.map_congr hpair, ← Measure.map_congr hpast] at h
  have := hKmarkov n
  exact condLExp_ae_eq_lintegral_of_disintegration (measurable_pastPairs hM hTη n) (measurable_nextPair hM hTη n) h hf

/-- Conditional expectations, given the past values of `M ∘ π`, of functions of these values and the
next increment, for a measure preserving map `π`. -/
private lemma condLExp_increment_pullback {Ω' Ω : Type*} [MeasurableSpace Ω'] [MeasurableSpace Ω]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {P : Measure Ω}
    {M : ℕ → Ω → ℝ} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (hM : ∀ n, Measurable (M n)) {μ : ∀ n, Kernel (Finset.Iic n → ℝ) ℝ}
    (hμmarkov : ∀ n, IsMarkovKernel (μ n))
    (hμlaw : ∀ n, P.map (fun ω ↦ (pastValues M n ω, increment M n ω)) = P.map (pastValues M n) ⊗ₘ μ n)
    (n : ℕ) {f : (Finset.Iic n → ℝ) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    P'⁻[fun ω ↦ f (pastValues M n (π ω), increment M n (π ω)) |
      MeasurableSpace.comap (fun ω ↦ pastValues M n (π ω)) inferInstance] =ᵐ[P']
      fun ω ↦ ∫⁻ y, f (pastValues M n (π ω), y) ∂μ n (pastValues M n (π ω)) := by
  have hV := measurable_pastValues hM n
  have hD := measurable_increment hM n
  have h := hμlaw n
  rw [← hπ.map_eq, Measure.map_map (hV.prodMk hD) hπ.measurable, Measure.map_map hV hπ.measurable] at h
  have := hμmarkov n
  exact condLExp_ae_eq_lintegral_of_disintegration (hV.comp hπ.measurable) (hD.comp hπ.measurable) h hf

end ExtensionStep

/-- [kallenberg2021], Theorem 22.16: a discrete-time martingale with `M 0 = 0` can be embedded in a
Brownian motion with optional times on an extension of the probability space, with the conditional
moment identities for the time differences. -/
theorem exists_isSkorohodEmbedding_of_martingale {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓗 : Filtration ℕ m} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓗 P) (h0 : M 0 =ᵐ[P] 0) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (𝓑 : Filtration ℝ≥0 m') (B : ℝ≥0 → Ω' → ℝ) (τ : ℕ → Ω' → ℝ≥0),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsSkorohodEmbedding 𝓑 P' (fun n ω ↦ M n (π ω)) B τ := by
  classical
  obtain ⟨μ, hμmarkov, hμint, hμmean, hμlaw⟩ := exists_centered_kernel_law hM
  obtain ⟨E, mE, hEstd, Q, 𝓑can, W, T, K, hQprob, hBWOT, hW0, hWcont, hTm, hWTm,
      hKmarkov, hKmap, hK2, hK4, hKjoint⟩ :=
    @exists_canonical_embedding μ hμmarkov hμint hμmean
  have hMmeas : ∀ n, Measurable (M n) := fun n ↦
    ((hM.stronglyAdapted n).mono (𝓗.le n)).measurable
  have hT0 : ∀ x, T 0 x = 0 := hBWOT.zero
  have hIdent : IdentDistrib (fun ω n ↦ M n ω) (fun x n ↦ W (T n x) x) P Q :=
    identDistrib_of_kernels hMmeas hWTm hTm h0 (ae_of_all _ fun x ↦ by simp [hT0, hW0])
      hKmarkov hKmap hμlaw hKjoint
  have hEstd' : StandardBorelSpace E := hEstd
  obtain ⟨Ω', m', P', π, η', hP'prob, hπ_mp, hπ_surj, hη'_meas, hη'_dist, hpoint⟩ :=
    Kallenberg.exists_extension_eq_comp
      (P := P) (P₀ := Q) (S := ℕ → ℝ) (T := E)
      (ξ := fun ω n ↦ M n ω) (η := id) (f := fun x n ↦ W (T n x) x)
      (measurable_pi_iff.2 hMmeas) measurable_id (measurable_pi_iff.2 hWTm)
      (by simpa [Function.comp_def] using hIdent)
  let B : ℝ≥0 → Ω' → ℝ := fun t ω ↦ W t (η' ω)
  let τ : ℕ → Ω' → ℝ≥0 := fun n ω ↦ T n (η' ω)
  let 𝓑' : Filtration ℝ≥0 m' := 𝓑can.comap η' hη'_meas
  have hη'_mp : MeasurePreserving η' P' Q :=
    ⟨hη'_meas, by simpa [Measure.map_id] using hη'_dist.map_eq⟩
  have hMπ_meas : ∀ n, Measurable (fun ω : Ω' ↦ M n (π ω)) := fun n ↦
    (hMmeas n).comp hπ_mp.measurable
  have hW_meas : ∀ t, Measurable (W t) := fun t ↦
    (hBWOT.isFiltrationBrownianReal.hasIndepFutureIncrements.adapted t).le (𝓑can.le t)
  have hBreal' : IsBrownianReal B P' := by
    refine (isBrownianReal_map_iff hη'_meas hW_meas hWcont).1 ?_
    rw [hη'_mp.map_eq]
    exact hBWOT.isFiltrationBrownianReal.isBrownianReal
  have hIndep' : HasIndepFutureIncrements B 𝓑' P' := by
    refine ⟨?_, ?_⟩
    · intro t
      have hadapt : Measurable[𝓑can t] (W t) :=
        hBWOT.isFiltrationBrownianReal.hasIndepFutureIncrements.adapted t
      have hmeas : Measurable[MeasurableSpace.comap η' (𝓑can t)] (fun ω ↦ W t (η' ω)) := by
        rw [measurable_iff_comap_le]
        change (inferInstance : MeasurableSpace ℝ).comap ((W t) ∘ η') ≤
          MeasurableSpace.comap η' (𝓑can t)
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hadapt.comap_le
      exact hmeas
    · intro s
      let f : E → ℝ≥0 → ℝ := fun x t ↦ W (s + t) x - W s x
      have hf : Measurable f :=
        measurable_pi_iff.2 fun t ↦ (hW_meas (s + t)).sub (hW_meas s)
      have hf_le : MeasurableSpace.comap f inferInstance ≤ mE := hf.comap_le
      have hQind := hBWOT.isFiltrationBrownianReal.hasIndepFutureIncrements.indep s
      have h := indep_comap_of_measurePreserving hη'_mp hf_le (𝓑can.le s) hQind
      have hfun : (fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω) = f ∘ η' := by
        funext ω t
        rfl
      rw [hfun, ← MeasurableSpace.comap_comp]
      exact h
  have hτ_meas : ∀ n, Measurable (τ n) := fun n ↦ (hTm n).comp hη'_meas
  have hτ_stop : ∀ n, IsStoppingTime 𝓑' fun ω ↦ (τ n ω : WithTop ℝ≥0) := by
    intro n t
    exact ⟨{x : E | (T n x : WithTop ℝ≥0) ≤ t}, hBWOT.isStoppingTime n t, rfl⟩
  have hτ_zero : ∀ ω, τ 0 ω = 0 := fun ω ↦ hBWOT.zero (η' ω)
  have hτ_mono : ∀ ω, Monotone fun n ↦ τ n ω := fun ω ↦ hBWOT.monotone (η' ω)
  have hBWOT' : IsBrownianWithOptionalTimes 𝓑' P' B τ :=
    ⟨⟨hBreal', hIndep'⟩, hτ_stop, hτ_zero, hτ_mono⟩
  have hpoint' : ∀ᵐ ω ∂P', ∀ n, M n (π ω) = W (T n (η' ω)) (η' ω) := by
    filter_upwards [hpoint] with ω hω n
    exact congrFun hω n
  have hL1 (n : ℕ) :
      P'⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) |
        MeasurableSpace.comap (pastPairs (fun k ω ↦ M k (π ω)) τ n) inferInstance] =ᵐ[P']
        fun ω ↦ ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ n (pastValues M n (π ω)) :=
    (condLExp_pair_pullback hη'_mp hMπ_meas hWTm hTm hKmarkov hKjoint hpoint' n
      (f := fun p ↦ ((p.2.1 : ℝ≥0) : ℝ≥0∞)) (by fun_prop)).trans (ae_of_all _ fun ω ↦ hK2 n _)
  have hL2 (n : ℕ) :
      P'⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 |
        MeasurableSpace.comap (pastPairs (fun k ω ↦ M k (π ω)) τ n) inferInstance] ≤ᵐ[P']
        fun ω ↦ 4 * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ n (pastValues M n (π ω)) :=
    (condLExp_pair_pullback hη'_mp hMπ_meas hWTm hTm hKmarkov hKjoint hpoint' n
      (f := fun p ↦ ((p.2.1 : ℝ≥0) : ℝ≥0∞) ^ 2) (by fun_prop)).le.trans (ae_of_all _ fun ω ↦ hK4 n _)
  have hR2 (n : ℕ) :
      P'⁻[fun ω ↦ ‖M (n + 1) (π ω) - M n (π ω)‖ₑ ^ 2 |
        MeasurableSpace.comap (fun ω : Ω' ↦ pastValues M n (π ω)) inferInstance] =ᵐ[P']
        fun ω ↦ ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ n (pastValues M n (π ω)) := by
    have hf : Measurable (fun p : (Finset.Iic n → ℝ) × ℝ ↦ ‖p.2‖ₑ ^ 2) :=
      (measurable_enorm.comp measurable_snd).pow_const 2
    exact condLExp_increment_pullback hπ_mp hMmeas hμmarkov hμlaw n hf
  have hR4 (n : ℕ) :
      P'⁻[fun ω ↦ ‖M (n + 1) (π ω) - M n (π ω)‖ₑ ^ 4 |
        MeasurableSpace.comap (fun ω : Ω' ↦ pastValues M n (π ω)) inferInstance] =ᵐ[P']
        fun ω ↦ ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ n (pastValues M n (π ω)) := by
    have hf : Measurable (fun p : (Finset.Iic n → ℝ) × ℝ ↦ ‖p.2‖ₑ ^ 4) :=
      (measurable_enorm.comp measurable_snd).pow_const 4
    exact condLExp_increment_pullback hπ_mp hMmeas hμmarkov hμlaw n hf
  have hσpair (n : ℕ) :
      (⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ (M k (π ω), τ k ω)) inferInstance) =
        MeasurableSpace.comap (pastPairs (fun k ω ↦ M k (π ω)) τ n) inferInstance := by
    rw [iSup_comap_eq_comap_finsetIic (fun k (ω : Ω') ↦ (M k (π ω), τ k ω)) n]
    rfl
  have hσM (n : ℕ) :
      (⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ M k (π ω)) inferInstance) =
        MeasurableSpace.comap (fun ω : Ω' ↦ pastValues M n (π ω)) inferInstance := by
    rw [iSup_comap_eq_comap_finsetIic (fun k (ω : Ω') ↦ M k (π ω)) n]
    rfl
  have hcond_eq : ∀ n, P'⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) |
      ⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ (M k (π ω), τ k ω)) inferInstance] =ᵐ[P']
      P'⁻[fun ω ↦ ‖M (n + 1) (π ω) - M n (π ω)‖ₑ ^ 2 |
        ⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ M k (π ω)) inferInstance] := by
    intro n
    rw [hσpair n, hσM n]
    exact (hL1 n).trans (hR2 n).symm
  have hcond_sq_le : ∀ n, P'⁻[fun ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ≥0∞) ^ 2 |
      ⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ (M k (π ω), τ k ω)) inferInstance] ≤ᵐ[P']
      fun ω ↦ 4 * P'⁻[fun ω ↦ ‖M (n + 1) (π ω) - M n (π ω)‖ₑ ^ 4 |
        ⨆ k ≤ n, MeasurableSpace.comap (fun ω : Ω' ↦ M k (π ω)) inferInstance] ω := by
    intro n
    rw [hσpair n, hσM n]
    filter_upwards [hL2 n, hR4 n] with ω hle hright
    rw [hright]
    exact hle
  have hae_eq : ∀ᵐ ω ∂P', ∀ n, M n (π ω) = B (τ n ω) ω := by
    filter_upwards [hpoint'] with ω hω n
    exact hω n
  have hEmbed : IsSkorohodEmbedding 𝓑' P' (fun n ω ↦ M n (π ω)) B τ :=
    { toIsBrownianWithOptionalTimes := hBWOT'
      measurable := hMπ_meas
      ae_eq := hae_eq
      condLExp_eq := hcond_eq
      condLExp_sq_le := hcond_sq_le }
  exact ⟨Ω', m', P', π, 𝓑', B, τ, hP'prob, hπ_mp, hπ_surj, hEmbed⟩

end Kallenberg.Internal.FunctionalConvergence
