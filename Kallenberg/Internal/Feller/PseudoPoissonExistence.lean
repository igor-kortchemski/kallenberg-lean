/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Markov.Recurrence
public import Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.JumpProcess.Poisson

/-! # Auxiliary results: existence of pseudo-Poisson processes

Lemmas for the proofs of the statements of `Kallenberg.Feller.Yosida`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Feller

/-- A homogeneous Poisson counting process of any rate exists, on a probability space in `Type`. -/
theorem exists_isPoissonCounting_type (c : ℝ≥0) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (N : ℝ≥0 → Ω₁ → ℕ),
      IsProbabilityMeasure P₁ ∧ IsPoissonCounting N c P₁ := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  obtain ⟨Ω₁, mΩ₁, P₁, ξ, hP₁, hξ⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (c • lebesgueNNReal)
  have hN : ∀ t : ℝ≥0, Measurable fun ω ↦ ⌊(ξ ω (Set.Iic t)).toReal⌋₊ := fun t ↦
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe measurableSet_Iic).comp hξ.measurable))
  refine ⟨Ω₁, mΩ₁, P₁, fun t ω ↦ ⌊(ξ ω (Set.Iic t)).toReal⌋₊, hP₁,
    (Kallenberg.Internal.JumpProcess.isPoissonCounting_iff hN).2 ⟨ξ, hξ, ?_⟩⟩
  filter_upwards [Kallenberg.Internal.JumpProcess.ae_isSimplePointMeasure_of_isPoissonProcess hξ] with ω hω t
  obtain ⟨n, hn⟩ := hω.1 (Set.Iic t) measurableSet_Iic
    ((Metric.isBounded_Icc 0 t).subset fun x hx ↦ ⟨zero_le, hx⟩)
  rw [hn, ENNReal.toReal_natCast, Nat.floor_natCast]

/-- The composition of a sequence of variables with an integer valued process is measurable. -/
private theorem measurable_comp_counting {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} (hY : ∀ n, Measurable (Y n)) (hN : ∀ t, Measurable (N t))
    (t : ℝ≥0) : Measurable fun ω ↦ Y (N t ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ ↦ Y p.2 p.1) hY).comp (measurable_id.prodMk (hN t))

/-- A process with non-decreasing paths of pure jump type and with the law of a homogeneous Poisson
process is a homogeneous Poisson process. -/
private theorem isPoissonCounting_of_identDistrib {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {N : ℝ≥0 → Ω → ℕ} {N' : ℝ≥0 → Ω' → ℕ} {c : ℝ≥0}
    (hN : ∀ t, Measurable (N t))
    (h : IdentDistrib (fun ω t ↦ N t ω) (fun ω t ↦ N' t ω) P P')
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω) (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ N t ω)
    (hN' : IsPoissonCounting N' c P') : IsPoissonCounting N c P where
  measurable := hN
  zero_ae := by
    have h0 := h.comp (measurable_pi_apply (0 : ℝ≥0))
    exact h0.symm.ae_snd (p := fun n : ℕ ↦ n = 0) (measurableSet_singleton 0) hN'.zero_ae
  monotone_ae := hmono
  pureJump_ae := hj
  hasLaw_increment s u := by
    have hg : Measurable fun x : ℝ≥0 → ℕ ↦ x (s + u) - x s :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (h.comp hg).symm.hasLaw (hN'.hasLaw_increment s u)
  hasIndepIncrements n t ht := by
    have hind := hN'.hasIndepIncrements n t ht
    let g : (ℝ≥0 → ℕ) → Fin n → ℕ := fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN'.measurable (t i.succ)).sub (hN'.measurable (t i.castSucc))).aemeasurable).1 hind
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hN (t i.succ)).sub (hN (t i.castSucc))).aemeasurable).2 ?_
    refine (h.comp hg).map_eq.trans (h1.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm

/-- [kallenberg2021], before Lemma 17.7: the pseudo-Poisson processes of
`yosidaSemigroup_eq_integral_of_isPseudoPoisson` exist, on any measurable space. -/
theorem exists_isPseudoPoisson_hasLaw {E : Type u} [MeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    {c : ℝ≥0} (hc : 0 < c) (ν : Measure E) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → E) (Y : ℕ → Ω → E)
      (N : ℝ≥0 → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsPseudoPoisson X Y N κ c P ∧ (∀ t, Measurable (X t)) ∧ HasLaw (X 0) ν P := by
  obtain ⟨Ω₁, mΩ₁, P₀, N₁, hP₀, hN₁⟩ := exists_isPoissonCounting_type c
  have hν : IsPathLaw (fun s t ↦ κ ^ (t - s)) ν (ν.bind κ.pathKernel) :=
    (Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel κ ν _).2 rfl
  have hνp : IsProbabilityMeasure (ν.bind κ.pathKernel) := hν.isProbabilityMeasure
  let Ω : Type u := (ℕ → E) × Ω₁
  let P : Measure Ω := (ν.bind κ.pathKernel).prod P₀
  have hfst : MeasurePreserving Prod.fst P (ν.bind κ.pathKernel) := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P P₀ := measurePreserving_snd
  have hN₁m : Measurable fun (ω : Ω₁) (t : ℝ≥0) ↦ N₁ t ω := measurable_pi_iff.2 hN₁.measurable
  let Y : ℕ → Ω → E := fun n p ↦ p.1 n
  let N : ℝ≥0 → Ω → ℕ := fun t p ↦ N₁ t p.2
  let X : ℝ≥0 → Ω → E := fun t p ↦ Y (N t p) p
  have hYm : ∀ n, Measurable (Y n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hNm : ∀ t, Measurable (N t) := fun t ↦ (hN₁.measurable t).comp measurable_snd
  have hXm : ∀ t, Measurable (X t) := fun t ↦ measurable_comp_counting hYm hNm t
  refine ⟨Ω, inferInstance, P, X, Y, N, inferInstance, ?_, hXm, ?_⟩
  · refine ⟨inferInstance, hYm, ?_, hc, ?_, ?_, ?_⟩
    · refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map (P := P) (X := Y)
        (μ := fun k n ↦ κ ^ (n - k)) hYm ?_
      have h1 : P.map (fun p : Ω ↦ fun n ↦ Y n p) = ν.bind κ.pathKernel := hfst.map_eq
      rw [h1]
      exact hν.hasTransitionKernels
    · refine isPoissonCounting_of_identDistrib (N := N) (N' := N₁) (P := P) (P' := P₀) hNm ?_
        (hsnd.quasiMeasurePreserving.ae hN₁.monotone_ae)
        (hsnd.quasiMeasurePreserving.ae hN₁.pureJump_ae) hN₁
      refine ⟨(hN₁m.comp measurable_snd).aemeasurable, hN₁m.aemeasurable, ?_⟩
      have h1 := Measure.map_map (μ := P) hN₁m measurable_snd
      rw [hsnd.map_eq] at h1
      exact h1.symm
    · exact indepFun_prod measurable_id hN₁m
    · exact ae_of_all _ fun _ _ ↦ rfl
  · have h0 : X 0 =ᵐ[P] fun p : Ω ↦ p.1 0 := by
      filter_upwards [hsnd.quasiMeasurePreserving.ae hN₁.zero_ae] with p hp
      change N₁ 0 p.2 = 0 at hp
      simp [X, Y, N, hp]
    refine ⟨(hXm 0).aemeasurable, ?_⟩
    rw [Measure.map_congr h0]
    have h1 := Measure.map_map (μ := P) (measurable_pi_apply (X := fun _ : ℕ ↦ E) 0) measurable_fst
    rw [hfst.map_eq] at h1
    exact h1.symm.trans hν.map_bot

end Kallenberg.Internal.Feller
