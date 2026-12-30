/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.CoxTransformContinuity
public import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
public import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.PointProcesses.CoxProcessExtensions
public import Kallenberg.Internal.PointProcesses.Laws

/-! # Auxiliary results: continuity of the Cox transform: existence of the other limit

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.CoxContinuity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.VagueConvergence

/-- Given a probability `Q` on `Measure S` carried by the measures finite on bounded sets, the
product `Q ⊗ₘ poissonKernel S` on `Measure S × Measure S` has first coordinate with law `Q` and
second coordinate a Cox process directed by the first coordinate. -/
private theorem exists_isCoxProcess_coord {S : Type u} [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (Q : Measure (Measure S)) [IsProbabilityMeasure Q] (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ HasLaw θ₀ Q P₀ ∧
        IsRandomMeasure ζ₀ P₀ ∧ IsRandomMeasure θ₀ P₀ := by
  have hκ : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.Internal.PointProcesses.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have h := Kallenberg.Internal.PointProcesses.isCoxProcess_snd_fst Q hQ
  have hP : IsProbabilityMeasure (Q ⊗ₘ poissonKernel S) := inferInstance
  refine ⟨Measure S × Measure S, inferInstance, Q ⊗ₘ poissonKernel S, Prod.snd, Prod.fst,
    hP, h.2, h.1, ?_, h.2.directing⟩
  exact (Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess h.2).toIsRandomMeasure

section CoxContinuity

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ η : ∀ n, Ω n → Measure S} {ζ θ : Ω' → Measure S}

/-- [kallenberg2021], Theorem 23.21, for Cox processes, existence of the other limit: let `ξ_n` be a
Cox process directed by `η_n`. If one of the sequences `ξ_n` and `η_n` converges in distribution to
some random measure `ζ`, for the vague topology, then there are a random measure `θ₀` and a Cox
process `ζ₀` directed by `θ₀` such that `ξ_n → ζ₀`, `η_n → θ₀` and `(ξ_n, η_n) → (ζ₀, θ₀)`, and `ζ`
has the law of `ζ₀`, or of `θ₀`, respectively. In the first case it is not assumed that `ζ` is a
point process. -/
theorem exists_isCoxProcess_of_tendstoInLawVague (hξ : ∀ n, IsCoxProcess (ξ n) (η n) (P n)) (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) ∧
      (TendstoInLawVague η atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague η atTop θ₀ P P₀ ∧ TendstoInLawVaguePair ξ η atTop ζ₀ θ₀ P P₀) := by
  have hξrm : ∀ n, IsRandomMeasure (ξ n) (P n) := fun n =>
    (Kallenberg.Internal.PointProcesses.isPointProcess_of_isCoxProcess (hξ n)).toIsRandomMeasure
  have hηrm : ∀ n, IsRandomMeasure (η n) (P n) := fun n => (hξ n).directing
  have hMsc : SecondCountableTopology (BoundedlyFiniteMeasure S) :=
    secondCountableTopology_boundedlyFiniteMeasure (S := S)
  have hMm : TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure S) :=
    metrizableSpace_boundedlyFiniteMeasure (S := S)
  have hMb : BorelSpace (BoundedlyFiniteMeasure S) :=
    borelSpace_boundedlyFiniteMeasure (S := S)
  constructor
  · intro hξζ
    -- The sequence of directing measures is vaguely tight.
    have htight : IsVaguelyTight η P := by
      refine isVaguelyTight_of_laplace_le_liminf hηrm hζ (c := 1 / 2) (by norm_num) (M := 2) ?_
      intro g hg hg_half
      let f : S → ℝ≥0 := fun x => Real.toNNReal (-Real.log (1 - (g x : ℝ)))
      have hI := isVagueTestFunction_negLog_one_sub hg hg_half
      have hf_test : IsVagueTestFunction f := hI.1
      have hf_eq : ∀ x, Real.toNNReal (1 - Real.exp (-(f x : ℝ))) = g x := by
        intro x
        have h := hI.2.1 x
        rw [ENNReal.expNeg_coe, ← ENNReal.ofNNReal_toNNReal] at h
        exact ENNReal.coe_inj.mp h
      have hf_le_two : ∀ x, f x ≤ 2 * g x := hI.2.2
      have hEq_n : ∀ n, ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P n =
          ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n := by
        intro n
        have hT := integral_expNeg_add_of_isCoxProcess (hξ n) hf_test
          (isVagueTestFunction_zero (S := S))
        simpa [hf_eq] using hT
      have hLim : Tendsto (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P n) atTop
          (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P')) := by
        have hTL := tendstoInLaw_lintegral_of_tendstoInLawVague hξrm hζ hξζ hf_test
        exact tendsto_integral_expNeg_of_tendstoInLaw hTL
      have hliminf_eq : liminf (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n) atTop =
          ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) ∂P' := by
        have h1 : (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (g s : ℝ≥0∞) ∂η n ω) ∂P n) =
            (fun n => ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ n ω) ∂P n) := by
          funext n
          exact (hEq_n n).symm
        rw [h1]
        exact hLim.liminf_eq
      rw [hliminf_eq]
      have hpoint : ∀ ω, ENNReal.expNeg (2 * ∫⁻ s, (g s : ℝ≥0∞) ∂ζ ω) ≤
          ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω) := by
        intro ω
        refine Kallenberg.Internal.PointProcesses.expNeg_anti ?_
        calc ∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω
            ≤ ∫⁻ s, ((2 * g s : ℝ≥0) : ℝ≥0∞) ∂ζ ω := by
              refine lintegral_mono fun s => ?_
              exact ENNReal.coe_le_coe.2 (hf_le_two s)
          _ = ∫⁻ s, (2 : ℝ≥0∞) * (g s : ℝ≥0∞) ∂ζ ω := by
              simp [ENNReal.coe_mul]
          _ = 2 * ∫⁻ s, (g s : ℝ≥0∞) ∂ζ ω := by
              rw [lintegral_const_mul _ hg.continuous.measurable.coe_nnreal_ennreal]
      have hLmeas : Measurable fun ω => (2 : ℝ≥0∞) * ∫⁻ s, (g s : ℝ≥0∞) ∂ζ ω :=
        (measurable_lintegral_of_isRandomMeasure hζ hg.continuous).const_mul _
      have hRmeas : Measurable fun ω => ∫⁻ s, (f s : ℝ≥0∞) ∂ζ ω :=
        measurable_lintegral_of_isRandomMeasure hζ hf_test.continuous
      exact integral_mono
        (Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp hLmeas)
        (Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp hRmeas) hpoint
    -- Extract a convergent subsequence of the laws of the directing measures.
    obtain ⟨Qp, φ, hφ, hQlim⟩ :=
      exists_tendsto_subseq_law_of_isTightMeasureSet
        (E := BoundedlyFiniteMeasure S) (X := fun n ω => (η n ω).boundedlyFiniteVersion) htight
    let Q : Measure (Measure S) := (Qp : Measure (BoundedlyFiniteMeasure S)).map
      (fun x : BoundedlyFiniteMeasure S => (x : Measure S))
    have hQprob : IsProbabilityMeasure Q := by
      change IsProbabilityMeasure ((Qp : Measure (BoundedlyFiniteMeasure S)).map
        (fun x : BoundedlyFiniteMeasure S => (x : Measure S)))
      infer_instance
    have hQbound : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := by
      change ∀ᵐ μ ∂((Qp : Measure (BoundedlyFiniteMeasure S)).map
        (fun x : BoundedlyFiniteMeasure S => (x : Measure S))), μ.IsBoundedlyFinite
      have hι : AEMeasurable (fun x : BoundedlyFiniteMeasure S => (x : Measure S))
          (Qp : Measure (BoundedlyFiniteMeasure S)) :=
        BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.aemeasurable
      rw [ae_map_iff hι (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S))]
      exact Filter.Eventually.of_forall fun x => x.2
    obtain ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hcox, hlawθ, hζ₀rm, hθ₀rm⟩ :=
      exists_isCoxProcess_coord Q hQbound
    -- The version in `𝓜_S` of `θ₀` has law the image of `Qp` under the subtype embedding.
    have hθ₀law : P₀.map (fun z : Ω₀ => (θ₀ z).boundedlyFiniteVersion) =
        (Qp : Measure (BoundedlyFiniteMeasure S)) := by
      calc P₀.map (fun z : Ω₀ => (θ₀ z).boundedlyFiniteVersion)
          = (P₀.map θ₀).map (Measure.boundedlyFiniteVersion (S := S)) := by
              rw [Measure.map_map measurable_boundedlyFiniteVersion hθ₀rm.measurable]
              rfl
        _ = Q.map (Measure.boundedlyFiniteVersion (S := S)) := by rw [hlawθ.map_eq]
        _ = ((Qp : Measure (BoundedlyFiniteMeasure S)).map
              (fun x : BoundedlyFiniteMeasure S => (x : Measure S))).map
              (Measure.boundedlyFiniteVersion (S := S)) := rfl
        _ = (Qp : Measure (BoundedlyFiniteMeasure S)).map
              ((Measure.boundedlyFiniteVersion (S := S)) ∘
                (fun x : BoundedlyFiniteMeasure S => (x : Measure S))) := by
              exact Measure.map_map measurable_boundedlyFiniteVersion
                BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
        _ = (Qp : Measure (BoundedlyFiniteMeasure S)) := by
              have hcomp : (Measure.boundedlyFiniteVersion (S := S)) ∘
                  (fun x : BoundedlyFiniteMeasure S => (x : Measure S)) = id := by
                funext x
                exact BoundedlyFiniteMeasure.measurableEmbedding_val.injective
                  (coe_boundedlyFiniteVersion_of_isBoundedlyFinite (μ := (x : Measure S)) x.2)
              rw [hcomp]
              exact Measure.map_id
    -- Along the subsequence, `η_{φ k}` converges in law to `θ₀`.
    have hηφθ : TendstoInLawVague (fun k => η (φ k)) atTop θ₀ (fun k => P (φ k)) P₀ := by
      have hX : ∀ k, AEMeasurable (fun ω : Ω (φ k) => (η (φ k) ω).boundedlyFiniteVersion)
          (P (φ k)) := fun k =>
        (measurable_boundedlyFiniteVersion.comp (hηrm (φ k)).measurable).aemeasurable
      have hZ : AEMeasurable (fun z : Ω₀ => (θ₀ z).boundedlyFiniteVersion) P₀ :=
        (measurable_boundedlyFiniteVersion.comp hθ₀rm.measurable).aemeasurable
      rw [TendstoInLawVague, tendstoInLaw_iff_tendstoInDistribution hX hZ]
      refine ⟨hX, hZ, ?_⟩
      have hprob_eq : (⟨P₀.map (fun z : Ω₀ => (θ₀ z).boundedlyFiniteVersion), inferInstance⟩ :
          ProbabilityMeasure (BoundedlyFiniteMeasure S)) = Qp :=
        Subtype.ext hθ₀law
      rw [hprob_eq]
      exact hQlim
    -- Apply the continuity of the Cox transform along the subsequence.
    obtain ⟨hiffSub, hpairSub⟩ :=
      tendstoInLawVague_iff_and_pair_of_isCoxProcess
        (Ω := fun k => Ω (φ k)) (m := fun k => m (φ k)) (P := fun k => P (φ k))
        (Ω' := Ω₀) (m' := m₀) (P' := P₀)
        (ξ := fun k => ξ (φ k)) (η := fun k => η (φ k)) (ζ := ζ₀) (θ := θ₀)
        (fun k => hξ (φ k)) hcox
    have hξφζ₀ : TendstoInLawVague (fun k => ξ (φ k)) atTop ζ₀ (fun k => P (φ k)) P₀ :=
      hiffSub.mpr hηφθ
    have hξφζ : TendstoInLawVague (fun k => ξ (φ k)) atTop ζ (fun k => P (φ k)) P' := by
      intro F
      exact (hξζ F).comp hφ.tendsto_atTop
    -- Identification of the limits along the subsequence.
    have hZmeas : AEMeasurable (fun z : Ω₀ => (ζ₀ z).boundedlyFiniteVersion) P₀ :=
      (measurable_boundedlyFiniteVersion.comp hζ₀rm.measurable).aemeasurable
    have hWmeas : AEMeasurable (fun ω : Ω' => (ζ ω).boundedlyFiniteVersion) P' :=
      (measurable_boundedlyFiniteVersion.comp hζ.measurable).aemeasurable
    have hIdVer : IdentDistrib (fun z : Ω₀ => (ζ₀ z).boundedlyFiniteVersion)
        (fun ω : Ω' => (ζ ω).boundedlyFiniteVersion) P₀ P' :=
      identDistrib_of_tendstoInLaw_of_neBot hZmeas hWmeas hξφζ₀ hξφζ
    have hId : IdentDistrib ζ₀ ζ P₀ P' :=
      (identDistrib_boundedlyFiniteVersion_iff_of_isRandomMeasure hζ₀rm hζ).mp hIdVer
    -- The whole sequence converges to the subsequential limit.
    have hξζ₀ : TendstoInLawVague ξ atTop ζ₀ P P₀ :=
      (tendstoInLawVague_congr_identDistrib hζ hζ₀rm hId.symm).mp hξζ
    obtain ⟨hiff, hpair⟩ :=
      tendstoInLawVague_iff_and_pair_of_isCoxProcess (Ω := Ω) (m := m) (P := P)
        (Ω' := Ω₀) (m' := m₀) (P' := P₀) hξ hcox
    have hηθ₀ : TendstoInLawVague η atTop θ₀ P P₀ := hiff.mp hξζ₀
    exact ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hcox, hId, hξζ₀, hηθ₀, hpair hηθ₀⟩
  · intro hηζ
    let Q : Measure (Measure S) := P'.map ζ
    have hQprob : IsProbabilityMeasure Q := by
      change IsProbabilityMeasure (P'.map ζ)
      infer_instance
    have hQbound : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_map hζ
    obtain ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hcox, hlawθ, hζ₀rm, hθ₀rm⟩ :=
      exists_isCoxProcess_coord Q hQbound
    have hIdθ : IdentDistrib θ₀ ζ P₀ P' :=
      ⟨hlawθ.aemeasurable, hζ.measurable.aemeasurable, hlawθ.map_eq⟩
    have hηθ₀ : TendstoInLawVague η atTop θ₀ P P₀ :=
      (tendstoInLawVague_congr_identDistrib hζ hθ₀rm hIdθ.symm).mp hηζ
    obtain ⟨hiff, hpair⟩ :=
      tendstoInLawVague_iff_and_pair_of_isCoxProcess (Ω := Ω) (m := m) (P := P)
        (Ω' := Ω₀) (m' := m₀) (P' := P₀) hξ hcox
    have hξζ₀ : TendstoInLawVague ξ atTop ζ₀ P P₀ := hiff.mpr hηθ₀
    exact ⟨Ω₀, m₀, P₀, ζ₀, θ₀, hP₀, hcox, hIdθ, hξζ₀, hηθ₀, hpair hηθ₀⟩

end CoxContinuity

end Kallenberg.Internal.VagueConvergence
