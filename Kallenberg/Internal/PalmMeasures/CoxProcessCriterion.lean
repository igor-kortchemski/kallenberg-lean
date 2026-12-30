/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmMeasureVersion
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.GibbsPapangelouEquality
public import Kallenberg.Internal.PalmMeasures.MeckeCriterion
public import Kallenberg.Internal.PalmMeasures.VoidConditionTailDensity
public import Kallenberg.Internal.PalmMeasures.ReducedCampbellMeasure
public import Kallenberg.Internal.Measure.InvariantDisintegration
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Cox processes and invariant Papangelou kernels

Proof of Theorem 31.18 of [kallenberg2021], stated in `Kallenberg.PalmMeasures.GibbsKernels`.

Let `Z` be a point process on `ℝ × T` and `U` a random measure on `T`. Both sides of the theorem are
compared with the joint insertion identity
`E ∫ J(U, Z, s) Z(ds) = E ∫ J(U, Z + δ_s, s) (λ ⊗ U)(ds)`. It says that the conditional laws of `Z`
given `U` satisfy the Mecke equation, that is, that they are Poisson. The measure `U` is a function
of `Z`, given by the densities of the points of `Z` in the long windows `(0, n]`, and this function
does not change when a point is inserted in `Z`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### The measures `λ ⊗ m` -/

section Strip

variable {T : Type*} [MeasurableSpace T] [Bornology T] [LocalizedSpace T]

/-- The measure `λ ⊗ m` on `ℝ × T`, as an element of `𝓜_{ℝ × T}`. -/
noncomputable def volumeProd (m : BoundedlyFiniteMeasure T) : BoundedlyFiniteMeasure (ℝ × T) :=
  BoundedlyFiniteMeasure.prod ⟨volume, ⟨fun _ hB ↦ hB.measure_lt_top⟩⟩ m

/-- The measure `λ ⊗ m` depends measurably on `m`. -/
theorem measurable_volumeProd [StandardBorelSpace T] : Measurable (volumeProd (T := T)) :=
  Kallenberg.measurable_locallyFinite_prod.comp (measurable_const.prodMk measurable_id)

/-- The kernel `m ↦ λ ⊗ m` from `𝓜_T` to `ℝ × T`. -/
noncomputable def volumeProdKernel (T : Type*) [MeasurableSpace T] [Bornology T] [LocalizedSpace T] [StandardBorelSpace T] :
    Kernel (BoundedlyFiniteMeasure T) (ℝ × T) where
  toFun m := (volumeProd m : Measure (ℝ × T))
  measurable' := measurable_subtype_coe.comp measurable_volumeProd

/-- The kernel `m ↦ λ ⊗ m` is s-finite. -/
theorem isSFiniteKernel_volumeProdKernel [StandardBorelSpace T] : IsSFiniteKernel (volumeProdKernel T) :=
  Kernel.isSFiniteKernel_of_isBoundedlyFinite _ fun m ↦ (volumeProd m).2

/-- The marks of a measure on `ℝ × T` over `(0, 1]`, as an element of `𝓜_T`. -/
noncomputable def unitMarks (μ : Measure (ℝ × T)) : BoundedlyFiniteMeasure T :=
  (μ.marksOver (Set.Ioc 0 1)).boundedlyFiniteVersion

/-- The marks over `(0, 1]` depend measurably on the measure. -/
theorem measurable_unitMarks : Measurable (unitMarks (T := T)) :=
  Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp
    (Kallenberg.Internal.PointProcesses.measurable_marksOver_of_measurableSet measurableSet_Ioc)

/-- The measure `m` is recovered from `λ ⊗ m` by the marks over `(0, 1]`. -/
theorem unitMarks_volume_prod (m : BoundedlyFiniteMeasure T) :
    unitMarks ((volume : Measure ℝ).prod (m : Measure T)) = m := by
  have := Measure.sigmaFinite_of_isBoundedlyFinite (m : Measure T)
  have h : ((volume : Measure ℝ).prod (m : Measure T)).marksOver (Set.Ioc 0 1) = (m : Measure T) := by
    ext C hC
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply _ measurableSet_Ioc hC, Measure.prod_prod]
    simp
  rw [unitMarks, h, boundedlyFiniteVersion_coe]

end Strip

/-! ### The tail marks -/

section TailMarks

/-- Step for Theorem 31.18 of [kallenberg2021]: there is a measurable map `N` from `𝓜_{ℝ × T}` to
`𝓜_T` that is invariant under the insertion of a point, and such that `N = V` almost surely for
every law and every map `V` that satisfy the insertion identity
`E ∫ F(s, μ) μ(ds) = E ∫ F(s, μ + δ_s) (λ ⊗ V(μ))(ds)`. -/
theorem exists_measurable_tailMarks (T : Type*) [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] :
    ∃ N : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T, Measurable N ∧ (∀ μ s, N (insertPoint μ s) = N μ) ∧
      ∀ (L : Measure (BoundedlyFiniteMeasure (ℝ × T))) [IsProbabilityMeasure L]
        (V : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T), Measurable V →
        (∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
          ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
            ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L) →
        ∀ᵐ μ ∂L, N μ = V μ := by
  obtain ⟨B, hBm, hBb, hB⟩ := exists_seq_isBounded_determining T
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure T) := standardBorelSpace_boundedlyFiniteMeasure
  have hne : Nonempty (BoundedlyFiniteMeasure T) := ⟨⟨0, inferInstance⟩⟩
  let e : BoundedlyFiniteMeasure T → ℕ → ℝ≥0∞ := fun m n ↦ (m : Measure T) (B n)
  have hem : Measurable e := measurable_pi_iff.2 fun n ↦ measurable_boundedlyFiniteMeasure_apply (hBm n)
  have he : MeasurableEmbedding e := hem.measurableEmbedding fun μ ν h ↦ hB μ ν fun n ↦ congrFun h n
  refine ⟨fun μ ↦ he.invFun fun n ↦ tailDensity (B n) μ,
    he.measurable_invFun.comp (measurable_pi_iff.2 fun n ↦ measurable_tailDensity (hBm n)), fun μ s ↦ ?_, fun L _ V hV hI ↦ ?_⟩
  · simp only [tailDensity_insertPoint]
  · filter_upwards [ae_all_iff.2 fun n ↦ ae_tendsto_window_and_tailDensity_eq hV hI (hBm n) (hBb n)] with μ hμ
    have h : (fun n ↦ tailDensity (B n) μ) = e (V μ) := funext fun n ↦ (hμ n).2
    rw [h]
    exact he.leftInverse_invFun (V μ)

end TailMarks

/-! ### The Mecke equation for the rows -/

section Rows

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- The Mecke equation with intensity `λ ⊗ m`, for a measure `Q` on `𝓜_{ℝ × T}`. -/
def SatisfiesVolumeProdMecke (Q : Measure (BoundedlyFiniteMeasure (ℝ × T))) (m : BoundedlyFiniteMeasure T) : Prop :=
  ∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
    ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂Q =
      ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (m : Measure T)) ∂Q

omit [StandardBorelSpace T] in
/-- A law on `𝓜_{ℝ × T}` satisfies the Mecke equation with intensity `λ ⊗ m` iff it is the law of a
Poisson process with this intensity. -/
theorem satisfiesVolumeProdMecke_iff {Q : Measure (BoundedlyFiniteMeasure (ℝ × T))} [IsProbabilityMeasure Q]
    {m : BoundedlyFiniteMeasure T} :
    SatisfiesVolumeProdMecke Q m ↔
      Q.map (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) =
        poissonKernel (ℝ × T) ((volume : Measure ℝ).prod (m : Measure T)) := by
  have hbf : ((volume : Measure ℝ).prod (m : Measure T)).IsBoundedlyFinite := (volumeProd m).2
  have hσ := Measure.sigmaFinite_of_isBoundedlyFinite ((volume : Measure ℝ).prod (m : Measure T))
  have hc : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T)) := measurable_subtype_coe
  have hξ : IsRandomMeasure (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) Q := ⟨hc, ae_of_all _ fun μ ↦ μ.2⟩
  have hK := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ × T)).1
  have := hK.isMarkovKernel
  have hPK := hK.isPoissonProcess _ hbf
  have hpois : Q.map (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) =
        poissonKernel (ℝ × T) ((volume : Measure ℝ).prod (m : Measure T)) ↔
      IsPoissonProcess (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T)))
        ((volume : Measure ℝ).prod (m : Measure T)) Q :=
    ⟨fun h ↦ Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hc
      ⟨hc.aemeasurable, measurable_id.aemeasurable, h.trans Measure.map_id.symm⟩ hPK,
      fun h ↦ (Kallenberg.identDistrib_of_isPoissonProcess h hPK).map_eq.trans Measure.map_id⟩
  rw [hpois]
  constructor
  · intro hF
    have hb : Q.bind (fun μ ↦ (μ : Measure (ℝ × T))) = (volume : Measure ℝ).prod (m : Measure T) := by
      ext B hB
      rw [Measure.bind_apply hB hc.aemeasurable]
      have h := hF (fun p ↦ B.indicator 1 p.1) ((measurable_one.indicator hB).comp measurable_fst)
      simpa [lintegral_indicator_one hB] using h
    have hσ' : SigmaFinite (Q.bind (fun μ ↦ (μ : Measure (ℝ × T)))) := by rw [hb]; exact hσ
    have h1 : IsPoissonProcess (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T)))
        (Q.bind (fun μ ↦ (μ : Measure (ℝ × T)))) Q := by
      refine (isPoissonProcess_iff_mecke hξ).2 fun f hf ↦ ?_
      have hf' : Measurable fun p : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) ↦ f (p.1, (p.2 : Measure (ℝ × T))) :=
        hf.comp (measurable_fst.prodMk (hc.comp measurable_snd))
      have h := hF _ hf'
      simp only [coe_insertPoint] at h
      rw [hb, h]
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      have h2 := hf'.comp (measurable_snd.prodMk (measurable_insertPoint (S := ℝ × T)))
      simp only [Function.comp_def, coe_insertPoint] at h2
      exact h2
    rwa [hb] at h1
  · intro hP F hF
    have hb : Q.bind (fun μ ↦ (μ : Measure (ℝ × T))) = (volume : Measure ℝ).prod (m : Measure T) :=
      Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hP
    have hσ' : SigmaFinite (Q.bind (fun μ ↦ (μ : Measure (ℝ × T)))) := by rw [hb]; exact hσ
    have h := (isPoissonProcess_iff_mecke hξ).1 (by rw [hb]; exact hP) (fun p ↦ F (p.1, p.2.boundedlyFiniteVersion))
      (hF.comp (measurable_fst.prodMk (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_snd)))
    simp only [boundedlyFiniteVersion_coe] at h
    rw [hb] at h
    refine h.trans ?_
    symm
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    exact hF.comp (measurable_snd.prodMk (measurable_insertPoint (S := ℝ × T)))

end Rows

/-! ### Conditional laws and the joint insertion identity -/

section Joint

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace T] [StandardBorelSpace T]
  [Bornology T] [LocalizedSpace T] {ζ : Ω → Measure (ℝ × T)} {Z : Ω → BoundedlyFiniteMeasure (ℝ × T)}
  {U : Ω → BoundedlyFiniteMeasure T} {Q : Kernel (BoundedlyFiniteMeasure T) (BoundedlyFiniteMeasure (ℝ × T))}

/-- The joint insertion identity `E ∫ J(U, Z, s) Z(ds) = E ∫ J(U, Z + δ_s, s) (λ ⊗ U)(ds)`. -/
def SatisfiesJointInsertion (Z : Ω → BoundedlyFiniteMeasure (ℝ × T)) (U : Ω → BoundedlyFiniteMeasure T) (P : Measure Ω) : Prop :=
  ∀ J : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) → ℝ≥0∞, Measurable J →
    ∫⁻ ω, ∫⁻ s, J ((U ω, Z ω), s) ∂(Z ω : Measure (ℝ × T)) ∂P =
      ∫⁻ ω, ∫⁻ s, J ((U ω, insertPoint (Z ω) s), s) ∂((volume : Measure ℝ).prod (U ω : Measure T)) ∂P

omit [IsProbabilityMeasure P] [StandardBorelSpace T] in
private lemma measurable_left {J : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) → ℝ≥0∞} (hJ : Measurable J) :
    Measurable fun p : BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T) ↦ ∫⁻ s, J (p, s) ∂(p.2 : Measure (ℝ × T)) :=
  measurable_lintegral_boundedlyFiniteMeasure measurable_snd hJ

omit [StandardBorelSpace T] in
private lemma measurable_insert_joint {J : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) → ℝ≥0∞}
    (hJ : Measurable J) :
    Measurable fun q : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) ↦
      J ((q.1.1, insertPoint q.1.2 q.2), q.2) :=
  hJ.comp (((measurable_fst.comp measurable_fst).prodMk
    (measurable_insertPoint.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk measurable_snd)

private lemma measurable_right {J : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) → ℝ≥0∞} (hJ : Measurable J) :
    Measurable fun p : BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T) ↦
      ∫⁻ s, J ((p.1, insertPoint p.2 s), s) ∂((volume : Measure ℝ).prod (p.1 : Measure T)) :=
  measurable_lintegral_boundedlyFiniteMeasure (measurable_volumeProd.comp measurable_fst) (measurable_insert_joint hJ)

omit [StandardBorelSpace T] [LocalizedSpace T] in
/-- The disintegration of an expectation with respect to a conditional law. -/
private lemma lintegral_eq_of_hasCondDistrib [IsMarkovKernel Q] (hZ : Measurable Z) (hU : Measurable U) (hQ : HasCondDistrib Z U Q P)
    {G : BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (U ω, Z ω) ∂P = ∫⁻ u, ∫⁻ μ, G (u, μ) ∂(Q u) ∂(P.map U) := by
  rw [← Measure.lintegral_compProd hG, ← hQ.map_eq, lintegral_map hG (hU.prodMk hZ)]

/-- If the conditional laws of `Z` given `U` satisfy the Mecke equation, the joint insertion
identity holds. -/
theorem satisfiesJointInsertion_of_ae [IsMarkovKernel Q] (hZ : Measurable Z) (hU : Measurable U) (hQ : HasCondDistrib Z U Q P)
    (h : ∀ᵐ u ∂(P.map U), SatisfiesVolumeProdMecke (Q u) u) : SatisfiesJointInsertion Z U P := by
  intro J hJ
  refine (lintegral_eq_of_hasCondDistrib hZ hU hQ (measurable_left hJ)).trans
    (Eq.trans ?_ (lintegral_eq_of_hasCondDistrib hZ hU hQ (measurable_right hJ)).symm)
  refine lintegral_congr_ae ?_
  filter_upwards [h] with u hu
  exact hu (fun p ↦ J ((u, p.2), p.1)) (hJ.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))

/-- If the joint insertion identity holds, almost all conditional laws of `Z` given `U` satisfy the
Mecke equation, for all test functions together. -/
theorem ae_satisfiesVolumeProdMecke [IsMarkovKernel Q] (hZ : Measurable Z) (hU : Measurable U) (hQ : HasCondDistrib Z U Q P)
    (h : SatisfiesJointInsertion Z U P) : ∀ᵐ u ∂(P.map U), SatisfiesVolumeProdMecke (Q u) u := by
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure (ℝ × T)) := standardBorelSpace_boundedlyFiniteMeasure
  have hs1 := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel (S := ℝ × T)
  have hs2 := isSFiniteKernel_volumeProdKernel (T := T)
  have hprob : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  let φ : BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) → BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) := fun p ↦ (insertPoint p.1 p.2, p.2)
  have hφ : Measurable φ := measurable_insertPoint.prodMk measurable_snd
  let K₁ : Kernel (BoundedlyFiniteMeasure T) (BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T)) :=
    Q ⊗ₖ (BoundedlyFiniteMeasure.evalKernel (S := ℝ × T)).comap Prod.snd measurable_snd
  let K₂ : Kernel (BoundedlyFiniteMeasure T) (BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T)) :=
    (Q ⊗ₖ (volumeProdKernel T).comap Prod.fst measurable_fst).map φ
  have hK₁ (u : BoundedlyFiniteMeasure T) {F : BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ z, F z ∂(K₁ u) = ∫⁻ μ, ∫⁻ s, F (μ, s) ∂(μ : Measure (ℝ × T)) ∂(Q u) :=
    Kernel.lintegral_compProd _ _ _ hF
  have hK₂ (u : BoundedlyFiniteMeasure T) {F : BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) → ℝ≥0∞} (hF : Measurable F) :
      ∫⁻ z, F z ∂(K₂ u) =
        ∫⁻ μ, ∫⁻ s, F (insertPoint μ s, s) ∂((volume : Measure ℝ).prod (u : Measure T)) ∂(Q u) := by
    simp only [K₂]
    rw [Kernel.map_apply _ hφ, lintegral_map hF hφ]
    exact Kernel.lintegral_compProd _ _ _ (hF.comp hφ)
  have heq : P.map U ⊗ₘ K₁ = P.map U ⊗ₘ K₂ := by
    refine (Measure.ext_iff_lintegral _).2 fun F hF ↦ ?_
    rw [Measure.lintegral_compProd hF, Measure.lintegral_compProd hF]
    let J : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) → ℝ≥0∞ := fun q ↦ F (q.1.1, (q.1.2, q.2))
    have hJ : Measurable J :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hu (u : BoundedlyFiniteMeasure T) : Measurable fun z : BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) ↦ F (u, z) :=
      hF.comp measurable_prodMk_left
    calc ∫⁻ u, ∫⁻ z, F (u, z) ∂(K₁ u) ∂(P.map U)
        = ∫⁻ u, ∫⁻ μ, ∫⁻ s, J ((u, μ), s) ∂(μ : Measure (ℝ × T)) ∂(Q u) ∂(P.map U) := lintegral_congr fun u ↦ hK₁ u (hu u)
      _ = ∫⁻ ω, ∫⁻ s, J ((U ω, Z ω), s) ∂(Z ω : Measure (ℝ × T)) ∂P :=
        (lintegral_eq_of_hasCondDistrib hZ hU hQ (measurable_left hJ)).symm
      _ = ∫⁻ ω, ∫⁻ s, J ((U ω, insertPoint (Z ω) s), s) ∂((volume : Measure ℝ).prod (U ω : Measure T)) ∂P := h J hJ
      _ = ∫⁻ u, ∫⁻ μ, ∫⁻ s, J ((u, insertPoint μ s), s) ∂((volume : Measure ℝ).prod (u : Measure T)) ∂(Q u) ∂(P.map U) :=
        lintegral_eq_of_hasCondDistrib hZ hU hQ (measurable_right hJ)
      _ = ∫⁻ u, ∫⁻ z, F (u, z) ∂(K₂ u) ∂(P.map U) := (lintegral_congr fun u ↦ hK₂ u (hu u)).symm
  filter_upwards [Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isFiniteMeasure heq] with u hu F hF
  have hF' : Measurable fun z : BoundedlyFiniteMeasure (ℝ × T) × (ℝ × T) ↦ F z.swap := hF.comp measurable_swap
  exact (hK₁ u hF').symm.trans ((congrArg (fun ρ ↦ ∫⁻ z, F z.swap ∂ρ) hu).trans (hK₂ u hF'))

omit [IsProbabilityMeasure P] in
/-- If the conditional laws of `Z` given `U` satisfy the Mecke equation, then `U` is almost surely
the value at `Z` of a map `N` as in `exists_measurable_tailMarks`. -/
theorem ae_eq_of_ae_satisfiesVolumeProdMecke [IsMarkovKernel Q] (hZ : Measurable Z) (hU : Measurable U) (hQ : HasCondDistrib Z U Q P)
    (h : ∀ᵐ u ∂(P.map U), SatisfiesVolumeProdMecke (Q u) u)
    {N : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T} (hN : Measurable N)
    (hNV : ∀ (L : Measure (BoundedlyFiniteMeasure (ℝ × T))) [IsProbabilityMeasure L]
      (V : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T), Measurable V →
      (∀ F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞, Measurable F →
        ∫⁻ μ, ∫⁻ s, F (s, μ) ∂(μ : Measure (ℝ × T)) ∂L =
          ∫⁻ μ, ∫⁻ s, F (s, insertPoint μ s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) ∂L) →
      ∀ᵐ μ ∂L, N μ = V μ) :
    ∀ᵐ ω ∂P, N (Z ω) = U ω := by
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure T) := standardBorelSpace_boundedlyFiniteMeasure
  have h1 : ∀ᵐ x ∂(P.map U ⊗ₘ Q), N x.2 = x.1 := by
    refine Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hN.comp measurable_snd) measurable_fst) ?_
    filter_upwards [h] with u hu
    exact hNV (Q u) (fun _ ↦ u) measurable_const hu
  rw [← hQ.map_eq] at h1
  exact ae_of_ae_map (hU.prodMk hZ).aemeasurable h1

/-- Step for Theorem 31.18 of [kallenberg2021]: if almost all conditional laws of `ζ` given `U` are
Poisson with intensity `λ ⊗ U`, the process `ζ` is a Cox process directed by `λ ⊗ U`. The laws are
written on `𝓜_{ℝ × T}`. -/
theorem isCoxProcess_volume_prod_of_ae_map_eq (hζ : IsPointProcess ζ P) (hU : Measurable U) [IsMarkovKernel Q]
    (hQ : HasCondDistrib (fun ω ↦ (ζ ω).boundedlyFiniteVersion) U Q P)
    (h : ∀ᵐ u ∂(P.map U), (Q u).map (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) =
      poissonKernel (ℝ × T) ((volume : Measure ℝ).prod (u : Measure T))) :
    IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (U ω : Measure T)) P := by
  have hK := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ × T)).1
  have := hK.isMarkovKernel
  have hc : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T)) := measurable_subtype_coe
  have hb : Measurable fun u : BoundedlyFiniteMeasure T ↦ (volume : Measure ℝ).prod (u : Measure T) :=
    hc.comp measurable_volumeProd
  refine ⟨⟨hb.comp hU, ae_of_all _ fun ω ↦ (volumeProd (U ω)).2⟩, hζ.measurable, ?_⟩
  refine HasCondDistrib.comp_right (f := fun u : BoundedlyFiniteMeasure T ↦ (volume : Measure ℝ).prod (u : Measure T)) (hf := hb)
    ⟨(hU.prodMk hζ.measurable).aemeasurable, ?_⟩
  have h1 := (hQ.comp_left hc).map_eq
  have h2 : P.map (fun ω ↦ (U ω, ζ ω)) =
      P.map (fun ω ↦ (U ω, ((fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) ∘
        fun ω ↦ (ζ ω).boundedlyFiniteVersion) ω)) := by
    refine Measure.map_congr ?_
    filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
    simp only [Function.comp_apply, Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω]
  rw [h2, h1]
  refine Measure.compProd_congr ?_
  filter_upwards [h] with u hu
  rw [Kernel.map_apply _ hc, hu, Kernel.comap_apply]

/-- Step for Theorem 31.18 of [kallenberg2021]: for a Cox process `ζ` directed by `λ ⊗ U`, there are
conditional laws of `ζ` given `U`, on `𝓜_{ℝ × T}`, that are Poisson with intensity `λ ⊗ U`. -/
theorem exists_hasCondDistrib_of_isCoxProcess (hU : Measurable U)
    (hC : IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (U ω : Measure T)) P) :
    ∃ Q : Kernel (BoundedlyFiniteMeasure T) (BoundedlyFiniteMeasure (ℝ × T)), IsMarkovKernel Q ∧
      HasCondDistrib (fun ω ↦ (ζ ω).boundedlyFiniteVersion) U Q P ∧
      ∀ u, (Q u).map (fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T))) =
        poissonKernel (ℝ × T) ((volume : Measure ℝ).prod (u : Measure T)) := by
  have hK := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ × T)).1
  have := hK.isMarkovKernel
  have hc : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ (μ : Measure (ℝ × T)) := measurable_subtype_coe
  have hv := Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := ℝ × T)
  let b : BoundedlyFiniteMeasure T → Measure (ℝ × T) := fun u ↦ (volume : Measure ℝ).prod (u : Measure T)
  have hb : Measurable b := hc.comp measurable_volumeProd
  let κ : Kernel (BoundedlyFiniteMeasure T) (Measure (ℝ × T)) := (poissonKernel (ℝ × T)).comap b hb
  have hκ : HasCondDistrib ζ U κ P := by
    refine ⟨(hU.prodMk hC.measurable).aemeasurable, ?_⟩
    have h1 : P.map (fun ω ↦ (b (U ω), ζ ω)) = (P.map U ⊗ₘ κ).map (Prod.map b id) := by
      refine hC.hasCondDistrib.map_eq.trans ?_
      ext s hs
      have hbU : P.map (fun ω ↦ (volume : Measure ℝ).prod (U ω : Measure T)) = (P.map U).map b := (Measure.map_map hb hU).symm
      rw [hbU, Measure.map_apply (hb.prodMap measurable_id) hs, Measure.compProd_apply ((hb.prodMap measurable_id) hs),
        Measure.compProd_apply hs, lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hb]
      rfl
    have hi : Measurable (Prod.map unitMarks id : Measure (ℝ × T) × Measure (ℝ × T) → _) :=
      (measurable_unitMarks (T := T)).prodMap measurable_id
    have hbζ : Measurable fun ω ↦ (b (U ω), ζ ω) := (hb.comp hU).prodMk hC.measurable
    have h2 := congrArg (Measure.map (Prod.map unitMarks id)) h1
    rw [Measure.map_map hi hbζ, Measure.map_map hi (hb.prodMap measurable_id)] at h2
    have h3 : (Prod.map unitMarks id ∘ Prod.map b id : BoundedlyFiniteMeasure T × Measure (ℝ × T) → _) = id := by
      funext p
      exact Prod.ext (unitMarks_volume_prod p.1) rfl
    have h4 : (Prod.map unitMarks id ∘ fun ω ↦ (b (U ω), ζ ω)) = fun ω ↦ (U ω, ζ ω) := by
      funext ω
      exact Prod.ext (unitMarks_volume_prod (U ω)) rfl
    rwa [h3, h4, Measure.map_id] at h2
  refine ⟨κ.map Measure.boundedlyFiniteVersion, Kernel.IsMarkovKernel.map _ hv, hκ.comp_left hv, fun u ↦ ?_⟩
  have hbf : (b u).IsBoundedlyFinite := (volumeProd u).2
  have hpp := Kallenberg.isPointProcess_of_isPoissonProcess (hK.isPoissonProcess _ hbf)
  rw [Kernel.map_apply _ hv, Measure.map_map hc hv, Kernel.comap_apply]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hpp.ae_isBoundedlyFinite] with μ hμ
  exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ

end Joint

/-! ### The theorem -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- For a marked point process, almost all values are simple point measures. -/
theorem ae_isSimplePointMeasure_of_isMarkedPointProcess {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] [Bornology S] [Bornology T]
    [MeasurableSingletonClass S] [MeasurableSingletonClass T] {ζ : Ω → Measure (S × T)} (hζ : IsMarkedPointProcess ζ P) :
    ∀ᵐ ω ∂P, (ζ ω).IsSimplePointMeasure := by
  filter_upwards [hζ.ae_isPointMeasure, hζ.ae_le_one] with ω hp h1
  refine ⟨hp, fun s ↦ ?_⟩
  obtain ⟨n, hn⟩ := hp {s} (measurableSet_singleton s) Bornology.isBounded_singleton
  have hle : (n : ℝ≥0∞) ≤ 1 := by
    rw [← hn]
    exact (measure_mono (by rintro _ rfl; exact ⟨rfl, trivial⟩)).trans (h1 s.1)
  have hn1 : n ≤ 1 := by exact_mod_cast hle
  rw [hn]
  interval_cases n <;> simp

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {ζ : Ω → Measure (ℝ × T)}

/-- Step for Theorem 31.18 of [kallenberg2021], the direct part: for a Cox process `ζ` directed by
`λ ⊗ U`, the measure `λ ⊗ U` is the Papangelou kernel of `ζ`. Condition (Σ) is not needed. -/
theorem ae_papangelouKernel_eq_of_isCoxProcess {U : Ω → BoundedlyFiniteMeasure T} (hU : Measurable U)
    (hC : IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (U ω : Measure T)) P)
    {h : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T)} (hh : IsPapangelouKernel h ζ P) :
    ∀ᵐ ω ∂P, h (ζ ω).boundedlyFiniteVersion = (volume : Measure ℝ).prod (U ω : Measure T) := by
  have hζ : IsPointProcess ζ P := Kallenberg.isPointProcess_of_isCoxProcess hC
  have hZ : Measurable fun ω ↦ (ζ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hζ.measurable
  have hprob : IsProbabilityMeasure (P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  obtain ⟨Q, _, hQ, hQP⟩ := exists_hasCondDistrib_of_isCoxProcess hU hC
  have hrow : ∀ᵐ u ∂(P.map U), SatisfiesVolumeProdMecke (Q u) u := ae_of_all _ fun u ↦ satisfiesVolumeProdMecke_iff.2 (hQP u)
  obtain ⟨N, hN, -, hNV⟩ := exists_measurable_tailMarks T
  have hNU := ae_eq_of_ae_satisfiesVolumeProdMecke hZ hU hQ hrow hN hNV
  have hJ := satisfiesJointInsertion_of_ae hZ hU hQ hrow
  have hs := isSFiniteKernel_volumeProdKernel (T := T)
  have hhs : IsSFiniteKernel h := hh.isSFiniteKernel
  let g : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T) := (volumeProdKernel T).comap N hN
  have hg : (P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) ⊗ₘ g = (reducedCampbellMeasure ζ P).map Prod.swap := by
    refine (Measure.ext_iff_lintegral _).2 fun F hF ↦ ?_
    have hF' : Measurable fun z : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) ↦ F z.swap := hF.comp measurable_swap
    rw [Measure.lintegral_compProd hF, lintegral_map hF measurable_swap, lintegral_reducedCampbellMeasure hζ hF',
      lintegral_map hF.lintegral_kernel_prod_right' hZ]
    have hsub : Measurable fun q : (BoundedlyFiniteMeasure T × BoundedlyFiniteMeasure (ℝ × T)) × (ℝ × T) ↦
        F (((q.1.2 : Measure (ℝ × T)) - Measure.dirac q.2).boundedlyFiniteVersion, q.2) :=
      hF.comp ((measurable_boundedlyFiniteVersion_sub_dirac.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_snd)
    have h1 := hJ _ hsub
    refine Eq.trans ?_ (h1.symm.trans ?_)
    · refine lintegral_congr_ae ?_
      filter_upwards [hNU] with ω hω
      have h2 : g (ζ ω).boundedlyFiniteVersion = (volume : Measure ℝ).prod (U ω : Measure T) := by
        simp only [g, Kernel.comap_apply, hω]
        rfl
      rw [h2]
      refine lintegral_congr fun s ↦ ?_
      simp only [coe_insertPoint, Measure.add_sub_cancel, boundedlyFiniteVersion_coe]
    · refine lintegral_congr_ae ?_
      filter_upwards [hζ.ae_isBoundedlyFinite] with ω hω
      simp only [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω, Prod.swap_prod_mk]
  have hle : ∀ᵐ μ ∂(P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion), g μ ≤ h μ := hh.ae_le_of_compProd_le g inferInstance hg.le
  have heq : (P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) ⊗ₘ h = (P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) ⊗ₘ g := by
    refine le_antisymm (hh.compProd_le.trans hg.ge) (Measure.le_iff.2 fun A hA ↦ ?_)
    rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
    exact lintegral_mono_ae (hle.mono fun μ hμ ↦ hμ _)
  filter_upwards [ae_of_ae_map hZ.aemeasurable (Kallenberg.Internal.Measure.ae_eq_of_compProd_eq_of_isFiniteMeasure heq), hNU]
    with ω h1 h2
  rw [h1]
  simp only [g, Kernel.comap_apply, h2]
  rfl

/-- Step for Theorem 31.18 of [kallenberg2021], the converse part: if `λ ⊗ U` is the Papangelou
kernel of a marked point process that satisfies condition (Σ), the process is a Cox process directed
by `λ ⊗ U`. -/
theorem isCoxProcess_of_ae_papangelouKernel_eq (hζ : IsMarkedPointProcess ζ P) (hpos : HasPosCondVoidProb ζ P)
    {U : Ω → BoundedlyFiniteMeasure T} (hU : Measurable U) {h : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T)}
    (hh : IsPapangelouKernel h ζ P)
    (heq : ∀ᵐ ω ∂P, h (ζ ω).boundedlyFiniteVersion = (volume : Measure ℝ).prod (U ω : Measure T)) :
    IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (U ω : Measure T)) P := by
  have hpp : IsPointProcess ζ P := hζ.toIsPointProcess
  have hborel : StandardBorelSpace (BoundedlyFiniteMeasure (ℝ × T)) := standardBorelSpace_boundedlyFiniteMeasure
  have hne : Nonempty (BoundedlyFiniteMeasure (ℝ × T)) := ⟨⟨0, inferInstance⟩⟩
  have hZ : Measurable fun ω ↦ (ζ ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hpp.measurable
  have hprob : IsProbabilityMeasure (P.map fun ω ↦ (ζ ω).boundedlyFiniteVersion) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  let V : BoundedlyFiniteMeasure (ℝ × T) → BoundedlyFiniteMeasure T := fun μ ↦ unitMarks (h μ)
  have hV : Measurable V := measurable_unitMarks.comp h.measurable
  have hVU : ∀ᵐ ω ∂P, V (ζ ω).boundedlyFiniteVersion = U ω := by
    filter_upwards [heq] with ω hω
    simp only [V, hω, unitMarks_volume_prod]
  have hI (F : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) → ℝ≥0∞) (hF : Measurable F) :=
    lintegral_map_eq_lintegral_insertPoint hpp hV (fun F hF ↦ by
      rw [lintegral_sub_dirac_eq_lintegral_papangelouKernel hpp (ae_isSimplePointMeasure_of_isMarkedPointProcess hζ) hpos hh hF]
      refine lintegral_congr_ae ?_
      filter_upwards [heq, hVU] with ω h1 h2
      rw [h1, h2]) hF
  obtain ⟨N, hN, hNi, hNV⟩ := exists_measurable_tailMarks T
  have hNVZ := ae_of_ae_map hZ.aemeasurable (hNV _ V hV hI)
  have hJ : SatisfiesJointInsertion (fun ω ↦ (ζ ω).boundedlyFiniteVersion) U P := by
    intro J hJ
    have hJN : Measurable fun q : (ℝ × T) × BoundedlyFiniteMeasure (ℝ × T) ↦ J ((N q.2, q.2), q.1) :=
      hJ.comp (((hN.comp measurable_snd).prodMk measurable_snd).prodMk measurable_fst)
    have h1 := hI _ hJN
    simp only [hNi] at h1
    have hm1 : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦ ∫⁻ s, J ((N μ, μ), s) ∂(μ : Measure (ℝ × T)) :=
      (measurable_left hJ).comp (hN.prodMk measurable_id)
    have hm2 : Measurable fun μ : BoundedlyFiniteMeasure (ℝ × T) ↦
        ∫⁻ s, J ((N μ, insertPoint μ s), s) ∂((volume : Measure ℝ).prod (V μ : Measure T)) :=
      measurable_lintegral_boundedlyFiniteMeasure (measurable_volumeProd.comp hV)
        ((measurable_insert_joint hJ).comp (((hN.comp measurable_fst).prodMk measurable_fst).prodMk measurable_snd))
    rw [lintegral_map hm1 hZ, lintegral_map hm2 hZ] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · refine lintegral_congr_ae ?_
      filter_upwards [hNVZ, hVU] with ω h2 h3
      rw [h2, h3]
    · refine lintegral_congr_ae ?_
      filter_upwards [hNVZ, hVU] with ω h2 h3
      rw [h2, h3]
  have hQ : HasCondDistrib (fun ω ↦ (ζ ω).boundedlyFiniteVersion) U (condDistrib (fun ω ↦ (ζ ω).boundedlyFiniteVersion) U P) P :=
    ⟨(hU.prodMk hZ).aemeasurable, (compProd_map_condDistrib hU.aemeasurable hZ.aemeasurable).symm⟩
  refine isCoxProcess_volume_prod_of_ae_map_eq hpp hU hQ ?_
  filter_upwards [ae_satisfiesVolumeProdMecke hZ hU hQ hJ] with u hu
  exact satisfiesVolumeProdMecke_iff.1 hu

/-- [kallenberg2021], Theorem 31.18: let `ξ` be a `T`-marked point process on `ℝ` that satisfies
condition (Σ), and let `ν` be a random measure on `T`. Then `ξ` is a Cox process directed by `λ ⊗ ν`
iff `λ ⊗ ν` is its Papangelou kernel. -/
theorem isCoxProcess_volume_prod_iff_ae_papangelouKernel_eq {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
    [LocalizedSpace T] {ζ : Ω → Measure (ℝ × T)} (hζ : IsMarkedPointProcess ζ P) (hpos : HasPosCondVoidProb ζ P) {ν : Ω → Measure T}
    (hν : IsRandomMeasure ν P) {h : Kernel (BoundedlyFiniteMeasure (ℝ × T)) (ℝ × T)} (hh : IsPapangelouKernel h ζ P) :
    IsCoxProcess ζ (fun ω ↦ (volume : Measure ℝ).prod (ν ω).boundedlyFiniteVersion) P ↔
      ∀ᵐ ω ∂P, h (ζ ω).boundedlyFiniteVersion = (volume : Measure ℝ).prod (ν ω).boundedlyFiniteVersion := by
  have hU : Measurable fun ω ↦ (ν ω).boundedlyFiniteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hν.measurable
  exact ⟨fun hC ↦ ae_papangelouKernel_eq_of_isCoxProcess hU hC hh, isCoxProcess_of_ae_papangelouKernel_eq hζ hpos hU hh⟩

end Main

end Kallenberg.Internal.PalmMeasures
