/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
public import Kallenberg.Internal.ParticleSystems.TransferDirector
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.RandomMeasureBasics
import Kallenberg.Internal.PointProcesses.Laplace

/-! # Auxiliary results: Cox parents and uniqueness under thinning

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.ParticleSystems

namespace ScaledParent

/-- For a test function `f` and `p` in `[0, 1]`, the logarithmic transform
`g = -log (1 - p (1 - e^{-f}))` satisfies `1 - e^{-g} = p (1 - e^{-f})`, including at the
endpoints. -/
private lemma ofReal_one_sub_expNeg_negLog_eq_mul {S : Type*} {p : I} {f : S → ℝ≥0∞} (s : S) :
    ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (1 - (p : ℝ) * (1 - ENNReal.expNeg (f s))))) =
      ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (1 - ENNReal.expNeg (f s)) := by
  have he0 : 0 ≤ ENNReal.expNeg (f s) := Kallenberg.Internal.PointProcesses.expNeg_nonneg _
  have he1 : ENNReal.expNeg (f s) ≤ 1 := Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hy0 : 0 ≤ 1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)) := by
    have hmul : (p : ℝ) * (1 - ENNReal.expNeg (f s)) ≤ 1 := by
      have h1 : (p : ℝ) * (1 - ENNReal.expNeg (f s)) ≤ (p : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hp0
      linarith
    linarith
  have hy1 : 1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)) ≤ 1 := by
    have hmul : 0 ≤ (p : ℝ) * (1 - ENNReal.expNeg (f s)) :=
      mul_nonneg hp0 (by linarith)
    linarith
  have hneg : ENNReal.expNeg (ENNReal.negLog
      (1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)))) =
      1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)) :=
    (Kallenberg.negLog_expNeg_and_expNeg_negLog.2 _ ⟨hy0, hy1⟩)
  calc ENNReal.ofReal (1 - ENNReal.expNeg
        (ENNReal.negLog (1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)))))
      = ENNReal.ofReal (1 - (1 - (p : ℝ) * (1 - ENNReal.expNeg (f s)))) := by rw [hneg]
    _ = ENNReal.ofReal ((p : ℝ) * (1 - ENNReal.expNeg (f s))) := by
          congr 1
          ring
    _ = ENNReal.ofReal (p : ℝ) * ENNReal.ofReal (1 - ENNReal.expNeg (f s)) :=
          ENNReal.ofReal_mul hp0

/-- If `X` is a Cox process directed by `D` and `p` is in `(0, 1]`, there is a `p`-thinning `Z`
of a Cox process `Y` directed by `H` such that `Z` has the law of `X` and `H` has the law of
`p⁻¹ D`. -/
theorem parent {S : Type v} {Ω : Type u} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [StandardBorelSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {X D : Ω → Measure S} (h : IsCoxProcess X D P) {p : I} (hp : 0 < p) :
    ∃ (W : Type v) (_ : MeasurableSpace W) (Q : Measure W) (Z Y H : W → Measure S),
      IsProbabilityMeasure Q ∧ IsThinning Z Y (fun _ ↦ p) Q ∧ IsCoxProcess Y H Q ∧
        IdentDistrib Z X Q P ∧
        IdentDistrib H (fun ω ↦ (ENNReal.ofReal p)⁻¹ • D ω) Q P := by
  classical
  let a : ℝ≥0∞ := ENNReal.ofReal (p : ℝ)
  have hpR0 : (0 : ℝ) < (p : ℝ) := hp
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hpR0).ne'
  have hatop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hinvtop : a⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr ha0
  let E : Ω → Measure S := fun ω ↦ a⁻¹ • D ω
  have hDmeas : Measurable D := h.directing.measurable
  have hEmeas : Measurable E :=
    (Kallenberg.Internal.PointProcesses.measurable_smul_measure a⁻¹).comp hDmeas
  have hEfin : ∀ᵐ ω ∂P, (E ω).IsBoundedlyFinite := by
    filter_upwards [h.directing.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.PointProcesses.isBoundedlyFinite_smul a⁻¹ hinvtop hω
  let Q₀ : Measure (Measure S) := P.map E
  have hQ₀prob : IsProbabilityMeasure Q₀ := by
    change IsProbabilityMeasure (P.map E)
    infer_instance
  have hQ₀fin : ∀ᵐ μ ∂Q₀, μ.IsBoundedlyFinite := by
    change ∀ᵐ μ ∂(P.map E), μ.IsBoundedlyFinite
    rw [ae_map_iff hEmeas.aemeasurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact hEfin
  have scaledParentPoissonKernel : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let Q : Measure (Measure S × Measure S) := Q₀ ⊗ₘ poissonKernel S
  have hQprob : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (Q₀ ⊗ₘ poissonKernel S)
    infer_instance
  obtain ⟨hLawfst, hCoxY⟩ := Kallenberg.isCoxProcess_snd_fst Q₀ hQ₀fin
  have hYpt : IsPointProcess (Prod.snd : Measure S × Measure S → Measure S) Q :=
    Kallenberg.isPointProcess_of_isCoxProcess hCoxY
  obtain ⟨W, mW, Q', π', Z, hQ'prob, hπ', hsurj', hZthin⟩ :=
    Kallenberg.exists_extension_isThinning (P := Q) hYpt
      (p := fun _ : S ↦ p) measurable_const
  let Y : W → Measure S := fun ω ↦ Prod.snd (π' ω)
  let H : W → Measure S := fun ω ↦ Prod.fst (π' ω)
  have hYcox : IsCoxProcess Y H Q' :=
    Kallenberg.Internal.PointProcesses.isCoxProcess_comp_measurePreserving hCoxY hπ'
  have hHmeas : Measurable H := measurable_fst.comp hπ'.measurable
  have hYmeas : Measurable Y := measurable_snd.comp hπ'.measurable
  have hHdist : IdentDistrib H (fun ω ↦ a⁻¹ • D ω) Q' P := by
    have hmap : Measure.map H Q' = Measure.map (fun ω ↦ a⁻¹ • D ω) P := by
      calc Measure.map H Q'
          = Measure.map (Prod.fst ∘ π') Q' := rfl
        _ = Measure.map Prod.fst (Measure.map π' Q') := by
              rw [Measure.map_map measurable_fst hπ'.measurable]
        _ = Measure.map Prod.fst Q := by rw [hπ'.map_eq]
        _ = Q₀ := by
              change Measure.map Prod.fst (Q₀ ⊗ₘ poissonKernel S) = Q₀
              exact hLawfst.map_eq
        _ = Measure.map E P := rfl
        _ = Measure.map (fun ω ↦ a⁻¹ • D ω) P := rfl
    exact ⟨hHmeas.aemeasurable, hEmeas.aemeasurable, hmap⟩
  have hZpt : IsPointProcess Z Q' :=
    (Kallenberg.isPointProcess_and_ae_le_of_isThinning hZthin).1
  have hXpt : IsPointProcess X P := Kallenberg.isPointProcess_of_isCoxProcess h
  have hZrand : IsRandomMeasure Z Q' := hZpt.toIsRandomMeasure
  have hXrand : IsRandomMeasure X P := hXpt.toIsRandomMeasure
  have hZdist : IdentDistrib Z X Q' P := by
    refine Kallenberg.identDistrib_of_integral_expNeg_eq hZrand hXrand ?_
    intro f hf _
    let φ : S → ℝ≥0∞ := fun s ↦ (f s : ℝ≥0∞)
    have hφ_meas : Measurable φ := measurable_coe_nnreal_ennreal.comp hf
    let ψ : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (1 - ENNReal.expNeg (φ s))
    have hψ_meas : Measurable ψ :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hφ_meas))
    let g : S → ℝ≥0∞ := fun s ↦
      ENNReal.negLog (1 - (p : ℝ) * (1 - ENNReal.expNeg (φ s)))
    have hg_meas : Measurable g :=
      Kallenberg.Internal.PointProcesses.measurable_negLog.comp
        (measurable_const.sub (measurable_const.mul
          (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hφ_meas))))
    have hψg : ∀ s : S, ENNReal.ofReal (1 - ENNReal.expNeg (g s)) = a * ψ s := by
      intro s
      simpa [a, ψ, g, φ] using
        (ScaledParent.ofReal_one_sub_expNeg_negLog_eq_mul (p := p) (f := φ) s)
    have hcondZ := Kallenberg.condExp_expNeg_of_isThinning hZthin hφ_meas
    have h1 : ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂Z ω) ∂Q' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂Y ω) ∂Q' :=
      Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp hYmeas hcondZ
    have hcondY := Kallenberg.condExp_expNeg_of_isCoxProcess hYcox hg_meas
    have h2 : ∫ ω, ENNReal.expNeg (∫⁻ s, g s ∂Y ω) ∂Q' =
        ∫ ω, ENNReal.expNeg
          (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (g s)) ∂H ω) ∂Q' :=
      Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp hHmeas hcondY
    have h3 : ∫ ω, ENNReal.expNeg
          (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (g s)) ∂H ω) ∂Q' =
        ∫ ω, ENNReal.expNeg (∫⁻ s, a * ψ s ∂H ω) ∂Q' := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      exact congrArg ENNReal.expNeg (lintegral_congr fun s => hψg s)
    have h4 : ∫ ω, ENNReal.expNeg (∫⁻ s, a * ψ s ∂H ω) ∂Q' =
        ∫ ω, ENNReal.expNeg (a * ∫⁻ s, ψ s ∂H ω) ∂Q' := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [lintegral_const_mul a hψ_meas]
    let F : Measure S → ℝ := fun μ => ENNReal.expNeg (a * ∫⁻ s, ψ s ∂μ)
    have hF_meas : Measurable F := by
      have hint : Measurable fun μ : Measure S => ∫⁻ s, ψ s ∂μ :=
        Measure.measurable_lintegral hψ_meas
      exact Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (measurable_const.mul hint)
    have h5 : ∫ ω, ENNReal.expNeg (a * ∫⁻ s, ψ s ∂H ω) ∂Q' =
        ∫ ω, ENNReal.expNeg (a * ∫⁻ s, ψ s ∂E ω) ∂P :=
      (hHdist.comp hF_meas).integral_eq
    have hcancel : ∀ ω : Ω, a * ∫⁻ s, ψ s ∂E ω = ∫⁻ s, ψ s ∂D ω := by
      intro ω
      dsimp [E]
      rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel ha0 hatop, one_mul]
    have h6 : ∫ ω, ENNReal.expNeg (a * ∫⁻ s, ψ s ∂E ω) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ s, ψ s ∂D ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [hcancel ω]
    have hcondX := Kallenberg.condExp_expNeg_of_isCoxProcess h hφ_meas
    have h7 : ∫ ω, ENNReal.expNeg (∫⁻ s, ψ s ∂D ω) ∂P =
        ∫ ω, ENNReal.expNeg (∫⁻ s, φ s ∂X ω) ∂P :=
      (Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp hDmeas hcondX).symm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))
  exact ⟨W, mW, Q', Z, Y, H, hQ'prob, hZthin, hYcox, hZdist, by
    simpa [E, a] using hHdist⟩

end ScaledParent

/-- [kallenberg2021], Corollary 30.8 (Mecke), last assertion: let `ξ` be a Cox process directed by
`η`. If `ξ` has the law of a `p`-thinning of a point process `ξ₀`, for some `p` in `(0, 1]`, then
`ξ₀` is a Cox process, on an extension of its probability space, and its directing measure has the
law of `p⁻¹ η`. This holds for every such `ξ₀`. -/
theorem exists_extension_isCoxProcess_of_isThinning {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {p : I} (hp : 0 < p)
    {Ω₀ : Type w} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ζ ξ₀ : Ω₀ → Measure S} (hζ : IsThinning ζ ξ₀ (fun _ ↦ p) P₀)
    (hid : IdentDistrib ξ ζ P P₀) :
    ∃ (Ω' : Type (max w v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω₀) (θ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P₀ ∧ Function.Surjective π ∧
        IsCoxProcess (fun ω ↦ ξ₀ (π ω)) θ P' ∧
        IdentDistrib θ (fun ω ↦ (ENNReal.ofReal p)⁻¹ • η ω) P' P := by
  classical
  obtain ⟨W, mW, Q, Z, Y, H, hQprob, hZthin, hYcox, hZdist, hHdist⟩ :=
    ScaledParent.parent hξ hp
  have hζZ : IdentDistrib ζ Z P₀ Q := hid.symm.trans hZdist.symm
  have hξ₀Y : IdentDistrib ξ₀ Y P₀ Q :=
    (Kallenberg.identDistrib_iff_of_isThinning (fun _ ↦ hp) hζ hZthin).mp hζZ
  obtain ⟨Ω', m', P', π, θ, hP'prob, hπ, hsurj, hCoxξ₀, hθH⟩ :=
    Kallenberg.Internal.ParticleSystems.TransferDirector.extend
      (P := P₀) (Q := Q) (hx := hζ.source.measurable) hYcox hξ₀Y
  exact ⟨Ω', m', P', π, θ, hP'prob, hπ, hsurj, hCoxξ₀, hθH.trans hHdist⟩

end Kallenberg.Internal.ParticleSystems
