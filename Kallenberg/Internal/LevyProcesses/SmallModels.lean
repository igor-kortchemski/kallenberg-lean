/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.InfinitelyDivisible.Assembly
public import Kallenberg.Internal.InfinitelyDivisible.Diffuse
-- `import all` for the private `charFun_multivariateGaussian_eq_cexp_quadratic`
import all Kallenberg.Internal.InfinitelyDivisible.Diffuse
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
-- `import all` for the private `ae_poisson_apply_eq_zero_of_zero`
import all Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.DefinitionChecks
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `isLevyProcess_of_identDistrib_path`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.LevyItoConstruction
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.LevyProcesses.LevyItoRepresentation
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Auxiliary results: Common realization with uniformly bounded jumps

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.SmallModels

/-- Simultaneous realization of a sequence of Lévy processes on one probability space, with
characteristics `S n` and almost surely uniformly bounded jumps of size at most `r n`. -/
theorem realize {d : ℕ} (S : ℕ → LevyTriple d) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hs : ∀ n, (S n).levy {x | r n < ‖x‖} = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P ∧ (∀ n t, Measurable (U n t)) ∧ (∀ n, IsLevyProcess (U n) P) ∧
        (∀ n, HasCharacteristics (P.map (U n 1)) (S n)) ∧
          ∀ n, ∀ᵐ ω ∂P,
            IsCadlag (fun t ↦ U n t ω) ∧ ∀ t, ‖pathJump (fun s ↦ U n s ω) t‖ ≤ r n := by
  classical
  choose σ hσ using fun n => (_root_.Kallenberg.exists_isLevyItoRepresentation (S n)).1
  choose Ωn mn Pn Xn Bn ηn hPn hXnm hrep using fun n =>
    (_root_.Kallenberg.exists_isLevyItoRepresentation (S n)).2 (σ n) (hσ n)
  let : ∀ n, MeasurableSpace (Ωn n) := mn
  let Ω := (n : ℕ) → Ωn n
  let : MeasurableSpace Ω := inferInstance
  let : ∀ n, IsProbabilityMeasure (Pn n) := hPn
  let P : Measure Ω := Measure.infinitePi Pn
  have : IsProbabilityMeasure P := inferInstance
  let U : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun n t ω => Xn n t (ω n)
  have hUm : ∀ n t, Measurable (U n t) := fun n t =>
    (hXnm n t).comp (measurable_pi_apply n)
  have hLevyXn : ∀ n, IsLevyProcess (Xn n) (Pn n) := fun n =>
    _root_.Kallenberg.Internal.LevyProcesses.isLevyProcess_of_isLevyItoRepresentation (hrep n)
  have hLevyU : ∀ n, IsLevyProcess (U n) P := by
    intro n
    refine _root_.Kallenberg.Internal.LevyProcesses.isLevyProcess_of_identDistrib_path (hUm n) (hLevyXn n) ?_
    let g : Ωn n → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) := fun ω t => Xn n t ω
    have hgm : Measurable g := measurable_pi_iff.2 (hXnm n)
    have hmp : MeasurePreserving (Function.eval n) P (Pn n) :=
      measurePreserving_eval_infinitePi Pn n
    have hf : (fun (ω : Ω) (t : ℝ≥0) => U n t ω) = g ∘ Function.eval n := rfl
    refine ⟨?_, ?_, ?_⟩
    · exact (measurable_pi_iff.2 (hUm n)).aemeasurable
    · exact hgm.aemeasurable
    · rw [hf, ← Measure.map_map hgm hmp.measurable, hmp.map_eq]
  have hCharU : ∀ n, HasCharacteristics (P.map (U n 1)) (S n) := by
    intro n
    have hmp : MeasurePreserving (Function.eval n) P (Pn n) :=
      measurePreserving_eval_infinitePi Pn n
    have hmap1 : P.map (U n 1) = (Pn n).map (Xn n 1) := by
      have hf : U n 1 = (Xn n 1) ∘ (Function.eval n) := rfl
      rw [hf, ← Measure.map_map (hXnm n 1) hmp.measurable, hmp.map_eq]
    rw [hmap1]
    exact _root_.Kallenberg.hasCharacteristics_of_isLevyItoRepresentation (hrep n) (hσ n).symm rfl rfl
  have hJump : ∀ n, ∀ᵐ ω ∂P,
      IsCadlag (fun t ↦ U n t ω) ∧ ∀ t, ‖pathJump (fun s ↦ U n s ω) t‖ ≤ r n := by
    intro n
    let B : Set (EuclideanSpace ℝ (Fin d)) := {x | r n < ‖x‖}
    let C : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.univ ×ˢ (JumpVector.val ⁻¹' B)
    have hC : MeasurableSet C :=
      MeasurableSet.prod MeasurableSet.univ
        ((measurableSet_lt measurable_const measurable_norm).preimage (f := JumpVector.val) JumpVector.measurable_val)
    have hSFin : SigmaFinite (S n).levy :=
      _root_.Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure (hrep n).isLevyMeasure
    have hνC : levyIntensity (S n).levy C = 0 := by
      have h := _root_.Kallenberg.Internal.LevyProcesses.levyIntensity_prod (S n).levy
        (A := Set.univ) (B := B) (measurableSet_lt measurable_const measurable_norm) (by
          simp only [B, Set.mem_ofPred_eq, norm_zero, not_lt]
          exact (hr n).le)
      rw [h, hs n]
      simp
    have hzeroC : ∀ᵐ ω' ∂Pn n, ηn n ω' C = 0 :=
      _root_.Kallenberg.Internal.InfinitelyDivisible.ae_poisson_apply_eq_zero_of_zero (hrep n).isPoissonProcess hC hνC
    have hcad : ∀ᵐ ω' ∂Pn n,
        (IsCadlag fun t ↦ Xn n t ω') ∧ ηn n ω' = jumpMeasure (Xn n) ω' :=
      _root_.Kallenberg.ae_eq_jumpMeasure_of_isLevyItoRepresentation (hrep n)
    have hae : ∀ᵐ ω' ∂Pn n,
        IsCadlag (fun t ↦ Xn n t ω') ∧ ∀ t, ‖pathJump (fun s ↦ Xn n s ω') t‖ ≤ r n := by
      filter_upwards [hcad, hzeroC] with ω' hcj hηzero
      obtain ⟨hcadω', hjumpω'⟩ := hcj
      refine ⟨hcadω', fun t => ?_⟩
      by_contra hgt
      have hpos : r n < ‖pathJump (fun s ↦ Xn n s ω') t‖ := not_le.mp hgt
      have ht : 0 < t := by
        by_contra ht0
        have ht' : t = 0 := le_antisymm (not_lt.mp ht0) zero_le
        rw [ht', pathJump_zero_eq] at hpos
        simp at hpos
        linarith [hr n]
      have hne : pathJump (fun s ↦ Xn n s ω') t ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hpos
        linarith [hr n]
      let v : JumpVector (EuclideanSpace ℝ (Fin d)) :=
        ⟨pathJump (fun s ↦ Xn n s ω') t, hne⟩
      have hmem : (t, v) ∈ C := by
        refine ⟨trivial, ?_⟩
        exact hpos
      have hjumpC : jumpPointMeasure (fun s ↦ Xn n s ω') C ≠ 0 :=
        (_root_.Kallenberg.Internal.LevyProcesses.jumpPointMeasure_ne_zero_iff hcadω' hC).2
          ⟨t, v, ht, rfl, hmem⟩
      rw [hjumpω'] at hηzero
      exact hjumpC hηzero
    have hmp : MeasurePreserving (Function.eval n) P (Pn n) :=
      measurePreserving_eval_infinitePi Pn n
    exact hmp.quasiMeasurePreserving.ae hae
  exact ⟨Ω, inferInstance, P, U, inferInstance, hUm, hLevyU, hCharU, hJump⟩

/-- The centered Gaussian limit law of Lévy processes with vanishing large-jump cutoff, zero
truncated drift and converging truncated covariance. -/
theorem normal {d : ℕ} {S : ℕ → LevyTriple d} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (h : ∀ n, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (S n))
    {r : ℕ → ℝ} (hz : Tendsto r atTop (𝓝 0))
    (hs : ∀ n, (S n).levy {x | r n < ‖x‖} = 0)
    (hd : ∀ n, (S n).truncDrift 1 = 0)
    (σ : Matrix (Fin d) (Fin d) ℝ)
    (hc : Tendsto (fun n ↦ (S n).truncCov 1) atTop (𝓝 (σ * σ.transpose))) :
    Tendsto μ atTop (𝓝 (multivariateGaussian 0 (σ * σ.transpose)).toProbabilityMeasure) := by
  have hpsd : (σ * σ.transpose).PosSemidef := by
    have h' := Matrix.posSemidef_self_mul_conjTranspose σ
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h'
  let T₀ : LevyTriple d :=
    { cov := σ * σ.transpose
      drift := 0
      levy := 0
      posSemidef := hpsd
      isLevyMeasure := ⟨by simp, by simp⟩ }
  have hT : ∀ n u, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
      cexp (_root_.Kallenberg.Internal.InfinitelyDivisible.levyExponent (S n) u) :=
    fun n u => _root_.Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent (h n) u
  have hT₀ : ∀ u, charFun ((multivariateGaussian 0 (σ * σ.transpose)).toProbabilityMeasure :
      Measure (EuclideanSpace ℝ (Fin d))) u = cexp (_root_.Kallenberg.Internal.InfinitelyDivisible.levyExponent T₀ u) := by
    intro u
    have hgauss := _root_.Kallenberg.Internal.InfinitelyDivisible.charFun_multivariateGaussian_eq_cexp_quadratic
      (T := T₀) u
    have hcoe : ((multivariateGaussian 0 (σ * σ.transpose)).toProbabilityMeasure :
        Measure (EuclideanSpace ℝ (Fin d))) = multivariateGaussian 0 T₀.cov := rfl
    rw [hcoe, hgauss]
    congr 1
    simp [_root_.Kallenberg.Internal.InfinitelyDivisible.levyExponent, T₀]
  have hCov : Tendsto (fun n ↦ (S n).truncCov 1) atTop (𝓝 (T₀.truncCov 1)) := by
    have hT0 : T₀.truncCov 1 = σ * σ.transpose := by
      ext i j
      simp [T₀, LevyTriple.truncCov]
    rw [hT0]
    exact hc
  have hDrift : Tendsto (fun n ↦ (S n).truncDrift 1) atTop (𝓝 (T₀.truncDrift 1)) := by
    have hT0 : T₀.truncDrift 1 = 0 := by
      simp [T₀, LevyTriple.truncDrift]
    rw [hT0]
    simp [hd]
  have hLevy : TendstoPunctured (fun n ↦ (S n).levy) atTop T₀.levy := by
    intro f hf
    have hT0 : T₀.levy = 0 := rfl
    rw [hT0, lintegral_zero_measure]
    have hzero := hf.eventually_eq_zero
    rw [Metric.eventually_nhds_iff] at hzero
    obtain ⟨δ, hδ, hδf⟩ := hzero
    have hev : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal (f x) ∂(S n).levy = 0 := by
      filter_upwards [hz.eventually (Iio_mem_nhds hδ)] with n hn
      have hae : ∀ᵐ x ∂(S n).levy, ENNReal.ofReal (f x) = (0 : ℝ≥0∞) := by
        have hnorm : ∀ᵐ x ∂(S n).levy, ‖x‖ ≤ r n := by
          rw [ae_iff]
          simpa using hs n
        filter_upwards [hnorm] with x hx
        have hxlt : ‖x‖ < δ := lt_of_le_of_lt hx hn
        have hf0 : f x = 0 := hδf (by simpa [dist_zero_right] using hxlt)
        simp [hf0]
      rw [lintegral_congr_ae hae, lintegral_zero]
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hiff := _root_.Kallenberg.Internal.InfinitelyDivisible.tendsto_iff_of_levyExponent (d := d) (μ := μ)
    (μ₀ := (multivariateGaussian 0 (σ * σ.transpose)).toProbabilityMeasure)
    (T := S) (T₀ := T₀) hT hT₀ (h := (1 : ℝ)) one_pos (by simp [T₀])
  exact hiff.mpr ⟨hCov, hDrift, hLevy⟩

end Kallenberg.Internal.LevyProcesses.SmallModels
