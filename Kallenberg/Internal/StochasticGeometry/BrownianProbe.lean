/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.Internal.StochasticCalculus.BrownianQuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.CovariationStopping
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticGeometry.BracketPullback
public import Kallenberg.Internal.StochasticGeometry.FlatMartingale
public import Kallenberg.Internal.StochasticGeometry.FlatVersions
public import Kallenberg.Internal.StochasticGeometry.FormPullback
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.StochasticGeometry.ProcessChecks

/-! # Auxiliary results: A stopped Brownian test in any universe

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace BrownianProbe

universe w

/-! ### Comparison of the initial coefficients -/

/-- If `β · T ≤ κ · T` for a continuous nondecreasing path `T` that starts at `0` and is positive at
positive times, and for continuous `β` and `κ`, then `β 0 ≤ κ 0`. -/
private lemma coeff_le_of_pathIntegral_le {T β κ : ℝ≥0 → ℝ} (hT : Monotone T) (hTc : Continuous T) (hT0 : T 0 = 0)
    (hpos : ∀ t, 0 < t → 0 < T t) (hβ : Continuous β) (hκ : Continuous κ) (h : ∀ t, pathIntegral β T t ≤ pathIntegral κ T t) :
    β 0 ≤ κ 0 := by
  by_contra! hlt
  have hη : 0 < (β 0 - κ 0) / 2 := by linarith
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), (β 0 - κ 0) / 2 < β s - κ s :=
    (hβ.sub hκ).continuousAt.eventually (lt_mem_nhds (show (β 0 - κ 0) / 2 < β 0 - κ 0 by linarith))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
  let t : ℝ≥0 := ⟨ρ / 2, by linarith⟩
  have ht : 0 < t := by
    rw [← NNReal.coe_pos]
    change 0 < ρ / 2
    linarith
  have hv : LocallyBoundedVariationOn T Set.univ := (hT.monotoneOn _).locallyBoundedVariationOn
  have hrc := hTc.isRightContinuous
  let _ := isLocallyFiniteMeasure_pathVariationMeasure T
  have hint : ∀ v : ℝ≥0 → ℝ, Continuous v → IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure T) := fun v hc ↦ hc.integrableOn_Ioc
  obtain ⟨-, hone, -, hspec⟩ := pathIntegral_spec hv hrc
  obtain ⟨hme, hval⟩ := hspec hT
  have h1 := pathIntegral_sub hv hrc (hint β hβ) (hint κ hκ)
  have h2 : pathIntegral (fun _ ↦ (β 0 - κ 0) / 2 * 1) T t = (β 0 - κ 0) / 2 * T t := by
    rw [pathIntegral_const_mul, hone, hT0, sub_zero]
  have h3 : pathIntegral (fun _ ↦ (β 0 - κ 0) / 2 * 1) T t ≤ pathIntegral (fun s ↦ β s - κ s) T t := by
    rw [hval, hval, ← hme]
    refine setIntegral_mono_on (hint _ continuous_const) (hint _ (hβ.sub hκ)) measurableSet_Ioc fun s hs ↦ ?_
    rw [mul_one]
    refine (hρs ?_).le
    have hst : (s : ℝ) ≤ ρ / 2 := NNReal.coe_le_coe.2 hs.2
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
    linarith
  have h4 := mul_pos hη (hpos t ht)
  have h5 := h t
  linarith

/-! ### The stopped Brownian motion -/

/-- In every universe there is a filtered probability space, with a right-continuous and complete
filtration, that carries a Brownian motion stopped at its first exit from `(-δ, δ)`: a continuous
local martingale `Y` with values in `[-δ, δ]` that starts at `0`, whose quadratic variation `T` is
nondecreasing and positive at positive times. -/
private lemma exists_stoppedBrownian {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (Y T : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsContinuousLocalMartingale 𝓕 P Y ∧ IsCovariation 𝓕 P Y Y T ∧
      ∀ ω, (Continuous fun t ↦ Y t ω) ∧ Y 0 ω = 0 ∧ (∀ t, |Y t ω| ≤ δ) ∧ (Monotone fun t ↦ T t ω) ∧ (Continuous fun t ↦ T t ω) ∧
        T 0 ω = 0 ∧ ∀ t, 0 < t → 0 < T t ω := by
  let _ : (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Unit))).IsRightContinuous := ⟨le_top⟩
  obtain ⟨Ω, m, P, 𝓕, π, B, hP, hext, hB, -⟩ :=
    exists_isStandardExtensionBy_brownian (P := Measure.dirac (ULift.up.{w} ())) (𝓕 := ⊤) 1
  have hrc := hext.isRightContinuous
  have h𝓕 := hext.isCompleteFor
  have hb := isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced.1 hB 0
  obtain ⟨hM, hC⟩ := Internal.StochasticCalculus.isCovariation_brownian hb.isBrownianReal hb.hasIndepFutureIncrements
  obtain ⟨W, hWa, hW, hBW⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hM.stronglyAdapted hM.continuous
    (p := fun x ↦ x 0 = 0) rfl hb.isBrownianReal.eval_zero_ae_eq_zero
  have hWM := IsContinuousLocalMartingale.congr h𝓕 hM hBW
  have hWC := IsCovariation.congr h𝓕 hC hBW hBW (Indistinguishable.refl P _)
  have hnc : ∀ ω, Continuous fun t ↦ ‖W t ω‖ := fun ω ↦ (hW ω).1.norm
  have hσ := isStoppingTime_firstLevel h𝓕 (Y := fun t ω ↦ ‖W t ω‖) (fun t ↦ (hWa t).norm) hnc δ
  refine ⟨Ω, m, P, 𝓕, stoppedProcess W (debut {p : ℝ≥0 × Ω | δ ≤ ‖W p.1 p.2‖}),
    stoppedProcess (fun t _ ↦ (t : ℝ)) (debut {p : ℝ≥0 × Ω | δ ≤ ‖W p.1 p.2‖}), hP, hrc, h𝓕,
    isContinuousLocalMartingale_stoppedProcess h𝓕 hWM hσ,
    (Internal.StochasticCalculus.isCovariation_stoppedProcess h𝓕 hWM hWM hWC hσ).2, fun ω ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact continuous_stoppedProcess (hW ω).1 _
  · rw [stoppedProcess_zero_time]
    exact (hW ω).2
  · intro t
    refine stoppedProcess_firstLevel_le (Y := fun t ω ↦ ‖W t ω‖) (hnc ω) ?_ t
    rw [show W 0 ω = 0 from (hW ω).2, norm_zero]
    exact hδ.le
  · exact monotone_stoppedProcess NNReal.coe_mono
  · exact continuous_stoppedProcess NNReal.continuous_coe _
  · rw [stoppedProcess_zero_time, NNReal.coe_zero]
  · intro t ht
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ‖W s ω‖ < δ := by
      refine (hnc ω).continuousAt.eventually (gt_mem_nhds ?_)
      change ‖W 0 ω‖ < δ
      rw [show W 0 ω = 0 from (hW ω).2, norm_zero]
      exact hδ
    obtain ⟨ρ, hρ, hρs⟩ := Metric.eventually_nhds_iff.1 hev
    let r : ℝ≥0 := ⟨ρ, hρ.le⟩
    have hle : (r : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | δ ≤ ‖W p.1 p.2‖} ω := by
      refine le_sInf ?_
      rintro _ ⟨s, hs, rfl⟩
      refine WithTop.coe_le_coe.2 (not_lt.1 fun hlt ↦ ?_)
      refine absurd (hρs (y := s) ?_) (not_lt.2 hs)
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg]
      exact hlt
    have hpos : (0 : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | δ ≤ ‖W p.1 p.2‖} ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 (show 0 < r from hρ)) hle
    refine NNReal.coe_pos.2 (WithTop.coe_lt_coe.1 ?_)
    rw [coe_untopA_min]
    exact lt_min (WithTop.coe_lt_coe.2 ht) hpos

/-! ### A global smooth curve that is a geodesic near the origin -/

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]

/-- The unit vector of `ℝ^1`. -/
private noncomputable abbrev unitVec : Fin 1 → ℝ := Pi.single 0 (1 : ℝ)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] in
/-- The pull-back of a bilinear form by `z ↦ γ (z 0)`, on the unit vector, is its value on the
velocity of `γ`. -/
private lemma pullback_unitVec {φ : (Fin 1 → ℝ) → S} {γ : ℝ → S} {z : Fin 1 → ℝ} (hφ : φ =ᶠ[𝓝 z] fun y ↦ γ (y 0))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (z 0)) (b : ∀ p : S, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ b z unitVec unitVec =
      b (γ (z 0)) (mfderiv 𝓘(ℝ, ℝ) I γ (z 0) (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ (z 0) (1 : ℝ)) := by
  rw [IntervalChecks.pullbackBilinearForm_congr hφ]
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have h1 : mfderiv 𝓘(ℝ, Fin 1 → ℝ) I (fun y : Fin 1 → ℝ ↦ γ (y 0)) z unitVec = mfderiv 𝓘(ℝ, ℝ) I γ (z 0) (1 : ℝ) := by
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, Fin 1 → ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := I) (f := L) (g := γ) z hγ
      L.mdifferentiableAt unitVec
    refine h2.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (z 0)) ?_)
    rw [L.mfderiv_eq]
    exact Pi.single_eq_same (M := fun _ : Fin 1 ↦ ℝ) 0 1
  change b (γ (z 0)) (mfderiv 𝓘(ℝ, Fin 1 → ℝ) I (fun y : Fin 1 → ℝ ↦ γ (y 0)) z unitVec)
    (mfderiv 𝓘(ℝ, Fin 1 → ℝ) I (fun y : Fin 1 → ℝ ↦ γ (y 0)) z unitVec) = _
  rw [h1]

/-- For every tangent vector `u` at `x` there is a smooth map `φ : ℝ^1 → S`, defined everywhere,
with velocity `u` at the origin, along which the second derivatives of the smooth functions are the
values of their Hessians on the velocity, near the origin. -/
private lemma exists_curve (D : HessianConnection I S) (x : S) (u : TangentSpace I x) :
    ∃ δ > (0 : ℝ), ∃ φ : C^∞⟮𝓘(ℝ, Fin 1 → ℝ), Fin 1 → ℝ; I, S⟯,
      (∀ b : ∀ p : S, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
        pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ b 0 unitVec unitVec = b x u u) ∧
      ∀ (f : C^∞⟮I, S; ℝ⟯) (z : Fin 1 → ℝ), |z 0| ≤ δ →
        (flatConnection (Fin 1 → ℝ)).hessian (f.comp φ) z unitVec unitVec =
          pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ (fun p ↦ D.hessian f p) z unitVec unitVec := by
  obtain ⟨ε, hε, γ, hgeo, -, -, hb, -, -⟩ := GeodesicFlow.exists_velocity D x u
  have hγs := hgeo.2.2.1
  obtain ⟨q, -, hqs, hq01, hq1⟩ := SmoothCutoff.cutoff 𝓘(ℝ, ℝ) (K := Set.Icc (-(ε / 2)) (ε / 2)) (U := Set.Ioo (-ε) ε) isCompact_Icc
    isOpen_Ioo fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hmaps : ∀ s : ℝ, q s * s ∈ Set.Ioo (-ε) ε := by
    intro s
    by_cases hs : s ∈ tsupport q
    · have h1 := hqs hs
      rw [Set.mem_Ioo, ← abs_lt] at h1 ⊢
      rw [abs_mul, abs_of_nonneg (hq01 s).1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg s) (hq01 s).2) h1
    · rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
      exact ⟨by linarith, hε⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ ↦ γ (q s * s) :=
    contMDiffOn_univ.1 (hγs.comp (q.contMDiff.mul contMDiff_id).contMDiffOn fun s _ ↦ hmaps s)
  let g : C^∞⟮𝓘(ℝ, ℝ), ℝ; I, S⟯ := ⟨fun s ↦ γ (q s * s), hg⟩
  let L : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let φ : C^∞⟮𝓘(ℝ, Fin 1 → ℝ), Fin 1 → ℝ; I, S⟯ := g.comp ⟨L, L.contMDiff⟩
  have hgγ : ∀ s : ℝ, |s| ≤ ε / 2 → g =ᶠ[𝓝 s] γ := by
    intro s hs
    filter_upwards [hq1.filter_mono (nhds_le_nhdsSet (Set.mem_Icc.2 (abs_le.1 hs)))] with r hr
    change γ (q r * r) = γ r
    rw [hr, one_mul]
  have hφγ : ∀ z : Fin 1 → ℝ, |z 0| ≤ ε / 2 → φ =ᶠ[𝓝 z] fun y ↦ γ (y 0) := fun z hz ↦
    L.continuous.continuousAt.eventually (hgγ (z 0) hz)
  have hmem : ∀ s : ℝ, |s| ≤ ε / 2 → s ∈ Set.Ioo (-ε) ε := fun s hs ↦ abs_lt.1 (by linarith)
  have hγd : ∀ s : ℝ, |s| ≤ ε / 2 → MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := fun s hs ↦
    (hγs.contMDiffAt (isOpen_Ioo.mem_nhds (hmem s hs))).mdifferentiableAt (by simp)
  refine ⟨ε / 2, by linarith, φ, fun b ↦ ?_, fun f z hz ↦ ?_⟩
  · have h0 : |(0 : Fin 1 → ℝ) 0| ≤ ε / 2 := by
      rw [Pi.zero_apply, abs_zero]
      linarith
    exact (pullback_unitVec (hφγ 0 h0) (hγd _ h0) b).trans (hb b)
  · rw [pullback_unitVec (hφγ z hz) (hγd _ hz)]
    let h : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := f.comp g
    have h1 : (flatConnection (Fin 1 → ℝ)).hessian (f.comp φ) z unitVec unitVec = (flatConnection ℝ).hessian h (z 0) (1 : ℝ) (1 : ℝ) := by
      refine (flatConnection_hessian_apply (f.comp φ) z unitVec unitVec).trans
        (Eq.trans ?_ (flatConnection_hessian_apply h (z 0) (1 : ℝ) (1 : ℝ)).symm)
      have h2 := L.iteratedFDeriv_comp_right (n := ∞) (f := h) h.contMDiff.contDiff z (i := 2) (by simp)
      have h3 : (⇑(f.comp φ) : (Fin 1 → ℝ) → ℝ) = h ∘ L := rfl
      rw [h3, h2, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      refine congrArg (iteratedFDeriv ℝ 2 h (z 0)) (funext fun i ↦ ?_)
      fin_cases i <;> simp [L]
    rw [h1, hgeo.2.2.2 f h (z 0) (hmem _ hz) ((hgγ (z 0) hz).mono fun r hr ↦ congrArg f hr)]
    rfl

end Curve

/-! ### The probe -/

section Probe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- A stopped Brownian test in any universe: for every tangent vector `u` at `x` there are a
filtered probability space, with a right-continuous and complete filtration, and a martingale `X`
for the connection `D`, a geodesic with velocity `u` at `x` composed with a stopped Brownian motion,
that detects the order of bilinear forms on `u`: if `b[X] ≤ c[X]` almost surely, at all times
together, then `b(u, u) ≤ c(u, u)`. -/
theorem probe (D : HessianConnection I S) (x : S) (u : TangentSpace I x) :
    ∃ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → S), IsProbabilityMeasure P ∧
      𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsConnectionMartingale D 𝓕 P X ∧
      ∀ (b c : SmoothBilinearForm I S) (V W : ℝ≥0 → Ω → ℝ), IsManifoldCovariation I 𝓕 P X b V → IsManifoldCovariation I 𝓕 P X c W →
        (∀ᵐ ω ∂P, ∀ t, V t ω ≤ W t ω) → b x u u ≤ c x u u := by
  obtain ⟨δ, hδ, φ, hφ0, hφ⟩ := exists_curve D x u
  obtain ⟨Ω, m, P, 𝓕, Y, T, hP, hrc, h𝓕, hY, hYT, hpath⟩ := exists_stoppedBrownian.{w} hδ
  let Z : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ ↦ Y t ω
  have hZ : IsContinuousLocalMartingale 𝓕 P Z :=
    ⟨Internal.BrownianCalculus.isLocalMartingale_comp_continuousLinearMap hY.toIsLocalMartingale
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ),
      ae_of_all P fun ω ↦ continuous_pi fun _ ↦ (hpath ω).1⟩
  have hZD := (IsContinuousLocalMartingale_isConnectionMartingale_flatConnection h𝓕 hZ).1
  have hZm := hZD.isManifoldSemimartingale
  have hZv : IsVectorContinuousSemimartingale 𝓕 P Z := (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).1 hZm
  have hTc : ∀ i j : Fin 1, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Z t ω i) (fun t ω ↦ Z t ω j) T := fun _ _ ↦
    Internal.BrownianCalculus.isSemimartingaleCovariation_of_isCovariation hY hY hYT
  -- the versions of a bracket along `Z`
  have hver : ∀ (b' : SmoothBilinearForm 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ)) (V : ℝ≥0 → Ω → ℝ),
      IsManifoldCovariation 𝓘(ℝ, Fin 1 → ℝ) 𝓕 P Z b' V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
        finiteVariationIntegral (fun s ω ↦ b' (Z s ω) unitVec unitVec) T t ω := fun b' V ↦ by
    simpa only [Fin.sum_univ_one] using
      Kallenberg.Internal.StochasticGeometry.isManifoldCovariation_iff_indistinguishable h𝓕 hZv (C := fun _ _ ↦ T) hTc b' V
  obtain ⟨-, hpull⟩ := isManifoldCovariation_pullback_iff h𝓕 hZm φ
  refine ⟨Ω, m, P, 𝓕, fun t ω ↦ φ (Z t ω), hP, hrc, h𝓕, ⟨(isManifoldCovariation_pullback_iff h𝓕 hZm φ).1, fun f ↦ ?_⟩, ?_⟩
  · obtain ⟨V, hV, hVM⟩ := hZD.exists_covariation (f.comp φ)
    refine ⟨V, (hpull (D.hessian f) V).1 ?_, hVM⟩
    obtain ⟨b', hb'⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback φ (D.hessian f)
    rw [← show (b' : ∀ z, _) = pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ (D.hessian f) from funext fun z ↦ (hb' z).1]
    obtain ⟨hVa, hVi⟩ := (hver _ V).1 hV
    refine (hver b' V).2 ⟨hVa, ?_⟩
    have hco : (fun (s : ℝ≥0) (ω : Ω) ↦ (flatConnection (Fin 1 → ℝ)).hessian (f.comp φ) (Z s ω) unitVec unitVec) =
        fun s ω ↦ b' (Z s ω) unitVec unitVec := by
      funext s ω
      rw [(hb' (Z s ω)).1]
      exact hφ f (Z s ω) ((hpath ω).2.2.1 s)
    rwa [hco] at hVi
  · intro b c V W hV hW hVW
    obtain ⟨b', hb'⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback φ b
    obtain ⟨c', hc'⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback φ c
    have hV' := (hpull b V).2 hV
    have hW' := (hpull c W).2 hW
    rw [← show (b' : ∀ z, _) = pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ b from funext fun z ↦ (hb' z).1] at hV'
    rw [← show (c' : ∀ z, _) = pullbackBilinearForm 𝓘(ℝ, Fin 1 → ℝ) I φ c from funext fun z ↦ (hc' z).1] at hW'
    -- the coefficients are continuous
    have hcont : ∀ d : SmoothBilinearForm 𝓘(ℝ, Fin 1 → ℝ) (Fin 1 → ℝ), Continuous fun z ↦ d z unitVec unitVec := fun d ↦ by
      have h1 := FrameComponents.two_component (LocalCoordinates.cartesian 1) d 0 0
      have h2 : Continuous fun z ↦ d z ((LocalCoordinates.cartesian 1).coordVector 0 z) ((LocalCoordinates.cartesian 1).coordVector 0 z) :=
        continuousOn_univ.1 h1.continuousOn
      convert h2 using 2 with z
      rw [(cartesian_coordVector_and_coordDeriv 0 z).2.1]
    have hVi : ∀ᵐ ω ∂P, ∀ t, V t ω = finiteVariationIntegral (fun s ω ↦ b' (Z s ω) unitVec unitVec) T t ω := ((hver b' V).1 hV').2
    have hWi : ∀ᵐ ω ∂P, ∀ t, W t ω = finiteVariationIntegral (fun s ω ↦ c' (Z s ω) unitVec unitVec) T t ω := ((hver c' W).1 hW').2
    obtain ⟨ω, ⟨h1, h2⟩, h3⟩ := ((hVi.and hWi).and hVW).exists
    obtain ⟨hYc, hY0, -, hTm, hTcont, hT0, hTpos⟩ := hpath ω
    have hZc : Continuous fun t ↦ Z t ω := continuous_pi fun _ ↦ hYc
    have hZ0 : Z 0 ω = 0 := funext fun _ ↦ hY0
    have key := coeff_le_of_pathIntegral_le hTm hTcont hT0 hTpos ((hcont b').comp hZc) ((hcont c').comp hZc) fun t ↦ by
      have h4 := h3 t
      rw [h1 t, h2 t] at h4
      exact h4
    have key' : b' (Z 0 ω) unitVec unitVec ≤ c' (Z 0 ω) unitVec unitVec := key
    rw [hZ0, (hb' 0).1, (hc' 0).1] at key'
    exact (hφ0 b).symm.le.trans (key'.trans (hφ0 c).le)

end Probe

end BrownianProbe

end Kallenberg.Internal.StochasticGeometry
