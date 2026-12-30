/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.ShiftFields
public import Mathlib.Probability.Martingale.Basic
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Martingale tests after a positive shift

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.ExcessiveFunctionals`.

A bounded continuous martingale under one initial law `m` remains, after a shift by a time `h > 0`
and on the event that the path is in `D` at the time `h`, a martingale under every initial law, if
`m` dominates Lebesgue measure on `D`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.ShiftTests

/-- The integrals of the positive and negative parts of a function with integral `0` are equal. -/
private lemma lintegral_ofReal_eq_of_integral_eq_zero {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} {f : α → ℝ}
    (hf : Integrable f ν) (h : ∫ x, f x ∂ν = 0) : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ∫⁻ x, ENNReal.ofReal (-f x) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, sub_eq_zero] at h
  exact (ENNReal.toReal_eq_toReal_iff' hf.lintegral_lt_top.ne hf.neg.lintegral_lt_top.ne).1 h

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}

/-- An integral over the paths that start in `J` is an integral over the starting points in `J`. -/
private lemma setLIntegral_eval_zero_bind (hQ : IsBrownianFamily Q) (m : Measure (EuclideanSpace ℝ (Fin d)))
    {f : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) {J : Set (EuclideanSpace ℝ (Fin d))}
    (hJ : MeasurableSet J) :
    ∫⁻ ω in (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0) ⁻¹' J, f ω ∂m.bind Q =
      ∫⁻ y in J, ∫⁻ ω, f ω ∂Q y ∂m := by
  have hJ' := Kallenberg.Internal.LocalTime.measurable_continuousPath_eval (E := EuclideanSpace ℝ (Fin d)) 0 hJ
  rw [← lintegral_indicator hJ', Measure.lintegral_bind Q.aemeasurable (hf.indicator hJ').aemeasurable,
    ← lintegral_indicator hJ]
  refine lintegral_congr fun y ↦ ?_
  have h0 := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero y
  by_cases hy : y ∈ J
  · rw [Set.indicator_of_mem hy]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with ω hω
    have h1 : ω ∈ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0) ⁻¹' J := by
      simpa only [Set.mem_preimage, hω] using hy
    exact Set.indicator_of_mem h1 f
  · rw [Set.indicator_of_notMem hy]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with ω hω
    have h1 : ω ∉ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0) ⁻¹' J := by
      simpa only [Set.mem_preimage, hω] using hy
    exact Set.indicator_of_notMem h1 f

/-- The martingale property under `m.bind Q`, on a fixed event `V` of the time `u`, holds under
`Q y` for `m`-almost every `y`. -/
private lemma ae_setLIntegral_increment_eq (hQ : IsBrownianFamily Q) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m]
    {N : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hn : Martingale N (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (m.bind Q)) {u t : ℝ≥0} (hut : u ≤ t)
    {V : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hV : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous u] V) :
    ∀ᵐ y ∂m, ∫⁻ ω in V, ENNReal.ofReal (N t ω - N u ω) ∂Q y = ∫⁻ ω in V, ENNReal.ofReal (-(N t ω - N u ω)) ∂Q y := by
  have := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hle := (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous).le
  have hNm (r : ℝ≥0) : Measurable (N r) := ((hn.stronglyMeasurable r).mono (hle r)).measurable
  have hV' : MeasurableSet V := hle u V hV
  have hf : Measurable fun ω ↦ ENNReal.ofReal (N t ω - N u ω) := ((hNm t).sub (hNm u)).ennreal_ofReal
  have hg : Measurable fun ω ↦ ENNReal.ofReal (-(N t ω - N u ω)) := ((hNm t).sub (hNm u)).neg.ennreal_ofReal
  simp only [← lintegral_indicator hV']
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf.indicator hV').lintegral_kernel (hg.indicator hV').lintegral_kernel
    fun J hJ _ ↦ ?_
  rw [← setLIntegral_eval_zero_bind hQ m (hf.indicator hV') hJ, ← setLIntegral_eval_zero_bind hQ m (hg.indicator hV') hJ,
    setLIntegral_indicator hV', setLIntegral_indicator hV']
  have hW : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous u]
      (V ∩ (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 0) ⁻¹' J) :=
    MeasurableSet.inter hV ((Filtration.pathRightCont Continuous).mono zero_le _ (Kallenberg.Internal.LocalTime.adapted_pathRightCont 0 hJ))
  refine lintegral_ofReal_eq_of_integral_eq_zero ((hn.integrable t).sub (hn.integrable u)).integrableOn ?_
  rw [integral_sub (hn.integrable t).integrableOn (hn.integrable u).integrableOn, hn.setIntegral_eq hut hW, sub_self]

/-- An equality of integrals under `Q y`, for `m`-almost every `y` and on each event of the time
`u`, gives after the shift by `h`, on the paths that are in `D` at the time `h`, an equality of
integrals on the events of the time `s + h`, for `s < u`. -/
private lemma setLIntegral_shift_eq (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m] (hm' : volume.restrict D ≪ m)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h) {s u : ℝ≥0} (hsu : s < u)
    {f g : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hfin : ∫⁻ ω in {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 h ∈ D}, f (ω.shift h) ∂μ.bind Q ≠ ∞)
    (hV : ∀ V, MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous u] V →
      ∀ᵐ y ∂m, ∫⁻ ω in V, f ω ∂Q y = ∫⁻ ω in V, g ω ∂Q y)
    {A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hA : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous (s + h)] A) :
    ∫⁻ ω in A, f (ω.shift h) ∂(μ.bind Q).restrict {ω | ω.1 h ∈ D} =
      ∫⁻ ω in A, g (ω.shift h) ∂(μ.bind Q).restrict {ω | ω.1 h ∈ D} := by
  set 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous with h𝓕
  set G : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 h ∈ D} with hG
  have hGh : MeasurableSet[𝓕 h] G := Kallenberg.Internal.LocalTime.adapted_pathRightCont h hD.measurableSet
  have hθ : Measurable (ContinuousPath.shift h : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  let C : Set (Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
    {E | ∃ B V, MeasurableSet[𝓕 h] B ∧ MeasurableSet[𝓕 u] V ∧ E = B ∩ ContinuousPath.shift h ⁻¹' V}
  have hCm : ∀ E ∈ C, MeasurableSet E := by
    rintro E ⟨B, V, hB, hVm, rfl⟩
    exact (𝓕.le h B hB).inter (hθ (𝓕.le u V hVm))
  have hCpi : IsPiSystem C := by
    rintro _ ⟨B, V, hB, hVm, rfl⟩ _ ⟨B', V', hB', hVm', rfl⟩ -
    refine ⟨B ∩ B', V ∩ V', MeasurableSet.inter hB hB', MeasurableSet.inter hVm hVm', ?_⟩
    rw [Set.preimage_inter, Set.inter_inter_inter_comm]
  have hCuniv : Set.univ ∈ C := ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩
  have hsup : 𝓕 h ⊔ MeasurableSpace.comap (ContinuousPath.shift h) (𝓕 u) ≤ MeasurableSpace.generateFrom C := by
    refine sup_le (fun B hB ↦ ?_) ?_
    · exact MeasurableSpace.measurableSet_generateFrom ⟨B, Set.univ, hB, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨V, hVm, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, V, MeasurableSet.univ, hVm, by simp⟩
  have hA' : MeasurableSet[MeasurableSpace.generateFrom C] A := hsup _ (ShiftFields.pathRightCont_add_le_sup_comap_shift hsu _ hA)
  have hgen : MeasurableSpace.generateFrom C ≤ (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
    MeasurableSpace.generateFrom_le hCm
  let κ (k : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    ((μ.bind Q).restrict G).withDensity fun ω ↦ k (ω.shift h)
  have hfinite : IsFiniteMeasure (κ f) := isFiniteMeasure_withDensity hfin
  have hC : ∀ E ∈ C, κ f E = κ g E := by
    rintro E ⟨B, V, hB, hVm, rfl⟩
    have hVm' : MeasurableSet V := 𝓕.le u V hVm
    obtain ⟨ρ, hρ, hρQ⟩ := ShiftFields.exists_absolutelyContinuous_shift_restrict_eq_bind hQ hD hm' μ hh (B := B ∩ G) (MeasurableSet.inter hB hGh) fun ω hω ↦ hω.2
    have key {k : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞} (hk : Measurable k) :
        κ k (B ∩ ContinuousPath.shift h ⁻¹' V) = ∫⁻ y, ∫⁻ ω in V, k ω ∂Q y ∂ρ := by
      have hE : MeasurableSet (B ∩ ContinuousPath.shift h ⁻¹' V) := (𝓕.le h B hB).inter (hθ hVm')
      have hset : B ∩ ContinuousPath.shift h ⁻¹' V ∩ G = ContinuousPath.shift h ⁻¹' V ∩ (B ∩ G) := by
        ext ω
        simp only [Set.mem_inter_iff]
        tauto
      calc κ k (B ∩ ContinuousPath.shift h ⁻¹' V)
          = ∫⁻ ω in ContinuousPath.shift h ⁻¹' V, k (ω.shift h) ∂(μ.bind Q).restrict (B ∩ G) := by
            rw [withDensity_apply _ hE, Measure.restrict_restrict hE, hset, ← Measure.restrict_restrict (hθ hVm')]
        _ = ∫⁻ ω in V, k ω ∂((μ.bind Q).restrict (B ∩ G)).map (ContinuousPath.shift h) :=
            (setLIntegral_map hVm' hk hθ).symm
        _ = ∫⁻ y, ∫⁻ ω in V, k ω ∂Q y ∂ρ := by
            rw [hρQ, ← lintegral_indicator hVm', Measure.lintegral_bind Q.aemeasurable (hk.indicator hVm').aemeasurable]
            simp only [lintegral_indicator hVm']
    rw [key hf, key hg]
    exact lintegral_congr_ae (hρ.ae_le (hV V hVm))
  have h1 := ext_on_measurableSpace_of_generate_finite _ C hC hgen rfl hCpi (hC _ hCuniv) hA'
  have hAm : MeasurableSet A := 𝓕.le _ A hA
  rwa [withDensity_apply _ hAm, withDensity_apply _ hAm] at h1

/-- Let `Q` be the family of the laws of Brownian motion, `D` an open set and `m` an initial law
that dominates Lebesgue measure on `D`. If `N` is a bounded continuous martingale under the initial
law `m`, then for every initial law `μ` and every `h > 0` the shifted process `t ↦ N t ∘ θ_h`,
multiplied by the indicator of the event that the path is in `D` at the time `h`, is a martingale
for the shifted filtration `t ↦ 𝓕 (t + h)`. -/
theorem martingale_shift_indicator {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hQ : IsBrownianFamily Q)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {m : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure m]
    (hm' : volume.restrict D ≪ m) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] {h : ℝ≥0} (hh : 0 < h)
    {N : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hn : Martingale N (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (m.bind Q))
    (hc : ∀ᵐ ω ∂m.bind Q, Continuous fun t ↦ N t ω) (hb : ∃ C : ℝ, ∀ᵐ ω ∂m.bind Q, ∀ t, |N t ω| ≤ C) :
    Martingale (fun t ↦ {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 h ∈ D}.indicator (fun ω ↦ N t (ω.shift h)))
      (((Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous).reindex (fun t ↦ t + h) (monotone_id.add_const h)))
      (μ.bind Q) := by
  have := (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  obtain ⟨C, hC⟩ := hb
  set 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous with h𝓕
  set G : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 h ∈ D} with hG
  have hGh : MeasurableSet[𝓕 h] G := Kallenberg.Internal.LocalTime.adapted_pathRightCont h hD.measurableSet
  have hGm : MeasurableSet G := 𝓕.le h G hGh
  have hθ : Measurable (ContinuousPath.shift h : ContinuousPath (EuclideanSpace ℝ (Fin d)) → _) :=
    Kallenberg.Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hNm (r : ℝ≥0) : Measurable (N r) := ((hn.stronglyMeasurable r).mono (𝓕.le r)).measurable
  have hNθ (r : ℝ≥0) : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ N r (ω.shift h) := (hNm r).comp hθ
  -- the null sets of `m.bind Q` are transferred to the shifted paths on `G`
  have htrans {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Prop} (hp : ∀ᵐ ω ∂m.bind Q, p ω) :
      ∀ᵐ ω ∂(μ.bind Q).restrict G, p (ω.shift h) := by
    obtain ⟨ρ, hρ, hρQ⟩ := ShiftFields.exists_absolutelyContinuous_shift_restrict_eq_bind hQ hD hm' μ hh (B := G) hGh fun ω hω ↦ hω
    refine ae_of_ae_map hθ.aemeasurable ?_
    rw [hρQ]
    exact (Measure.AbsolutelyContinuous.comp_right hρ Q).ae_le hp
  have hbθ := htrans hC
  have hcθ := htrans hc
  have hint (r : ℝ≥0) : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ N r (ω.shift h)) ((μ.bind Q).restrict G) :=
    Integrable.of_bound (hNθ r).aestronglyMeasurable C (hbθ.mono fun ω hω ↦ hω r)
  have hadapted : StronglyAdapted (𝓕.reindex (fun t ↦ t + h) (monotone_id.add_const h))
      (fun t ↦ G.indicator (fun ω ↦ N t (ω.shift h))) := fun t ↦
    ((hn.stronglyMeasurable t).comp_measurable (ShiftFields.measurable_shift_pathRightCont h t)).indicator (𝓕.mono le_add_self _ hGh)
  -- the increments after a time `u > s`
  have hinc {s u t : ℝ≥0} (hsu : s < u) (hut : u ≤ t) {A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
      (hA : MeasurableSet[𝓕 (s + h)] A) :
      ∫ ω in A, N u (ω.shift h) ∂(μ.bind Q).restrict G = ∫ ω in A, N t (ω.shift h) ∂(μ.bind Q).restrict G := by
    have hI := (hint t).sub (hint u)
    have h1 := setLIntegral_shift_eq hQ hD hm' μ hh hsu (f := fun ω ↦ ENNReal.ofReal (N t ω - N u ω))
      (g := fun ω ↦ ENNReal.ofReal (-(N t ω - N u ω))) ((hNm t).sub (hNm u)).ennreal_ofReal
      ((hNm t).sub (hNm u)).neg.ennreal_ofReal hI.lintegral_lt_top.ne (fun V hV ↦ ae_setLIntegral_increment_eq hQ hn hut hV) hA
    have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI.integrableOn (s := A))
    simp only [Pi.sub_apply] at h2
    rw [h1, sub_self, integral_sub (hint t).integrableOn (hint u).integrableOn, sub_eq_zero] at h2
    exact h2.symm
  have hset {s t : ℝ≥0} (hst : s ≤ t) {A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet[𝓕 (s + h)] A) :
      ∫ ω in A, N s (ω.shift h) ∂(μ.bind Q).restrict G = ∫ ω in A, N t (ω.shift h) ∂(μ.bind Q).restrict G := by
    rcases hst.eq_or_lt with rfl | hst
    · rfl
    have : (𝓝[>] s).NeBot := nhdsGT_neBot_of_exists_gt ⟨t, hst⟩
    have hlim : Tendsto (fun u ↦ ∫ ω in A, N u (ω.shift h) ∂(μ.bind Q).restrict G) (𝓝[>] s)
        (𝓝 (∫ ω in A, N s (ω.shift h) ∂(μ.bind Q).restrict G)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) (Eventually.of_forall fun u ↦ (hNθ u).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ ae_restrict_of_ae (hbθ.mono fun ω hω ↦ hω u)) (integrable_const C) ?_
      exact ae_restrict_of_ae (hcθ.mono fun ω hω ↦ (hω.tendsto s).mono_left nhdsWithin_le_nhds)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioc_mem_nhdsGT hst] with u hu
    exact (hinc hu.1 hu.2 hA).symm
  have hintG (r : ℝ≥0) : Integrable (G.indicator fun ω ↦ N r (ω.shift h)) (μ.bind Q) := (integrable_indicator_iff hGm).2 (hint r)
  refine ⟨hadapted, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le (s + h)) (hintG t) (fun _ _ _ ↦ (hintG s).integrableOn) (fun A hA _ ↦ ?_)
    (hadapted s).aestronglyMeasurable).symm
  have hAm : MeasurableSet A := 𝓕.le _ A hA
  have h1 := hset hst hA
  rw [Measure.restrict_restrict hAm] at h1
  rwa [setIntegral_indicator hGm, setIntegral_indicator hGm]

end Kallenberg.Internal.PotentialTheory.ShiftTests
