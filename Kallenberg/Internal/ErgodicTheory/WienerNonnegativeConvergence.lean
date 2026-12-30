/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.WienerAlmostSureConvergence
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! # Auxiliary results: Wiener's theorem for functions with values in [0, ∞]

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Finite integral case -/

/-- For a nonnegative measurable function with finite integral on the state space, almost surely
along the orbits of a measurable flow preserving the probability measure, the set averages over a
convex averaging sequence converge to the conditional expectation given the jointly invariant
σ-field. -/
private theorem ae_tendsto_inv_volume_mul_setLIntegral_of_lintegral_ne_top
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMeasurableFlow T) (hTQ : ∀ s, MeasurePreserving (T s) Q Q)
    (hB : IsConvexAveragingSequence B) {f : S → ℝ≥0∞} (hf : Measurable f)
    (hfin : ∫⁻ x, f x ∂Q ≠ ∞) :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) atTop
      (𝓝 (Q⁻[f | MeasurableSpace.jointInvariants T] x)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : S → ℝ := fun x ↦ (f x).toReal
  have hg_meas : Measurable g := hf.ennreal_toReal
  have hg_nonneg : 0 ≤ᵐ[Q] g := Eventually.of_forall fun x ↦ ENNReal.toReal_nonneg
  have hg_int : Integrable g Q :=
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  -- Almost surely, `f` is finite along the orbits inside every `B n`.
  have hfin_n : ∀ n : ℕ, ∀ᵐ x ∂Q,
      ∫⁻ s in B n, f (T s x) ∂(volume : Measure E) ≠ ∞ := by
    intro n
    let F : S → E → ℝ≥0∞ := fun x s ↦
      (B n).indicator (fun s ↦ f (T s x)) s
    have hFmeas : Measurable (Function.uncurry F) := by
      have h1 : Measurable fun p : S × E ↦ f (T p.2 p.1) :=
        hf.comp hT.measurable_uncurry
      have h2 : MeasurableSet {p : S × E | p.2 ∈ B n} :=
        measurable_snd (hB.measurableSet n)
      have h3 := h1.indicator h2
      convert h3 using 1
      ext p
      simp [F, Function.uncurry, Set.indicator]
    have hmeas : Measurable fun x : S ↦
        ∫⁻ s in B n, f (T s x) ∂(volume : Measure E) := by
      have hInt : Measurable fun x : S ↦ ∫⁻ s, Function.uncurry F (x, s) ∂(volume : Measure E) :=
        hFmeas.lintegral_prod_right' (ν := (volume : Measure E))
      convert hInt using 1
      funext x
      rw [← lintegral_indicator (hB.measurableSet n)]
      rfl
    have heq : ∫⁻ x, (∫⁻ s in B n, f (T s x) ∂(volume : Measure E)) ∂Q =
        (∫⁻ x, f x ∂Q) * volume (B n) := by
      have hL : ∫⁻ x, (∫⁻ s in B n, f (T s x) ∂(volume : Measure E)) ∂Q =
          ∫⁻ x, ∫⁻ s, F x s ∂(volume : Measure E) ∂Q := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator (hB.measurableSet n)]
      rw [hL, lintegral_lintegral_swap (f := F) (μ := Q)
        (ν := (volume : Measure E)) hFmeas.aemeasurable]
      have hinner : ∀ s : E, ∫⁻ x, F x s ∂Q =
          (B n).indicator (fun _ ↦ ∫⁻ x, f x ∂Q) s := by
        intro s
        by_cases hs : s ∈ B n
        · have hFs : (fun x ↦ F x s) = fun x ↦ f (T s x) := by
            funext x
            simp [F, hs]
          rw [hFs, Set.indicator_of_mem hs]
          rw [← lintegral_map (μ := Q) (f := f) (g := T s) hf (hTQ s).measurable,
            (hTQ s).map_eq]
        · have hFs : (fun x ↦ F x s) = fun _ ↦ (0 : ℝ≥0∞) := by
            funext x
            simp [F, hs]
          rw [hFs, Set.indicator_of_notMem hs]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator (hB.measurableSet n), setLIntegral_const, mul_comm]
    have hlt : ∫⁻ x, (∫⁻ s in B n, f (T s x) ∂(volume : Measure E)) ∂Q < ∞ := by
      rw [heq]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hfin)
        (isConvexAveragingSequence_volume_lt_top hB n)
    exact (ae_lt_top hmeas hlt.ne).mono fun x hx ↦ hx.ne
  have hfin_ae : ∀ᵐ x ∂Q, ∀ n, ∀ᵐ s ∂(volume.restrict (B n)), f (T s x) < ∞ := by
    filter_upwards [ae_all_iff.2 hfin_n] with x hx n
    have hsec_meas : Measurable fun s : E ↦ f (T s x) :=
      hf.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
    exact ae_lt_top hsec_meas (hx n)
  -- Apply the real-valued version on the state space.
  have hWie := ae_integrableOn_and_tendsto_inv_volume_mul_setIntegral_condExp_jointInvariants
    (P := Q) (ξ := id) (T := T) (B := B) measurable_id hT (by simpa using hTQ) hB (by simpa using hg_int)
  have hWie' : ∀ᵐ x ∂Q, (∀ n, IntegrableOn (fun s ↦ g (T s x)) (B n)) ∧
      Tendsto (fun n ↦ (volume.real (B n))⁻¹ * ∫ s in B n, g (T s x)) atTop
        (𝓝 (Q[g | MeasurableSpace.jointInvariants T] x)) := by
    simpa [g] using hWie
  have hcondL := condLExp_ofReal (MeasurableSpace.jointInvariants T) (μ := Q) (f := g) hg_int hg_nonneg
  have hf_ofReal : f =ᵐ[Q] fun x ↦ ENNReal.ofReal (g x) := by
    filter_upwards [ae_lt_top hf hfin] with x hx
    exact (ENNReal.ofReal_toReal hx.ne).symm
  have hcond_f : Q⁻[f | MeasurableSpace.jointInvariants T] =ᵐ[Q]
      fun x ↦ ENNReal.ofReal (Q[g | MeasurableSpace.jointInvariants T] x) := by
    filter_upwards [condLExp_congr_ae (P := Q) (mΩ := MeasurableSpace.jointInvariants T) hf_ofReal, hcondL]
      with x hx hx'
    exact hx.trans hx'
  filter_upwards [hWie', hfin_ae, hcond_f] with x hxWie hxfin hcond
  have hev : ∀ᶠ n in atTop,
      ENNReal.ofReal ((volume.real (B n))⁻¹ * ∫ s in B n, g (T s x)) =
        (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x) := by
    filter_upwards [isConvexAveragingSequence_eventually_volume_real_pos hB] with n hposreal
    have hne : volume (B n) ≠ ∞ := (isConvexAveragingSequence_volume_lt_top hB n).ne
    have hof_real : ENNReal.ofReal (volume.real (B n)) = volume (B n) := by
      simpa [Measure.real] using ENNReal.ofReal_toReal hne
    have hof : ENNReal.ofReal ((volume.real (B n))⁻¹) = (volume (B n))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hposreal, hof_real]
    have h1 : ∫⁻ s in B n, f (T s x) = ENNReal.ofReal (∫ s in B n, g (T s x)) := by
      rw [lintegral_congr_ae ?_]
      · exact (ofReal_integral_eq_lintegral_ofReal (hxWie.1 n)
          (Eventually.of_forall fun s ↦ ENNReal.toReal_nonneg)).symm
      · filter_upwards [hxfin n] with s hs
        exact (ENNReal.ofReal_toReal hs.ne).symm
    rw [h1, ← hof, ← ENNReal.ofReal_mul (inv_nonneg.mpr hposreal.le)]
  have hlim_ofReal : Tendsto
      (fun n ↦ ENNReal.ofReal ((volume.real (B n))⁻¹ * ∫ s in B n, g (T s x)))
      atTop (𝓝 (ENNReal.ofReal (Q[g | MeasurableSpace.jointInvariants T] x))) :=
    ENNReal.tendsto_ofReal hxWie.2
  have hlim_a : Tendsto
      (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) atTop
      (𝓝 (ENNReal.ofReal (Q[g | MeasurableSpace.jointInvariants T] x))) :=
    hlim_ofReal.congr' hev
  rw [hcond]
  exact hlim_a

/-! ### General case, by truncation and localization -/

/-- On the state space with a probability measure preserved by a measurable flow, the Wiener
averages of a nonnegative measurable function over a convex averaging sequence converge almost
surely to the conditional expectation given the jointly invariant σ-field. The limit may be
infinite. -/
theorem ae_tendsto_inv_volume_mul_setLIntegral_condLExp
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMeasurableFlow T) (hTQ : ∀ s, MeasurePreserving (T s) Q Q)
    (hB : IsConvexAveragingSequence B) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) atTop
      (𝓝 (Q⁻[f | MeasurableSpace.jointInvariants T] x)) := by
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  let fbar : S → ℝ≥0∞ := Q⁻[f | MeasurableSpace.jointInvariants T]
  let fk : ℕ → S → ℝ≥0∞ := fun k x ↦ f x ⊓ (k : ℝ≥0∞)
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦ hf.min measurable_const
  have hfk_mono : Monotone fk := fun k l hkl x ↦ inf_le_inf_left _ (Nat.cast_le.2 hkl)
  have hsup_fk : (⨆ k, fk k) = f := by
    funext x
    rw [iSup_apply]
    change ⨆ k : ℕ, f x ⊓ (k : ℝ≥0∞) = f x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  -- Lower bound from bounded truncations.
  have hconv_k : ∀ k, ∀ᵐ x ∂Q,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, fk k (T s x)) atTop
        (𝓝 (Q⁻[fk k | MeasurableSpace.jointInvariants T] x)) := by
    intro k
    refine ae_tendsto_inv_volume_mul_setLIntegral_of_lintegral_ne_top hT hTQ hB (hfk_meas k) ?_
    refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) ?_
    calc ∫⁻ x, fk k x ∂Q ≤ ∫⁻ x, (k : ℝ≥0∞) ∂Q :=
          lintegral_mono fun x ↦ inf_le_right
      _ = (k : ℝ≥0∞) * Q Set.univ := by rw [lintegral_const]
      _ = (k : ℝ≥0∞) := by simp
  have hsup_cond : Q⁻[f | MeasurableSpace.jointInvariants T] =ᵐ[Q]
      fun x ↦ ⨆ k, Q⁻[fk k | MeasurableSpace.jointInvariants T] x := by
    have h := condLExp_iSup_ae_eq (P := Q) (m₁ := MeasurableSpace.jointInvariants T) hJ hfk_meas hfk_mono
    rwa [hsup_fk] at h
  have hconv_all := ae_all_iff.2 hconv_k
  -- Convergence to `∞` where `fbar = ∞`.
  have hconv_top : ∀ᵐ x ∂Q, fbar x = ∞ →
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) atTop (𝓝 ∞) := by
    filter_upwards [hconv_all, hsup_cond] with x hx hsupx htop
    refine ENNReal.tendsto_nhds_top fun r ↦ ?_
    have hlt : (r : ℝ≥0∞) < ⨆ k, Q⁻[fk k | MeasurableSpace.jointInvariants T] x := by
      rw [← hsupx]
      change (r : ℝ≥0∞) < fbar x
      rw [htop]
      exact ENNReal.natCast_lt_top r
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (r : ℝ≥0∞) < Q⁻[fk k | MeasurableSpace.jointInvariants T] x := by
      by_contra h
      have hle : ∀ k : ℕ, Q⁻[fk k | MeasurableSpace.jointInvariants T] x ≤ (r : ℝ≥0∞) :=
        fun k ↦ le_of_not_gt fun hk ↦ h ⟨k, hk⟩
      exact (not_lt_of_ge (iSup_le hle)) hlt
    filter_upwards [(tendsto_order.1 (hx k)).1 (r : ℝ≥0∞) hk] with n hn
    exact lt_of_lt_of_le hn (mul_le_mul' le_rfl (lintegral_mono fun s ↦ inf_le_left))
  -- Localize to the invariant sets where `fbar` is bounded.
  have hconv_on : ∀ k : ℕ, ∀ᵐ x ∂Q, x ∈ {x | fbar x ≤ (k : ℝ≥0∞)} →
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) atTop
        (𝓝 (fbar x)) := by
    intro k
    let I : Set S := {x | fbar x ≤ (k : ℝ≥0∞)}
    have hI_J : MeasurableSet[MeasurableSpace.jointInvariants T] I :=
      (measurable_condLExp (MeasurableSpace.jointInvariants T) Q f) measurableSet_Iic
    have hI_meas : MeasurableSet I := hJ _ hI_J
    have hI_inv : ∀ t, T t ⁻¹' I = I := fun t ↦ (measurableSet_jointInvariants_iff.mp hI_J).2 t
    let f' : S → ℝ≥0∞ := I.indicator f
    have hf'_meas : Measurable f' := hf.indicator hI_meas
    have hf'_fin : ∫⁻ x, f' x ∂Q ≠ ∞ := by
      rw [lintegral_indicator hI_meas, ← setLIntegral_condLExp hJ Q f hI_J]
      refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) ?_
      calc ∫⁻ x in I, Q⁻[f | MeasurableSpace.jointInvariants T] x ∂Q
          ≤ ∫⁻ x in I, (k : ℝ≥0∞) ∂Q :=
            setLIntegral_mono measurable_const fun x hx ↦ hx
        _ = (k : ℝ≥0∞) * Q I := by rw [setLIntegral_const]
        _ ≤ (k : ℝ≥0∞) * 1 := by
            exact mul_le_mul' le_rfl (by
              simpa using measure_mono (μ := Q) (Set.subset_univ I))
        _ = (k : ℝ≥0∞) := by simp
    have hconv' := ae_tendsto_inv_volume_mul_setLIntegral_of_lintegral_ne_top hT hTQ hB hf'_meas hf'_fin
    -- The conditional expectation of the localized function is `fbar` on `I`.
    have hY_J : Measurable[MeasurableSpace.jointInvariants T] (I.indicator fbar) :=
      (measurable_condLExp (MeasurableSpace.jointInvariants T) Q f).indicator hI_J
    have hY_eq : I.indicator fbar =ᵐ[Q] Q⁻[f' | MeasurableSpace.jointInvariants T] := by
      refine ae_eq_condLExp hJ Q f' hY_J fun s hs ↦ ?_
      have hInt : MeasurableSet[MeasurableSpace.jointInvariants T] (s ∩ I) := hs.inter hI_J
      have h1 : ∫⁻ x in s, (I.indicator fbar) x ∂Q =
          ∫⁻ x in s ∩ I, fbar x ∂Q := by
        calc ∫⁻ x in s, (I.indicator fbar) x ∂Q
            = ∫⁻ x, s.indicator (I.indicator fbar) x ∂Q :=
              (lintegral_indicator (hJ _ hs) (I.indicator fbar)).symm
          _ = ∫⁻ x, (s ∩ I).indicator fbar x ∂Q := by
              congr 1
              funext x
              simp [Set.indicator_indicator]
          _ = ∫⁻ x in s ∩ I, fbar x ∂Q := lintegral_indicator (hJ _ hInt) fbar
      have h2 : ∫⁻ x in s, f' x ∂Q = ∫⁻ x in s ∩ I, f x ∂Q := by
        calc ∫⁻ x in s, f' x ∂Q
            = ∫⁻ x, s.indicator f' x ∂Q :=
              (lintegral_indicator (hJ _ hs) f').symm
          _ = ∫⁻ x, (s ∩ I).indicator f x ∂Q := by
              congr 1
              funext x
              simp [f', Set.indicator_indicator]
          _ = ∫⁻ x in s ∩ I, f x ∂Q := lintegral_indicator (hJ _ hInt) f
      rw [h1, h2]
      exact setLIntegral_condLExp hJ Q f hInt
    have hY_on : ∀ᵐ x ∂Q, x ∈ I → Q⁻[f' | MeasurableSpace.jointInvariants T] x = fbar x := by
      filter_upwards [hY_eq] with x hx hxI
      rw [← hx]
      simp [I, hxI]
    have hsame : ∀ x ∈ I, ∀ n,
        (volume (B n))⁻¹ * ∫⁻ s in B n, f' (T s x) =
          (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x) := by
      intro x hxI n
      congr 1
      refine lintegral_congr fun s ↦ ?_
      have hTs : T s x ∈ I := by
        have : x ∈ T s ⁻¹' I := by rw [hI_inv s]; exact hxI
        exact this
      simp [f', hTs]
    filter_upwards [hconv', hY_on] with x hx hxy hxI
    have hfun : (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s x)) =
        fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f' (T s x) :=
      funext fun n ↦ (hsame x hxI n).symm
    rw [hfun, ← hxy hxI]
    exact hx
  filter_upwards [ae_all_iff.2 hconv_on, hconv_top] with x hx hxinf
  by_cases h : Q⁻[f | MeasurableSpace.jointInvariants T] x = ∞
  · rw [h]
    exact hxinf (by simpa [fbar] using h)
  · obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt h
    exact hx k (by simpa [fbar] using hk.le)

/-! ### Pull-back to the sample space -/

/-- [kallenberg2021], Theorem 25.14 (Wiener), almost sure convergence for `f ≥ 0`: let the maps of
a measurable flow `(T_s)`, `s ∈ ℝ^d`, preserve the law of `ξ`, and let `B_0 ⊆ B_1 ⊆ …` be
bounded convex Borel sets whose inner radius tends to infinity. Then
`(λ^d B_n)⁻¹ ∫_{B_n} f(T_s ξ) ds → E(f(ξ) | 𝓘_ξ)` almost surely, for every measurable `f` with
values in `[0, ∞]`. The limit may be infinite. -/
theorem ae_tendsto_inv_volume_mul_setLIntegral_condLExp_jointInvariants
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MeasurableSpace S] {ξ : Ω → S} {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ))
    (hB : IsConvexAveragingSequence B) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s (ξ ω))) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  have hQprob : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hstate := ae_tendsto_inv_volume_mul_setLIntegral_condLExp (Q := P.map ξ) (T := T) (B := B)
    hT hTξ hB hf
  have hcond := condLExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P) hf
  filter_upwards [ae_of_ae_map hξ.aemeasurable hstate, hcond] with ω hω hc
  simp only [Function.comp_apply] at hc
  change Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, f (T s (ξ ω))) atTop
    (𝓝 (P⁻[f ∘ ξ | (MeasurableSpace.jointInvariants T).comap ξ] ω))
  rw [hc]
  exact hω

/-- For a measurable set `A`, the Wiener averages of its indicator along the orbits of a measurable
flow preserving a probability measure converge almost everywhere to the conditional probability
given the jointly invariant σ-field. -/
theorem ae_tendsto_inv_volume_mul_setLIntegral_indicator_condLExp
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMeasurableFlow T) (hTQ : ∀ s, MeasurePreserving (T s) Q Q)
    (hB : IsConvexAveragingSequence B) {A : Set S} (hA : MeasurableSet A) :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, A.indicator 1 (T s x)) atTop
      (𝓝 (Q⁻[A.indicator 1 | MeasurableSpace.jointInvariants T] x)) := by
  have hmeas : Measurable (A.indicator (1 : S → ℝ≥0∞)) :=
    measurable_const.indicator hA
  exact ae_tendsto_inv_volume_mul_setLIntegral_condLExp hT hTQ hB hmeas

/-- If a probability measure is ergodic for a measurable flow, then for every measurable set `A`,
almost surely the Wiener averages of the indicator of `A` along the orbits converge to `Q A`. -/
theorem ae_tendsto_inv_volume_mul_setLIntegral_indicator_eq_measure_of_ergodicFamily
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {d : ℕ} {T : EuclideanSpace ℝ (Fin d) → S → S} {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsMeasurableFlow T) (hErg : ErgodicFamily T Q) (hB : IsConvexAveragingSequence B)
    {A : Set S} (hA : MeasurableSet A) :
    ∀ᵐ x ∂Q, Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, A.indicator 1 (T s x)) atTop
      (𝓝 (Q A)) := by
  let f : S → ℝ≥0∞ := A.indicator 1
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hconv := ae_tendsto_inv_volume_mul_setLIntegral_indicator_condLExp hT
    hErg.measurePreserving hB hA
  have hY : (fun _ ↦ Q A : S → ℝ≥0∞) =ᵐ[Q] Q⁻[f | MeasurableSpace.jointInvariants T] := by
    refine ae_eq_condLExp hJ Q f measurable_const fun I hI ↦ ?_
    have hI_meas : MeasurableSet I := hJ _ hI
    have hI_inv : ∀ t, T t ⁻¹' I = I :=
      (measurableSet_jointInvariants_iff.mp hI).2
    have h1 : ∫⁻ x in I, Q A ∂Q = (Q A) * Q I := by rw [setLIntegral_const]
    have h2 : ∫⁻ x in I, f x ∂Q = Q (A ∩ I) := by
      change ∫⁻ x in I, A.indicator 1 x ∂Q = Q (A ∩ I)
      rw [setLIntegral_indicator (μ := Q) (s := A) (t := I) hA (1 : S → ℝ≥0∞)]
      simp
    rw [h1, h2]
    rcases hErg.measure_eq_zero_or hI_meas hI_inv with hzero | hcompl
    · have hAI : Q (A ∩ I) = 0 :=
        measure_mono_null (Set.inter_subset_right) hzero
      rw [hAI, hzero, mul_zero]
    · have hI_one : Q I = 1 := by
        simpa [hcompl, measure_univ] using
          measure_add_measure_compl (μ := Q) hI_meas
      have hAI : Q (A ∩ I) = Q A := by
        have h := measure_sdiff_null (μ := Q) (s := A) (t := Iᶜ) hcompl
        simpa [Set.sdiff_compl] using h
      rw [hAI, hI_one, mul_one]
  have hcond : Q⁻[f | MeasurableSpace.jointInvariants T] =ᵐ[Q] fun _ ↦ Q A := hY.symm
  filter_upwards [hconv, hcond] with x hx hx'
  rw [hx'] at hx
  exact hx

end Kallenberg.Internal.ErgodicTheory
