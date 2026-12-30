/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Auxiliary results: the density at optional times; stopped martingales for the two measures

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Auxiliary facts on optional times and integrability -/

private lemma measurableSet_inter_le_ambientSpace {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) (T : ℝ≥0) :
    MeasurableSet[hτ.ambientSpace] (A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}) := by
  refine ⟨hA.1.inter ((𝓕.le T) _ (hτ.measurableSet_le T)), fun t => ?_⟩
  by_cases h : t ≤ T
  · have hset : (A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        A ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hAω, _⟩, hτt⟩
        exact ⟨hAω, hτt⟩
      · rintro ⟨hAω, hτt⟩
        exact ⟨⟨hAω, hτt.trans (WithTop.coe_le_coe.2 h)⟩, hτt⟩
    rw [hset]
    exact hA.2 t
  · have hle : T ≤ t := le_of_not_ge h
    have hset : (A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}) ∩ {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
        A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h'
        exact h'.1
      · rintro ⟨hAω, hτT⟩
        exact ⟨⟨hAω, hτT⟩, hτT.trans (WithTop.coe_le_coe.2 hle)⟩
    rw [hset]
    exact (𝓕.mono hle) _ (hA.2 T)

private lemma uniformIntegrable_indicator {Ω β ι : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup β]
    {μ : Measure Ω} {f : ι → Ω → β} {p : ℝ≥0∞} {s : Set Ω} (hs : NullMeasurableSet s μ)
    (h : UniformIntegrable f p μ) :
    UniformIntegrable (fun i => s.indicator (f i)) p μ := by
  refine ⟨h.1.indicator hs, ?_⟩
  obtain ⟨C, hC⟩ := h.2
  exact ⟨C, fun i => (eLpNorm_indicator_le (f i) hs).trans (hC i)⟩

section DensityAtStoppingTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Lemma 19.18 (iv), on the bounded set `{τ ≤ T}`. -/
private lemma bounded_measure_eq_lintegral_stoppedValue (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (T : ℝ≥0) :
    Q (A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}) =
      ∫⁻ ω in A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
  classical
  let S : Set Ω := A ∩ {ω | τ ω ≤ (T : WithTop ℝ≥0)}
  have hS_amb : MeasurableSet[hτ.ambientSpace] S := measurableSet_inter_le_ambientSpace hτ hA T
  have hS_le : hτ.ambientSpace ≤ m := fun _ h => h.1
  have hS_meas : MeasurableSet S := hS_le S hS_amb
  have hτweak : IsWeaklyOptional 𝓕 τ := fun t _ => hτ.measurableSet_lt t
  obtain ⟨ρ, hρ_stop, hρ_count, hρ_spec⟩ :=
    Kallenberg.exists_isStoppingTime_antitone (𝓕 := 𝓕) (τ := τ) hτweak
  let η : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (ρ n ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0)
  have hη_stop (n : ℕ) : IsStoppingTime 𝓕 (η n) := (hρ_stop n).min_const (T + 1)
  have hη_count (n : ℕ) : (Set.range (η n)).Countable := by
    refine ((hρ_count n).image fun x : WithTop ℝ≥0 => min x ((T + 1 : ℝ≥0) : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨ρ n ω, ⟨ω, rfl⟩, rfl⟩
  have hη_le (n : ℕ) (ω : Ω) : η n ω ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    min_le_right (ρ n ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0)
  have hρ_ge (n : ℕ) (ω : Ω) : τ ω ≤ ρ n ω := by
    exact le_of_tendsto (hρ_spec ω).2
      (Eventually.mono (eventually_ge_atTop n) fun m hm => (hρ_spec ω).1 hm)
  have hS_sub (n : ℕ) : S ⊆ {ω | τ ω ≤ η n ω} := by
    intro ω hω
    have hτT : τ ω ≤ (T : WithTop ℝ≥0) := hω.2
    exact le_min (hρ_ge n ω) (hτT.trans (WithTop.coe_le_coe.2 (by simp : T ≤ T + 1)))
  have hdiscretize (n : ℕ) :
      Q S = ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P := by
    let R : Set ℝ≥0 := {r | ∃ ω, η n ω = (r : WithTop ℝ≥0)}
    have hR_eq : R = (fun r : ℝ≥0 => (r : WithTop ℝ≥0)) ⁻¹' Set.range (η n) := by
      ext r
      simp only [R, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_range]
    have hR_count : R.Countable := by
      rw [hR_eq]
      exact (hη_count n).preimage WithTop.coe_injective
    have : Countable R := hR_count.to_subtype
    let S_r : R → Set Ω := fun r => S ∩ {ω | η n ω = (r.1 : WithTop ℝ≥0)}
    have hSr_union : S = ⋃ r : R, S_r r := by
      ext ω
      constructor
      · intro hω
        have hne : η n ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T + 1)) (hη_le n ω)
        let r : ℝ≥0 := (η n ω).untop hne
        have hr_eq : (r : WithTop ℝ≥0) = η n ω := WithTop.coe_untop (η n ω) hne
        have hr_mem : r ∈ R := ⟨ω, hr_eq.symm⟩
        refine Set.mem_iUnion.2 ⟨⟨r, hr_mem⟩, hω, ?_⟩
        exact hr_eq.symm
      · intro hω
        obtain ⟨r, hrS, _⟩ := Set.mem_iUnion.1 hω
        exact hrS
    have hSr_disj : Pairwise (Function.onFun Disjoint S_r) := by
      intro r r' hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω hω hω'
      apply hne
      apply Subtype.ext
      apply WithTop.coe_injective
      exact hω.2.symm.trans hω'.2
    have hSr_meas (r : R) : MeasurableSet[𝓕 r.1] (S_r r) := by
      have h_eq : S_r r = (S ∩ {ω | τ ω ≤ (r.1 : WithTop ℝ≥0)}) ∩ {ω | η n ω = (r.1 : WithTop ℝ≥0)} := by
        ext ω
        constructor
        · rintro ⟨hSω, hηω⟩
          refine ⟨⟨hSω, ?_⟩, hηω⟩
          have hτle : τ ω ≤ η n ω := hS_sub n hSω
          rw [hηω] at hτle
          exact hτle
        · rintro ⟨⟨hSω, _⟩, hηω⟩
          exact ⟨hSω, hηω⟩
      rw [h_eq]
      exact (hS_amb.2 r.1).inter
        ((hη_stop n).measurableSet_eq_of_countable_range (hη_count n) r.1)
    have hSr_meas_m (r : R) : MeasurableSet (S_r r) := (𝓕.le r.1) _ (hSr_meas r)
    have hQsum : Q S = ∑' r : R, Q (S_r r) := by
      rw [hSr_union]
      exact measure_iUnion hSr_disj hSr_meas_m
    have hPsum : ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P =
        ∑' r : R, ∫⁻ ω in S_r r, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P := by
      rw [hSr_union]
      exact lintegral_iUnion hSr_meas_m hSr_disj _
    have hterm (r : R) :
        Q (S_r r) = ∫⁻ ω in S_r r, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P := by
      calc
        Q (S_r r) = ∫⁻ ω in S_r r, ENNReal.ofReal (Z r.1 ω) ∂P :=
          hZ.measure_eq r.1 (S_r r) (hSr_meas r)
        _ = ∫⁻ ω in S_r r, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P := by
          refine setLIntegral_congr_fun (hSr_meas_m r) ?_
          intro ω hω
          have hval : stoppedValue Z (η n) ω = Z r.1 ω := by
            change Z ((η n ω).untopA) ω = Z r.1 ω
            rw [hω.2]
            simp only [WithTop.untopA, WithTop.untopD_coe]
          dsimp only
          rw [hval]
    calc
      Q S = ∑' r : R, Q (S_r r) := hQsum
      _ = ∑' r : R, ∫⁻ ω in S_r r, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P :=
        tsum_congr hterm
      _ = ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P := hPsum.symm
  let f : ℕ → Ω → ℝ := fun n => stoppedValue Z (η n)
  let F : ℕ → Ω → ℝ := fun n => S.indicator (f n)
  let G : Ω → ℝ := S.indicator (stoppedValue Z τ)
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards [hrc] with ω hω
    by_cases hSω : ω ∈ S
    · have hτT : τ ω ≤ (T : WithTop ℝ≥0) := hSω.2
      have hτfin : τ ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T)) hτT
      have hη_tend : Tendsto (fun n => η n ω) atTop (𝓝 (τ ω)) := by
        have hmin := (hρ_spec ω).2.min
          (tendsto_const_nhds (x := ((T + 1 : ℝ≥0) : WithTop ℝ≥0)))
        have hmin_eq : min (τ ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0) = τ ω :=
          min_eq_left (hτT.trans (WithTop.coe_le_coe.2 (by simp : T ≤ T + 1)))
        have hmin_t : Tendsto (fun n => min (ρ n ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0)) atTop
            (𝓝 (min (τ ω) ((T + 1 : ℝ≥0) : WithTop ℝ≥0))) := hmin
        rw [hmin_eq] at hmin_t
        simpa [η] using hmin_t
      have hη_ge : ∀ n : ℕ, τ ω ≤ η n ω := fun n => hS_sub n hSω
      have hun : Tendsto (fun n => (η n ω).untopA) atTop (𝓝 ((τ ω).untopA)) :=
        (WithTop.tendsto_untopA hτfin).comp hη_tend
      have hηne (n : ℕ) : η n ω ≠ ⊤ :=
        ne_top_of_le_ne_top (WithTop.coe_ne_top (a := T + 1)) (hη_le n ω)
      have hge : ∀ n : ℕ, (τ ω).untopA ≤ (η n ω).untopA :=
        fun n => WithTop.untopA_mono (hηne n) (hη_ge n) -- check order
      have hun_within : Tendsto (fun n => (η n ω).untopA) atTop
          (𝓝[Set.Ici ((τ ω).untopA)] ((τ ω).untopA)) :=
        tendsto_nhdsWithin_iff.2 ⟨hun, Eventually.of_forall hge⟩
      have hcont : ContinuousWithinAt (fun t => Z t ω) (Set.Ici ((τ ω).untopA)) ((τ ω).untopA) :=
        continuousWithinAt_Ioi_iff_Ici.1 (hω ((τ ω).untopA))
      have hZtend : Tendsto (fun n => Z ((η n ω).untopA) ω) atTop (𝓝 (Z ((τ ω).untopA) ω)) :=
        hcont.tendsto.comp hun_within
      simpa [F, G, f, stoppedValue, Set.indicator_of_mem hSω] using hZtend
    · simp [F, G, f, Set.indicator_of_notMem hSω]
  have hmart : Martingale Z 𝓕 P := martingale_of_isLocalDensity hZ
  have hcond (n : ℕ) : f n =ᵐ[P] P[Z (T + 1) | (hη_stop n).measurableSpace] :=
    MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      hmart (hη_stop n) (hη_le n) (hη_count n)
  have hUI_cond : UniformIntegrable (fun n => P[Z (T + 1) | (hη_stop n).measurableSpace]) 1 P :=
    (hmart.integrable (T + 1)).uniformIntegrable_condExp (fun n => (hη_stop n).measurableSpace_le)
  have hUI_f : UniformIntegrable f 1 P :=
    (uniformIntegrable_congr_ae (f := fun n => P[Z (T + 1) | (hη_stop n).measurableSpace])
      (g := f) (fun n => (hcond n).symm)).1 hUI_cond
  have hUI_F : UniformIntegrable F 1 P := uniformIntegrable_indicator hS_meas.nullMeasurableSet hUI_f
  have hFG_mem : MemLp G 1 P := hUI_F.memLp_of_ae_tendsto hconv
  have hL1 : Tendsto (fun n => eLpNorm (F n - G) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n => hUI_F.aestronglyMeasurable n) hFG_mem hUI_F.1 hconv
  have hF_int (n : ℕ) : Integrable (F n) P := memLp_one_iff_integrable.mp (hUI_F.memLp n)
  have hG_int : Integrable G P := memLp_one_iff_integrable.mp hFG_mem
  have hInt_tend : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, G ω ∂P)) :=
    tendsto_integral_of_L1' G (Eventually.of_forall hF_int) hL1
  have hF_nonneg (n : ℕ) : 0 ≤ᵐ[P] F n := by
    have hf_nn : 0 ≤ᵐ[P] f n := by
      filter_upwards [hcond n, condExp_nonneg (hZ.nonneg (T + 1))] with ω hω hc
      rw [hω]
      exact hc
    filter_upwards [hf_nn] with ω hω
    by_cases hSω : ω ∈ S
    · simpa [F, Set.indicator_of_mem hSω] using hω
    · simp [F, Set.indicator_of_notMem hSω]
  have hAllF_nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ F n ω := by
    rw [ae_all_iff]
    exact hF_nonneg
  have hG_nonneg : 0 ≤ᵐ[P] G := by
    filter_upwards [hAllF_nonneg, hconv] with ω hω hlim
    exact ge_of_tendsto hlim (Eventually.of_forall hω)
  have hLin_n (n : ℕ) :
      ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P =
        ENNReal.ofReal (∫ ω, F n ω ∂P) := by
    rw [← lintegral_indicator hS_meas (fun ω => ENNReal.ofReal (stoppedValue Z (η n) ω))]
    rw [show S.indicator (fun ω => ENNReal.ofReal (stoppedValue Z (η n) ω)) =
        fun ω => ENNReal.ofReal (F n ω) by
      funext ω
      by_cases h : ω ∈ S <;> simp [F, f, h]]
    exact (ofReal_integral_eq_lintegral_ofReal (hF_int n) (hF_nonneg n)).symm
  have hLin_G :
      ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z τ ω) ∂P =
        ENNReal.ofReal (∫ ω, G ω ∂P) := by
    rw [← lintegral_indicator hS_meas (fun ω => ENNReal.ofReal (stoppedValue Z τ ω))]
    rw [show S.indicator (fun ω => ENNReal.ofReal (stoppedValue Z τ ω)) =
        fun ω => ENNReal.ofReal (G ω) by
      funext ω
      by_cases h : ω ∈ S <;> simp [G, h]]
    exact (ofReal_integral_eq_lintegral_ofReal hG_int hG_nonneg).symm
  have hTend_ofReal : Tendsto (fun n => ENNReal.ofReal (∫ ω, F n ω ∂P)) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, G ω ∂P))) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp hInt_tend
  have hTend_lin : Tendsto (fun n => ∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z (η n) ω) ∂P)
      atTop (𝓝 (∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z τ ω) ∂P)) := by
    simp_rw [hLin_n]
    rwa [hLin_G]
  have hTend_const : Tendsto (fun _ : ℕ => Q S) atTop
      (𝓝 (∫⁻ ω in S, ENNReal.ofReal (stoppedValue Z τ ω) ∂P)) :=
    hTend_lin.congr' (Eventually.of_forall fun n => (hdiscretize n).symm)
  have hTend_const' : Tendsto (fun _ : ℕ => Q S) atTop (𝓝 (Q S)) := tendsto_const_nhds
  exact tendsto_nhds_unique hTend_const' hTend_const

end DensityAtStoppingTime

/-! ### Main results -/

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Lemma 19.18 (iv): if the paths of `Z` are right-continuous, almost surely for
`P`, then `Q = Z_τ · P` on `𝓕_τ ∩ {τ < ∞}` for every optional time `τ`. The σ-field `𝓕_τ` is that of
the book, and only finite values of `τ` are used. No condition on the filtration is needed. -/
theorem measure_inter_lt_top_eq_lintegral_stoppedValue (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) :
    Q (A ∩ {ω | τ ω < ⊤}) = ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
  let S : ℕ → Set Ω := fun n => A ∩ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hS_mono : Monotone S := by
    intro m n hmn
    refine Set.inter_subset_inter_right A ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (WithTop.coe_le_coe.2 (by exact_mod_cast hmn))
  have hUnion : (⋃ n : ℕ, S n) = A ∩ {ω | τ ω < ⊤} := by
    ext ω
    simp only [S, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hAω, hτn⟩
      exact ⟨hAω, lt_of_le_of_lt hτn (WithTop.coe_lt_top (n : ℝ≥0))⟩
    · rintro ⟨hAω, hτfin⟩
      obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, τ ω = r := by
        cases h' : τ ω with
        | top => exact absurd (h' ▸ hτfin) (lt_irrefl _)
        | coe r => exact ⟨r, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge r
      refine ⟨n, hAω, ?_⟩
      rw [hr]
      exact WithTop.coe_le_coe.2 hn
  have hMeasure : Q (A ∩ {ω | τ ω < ⊤}) = ⨆ n : ℕ, Q (S n) := by
    rw [← hUnion]
    exact hS_mono.measure_iUnion
  have hLint : ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, ENNReal.ofReal (stoppedValue Z τ ω) ∂P =
      ⨆ n : ℕ, ∫⁻ ω in S n, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
    rw [← hUnion]
    exact setLIntegral_iUnion_of_directed
      (fun ω => ENNReal.ofReal (stoppedValue Z τ ω)) hS_mono.directed_le
  calc
    Q (A ∩ {ω | τ ω < ⊤}) = ⨆ n : ℕ, Q (S n) := hMeasure
    _ = ⨆ n : ℕ, ∫⁻ ω in S n, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
      refine iSup_congr fun n => ?_
      exact bounded_measure_eq_lintegral_stoppedValue hZ hrc hτ hA (n : ℝ≥0)
    _ = ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := hLint.symm

/-! ### Stops at bounded optional times -/

private lemma min_le_iff_le_of_lt {u r : ℝ≥0} (hru : r < u) (x : WithTop ℝ≥0) :
    min x (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) ↔ x ≤ (r : WithTop ℝ≥0) := by
  constructor
  · intro h
    by_cases hx : x ≤ (u : WithTop ℝ≥0)
    · rwa [min_eq_left hx] at h
    · have hu : (u : WithTop ℝ≥0) ≤ x := le_of_not_ge hx
      rw [min_eq_right hu] at h
      exact absurd h (not_le.2 (WithTop.coe_lt_coe.2 hru))
  · intro h
    exact (min_le_left _ _).trans h

private lemma measurable_stoppedValue_ambientSpace_of_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted 𝓕 Y)
    (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) :
    Measurable[hσ.ambientSpace] (stoppedValue Y σ) := by
  have hprog : IsStronglyProgressive 𝓕 Y :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      (fun t => (hY t).stronglyMeasurable) hYrc
  have hmeas : Measurable[hσ.measurableSpace] (stoppedValue Y σ) := measurable_stoppedValue hprog hσ
  have hle : hσ.measurableSpace ≤ hσ.ambientSpace := by
    rw [Kallenberg.measurableSpace_eq_ambientSpace_inf]
    exact inf_le_left
  exact Measurable.mono hmeas hle le_rfl

private lemma measurableSet_inter_gt_ambientSpace_min {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {A : Set Ω} {s : ℝ≥0} (hA : MeasurableSet[𝓕 s] A) {u : ℝ≥0} (hsu : s ≤ u) :
    MeasurableSet[(hτ.min_const u).ambientSpace] (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) := by
  have hgt_eq : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hgt_mem : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < τ ω} := by
    rw [hgt_eq]
    exact (hτ.measurableSet_le s).compl
  have hA_mem : MeasurableSet (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) :=
    ((𝓕.le s) A hA).inter ((𝓕.le s) _ hgt_mem)
  refine ⟨hA_mem, fun r => ?_⟩
  by_cases hrs : r < s
  · have hru : r < u := hrs.trans_le hsu
    have h_empty : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ {ω | min (τ ω) (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      have h2' : τ ω ≤ (r : WithTop ℝ≥0) := (min_le_iff_le_of_lt hru (τ ω)).1 hω.2
      exact not_lt_of_ge (h2'.trans (WithTop.coe_le_coe.2 hrs.le)) hω.1.2
    rw [h_empty]
    exact @MeasurableSet.empty Ω (𝓕 r)
  · have hsr : s ≤ r := le_of_not_gt hrs
    by_cases hru : r < u
    · have h_eq : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
          {ω | min (τ ω) (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
          (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩ {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact and_congr_right fun _ => min_le_iff_le_of_lt hru (τ ω)
      rw [h_eq]
      have hA_r : MeasurableSet[𝓕 r] A := (𝓕.mono hsr) A hA
      have hgt_r : MeasurableSet[𝓕 r] {ω | (s : WithTop ℝ≥0) < τ ω} := by
        rw [hgt_eq]
        exact ((𝓕.mono hsr) _ (hτ.measurableSet_le s)).compl
      exact (hA_r.inter hgt_r).inter (hτ.measurableSet_le r)
    · have hur : u ≤ r := le_of_not_gt hru
      have h_eq : (A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}) ∩
          {ω | min (τ ω) (u : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
          A ∩ {ω | (s : WithTop ℝ≥0) < τ ω} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact h.1
        · intro h
          refine ⟨h, ?_⟩
          exact (min_le_right _ _).trans (WithTop.coe_le_coe.2 hur)
      rw [h_eq]
      have hsr' : s ≤ r := hsu.trans hur
      have hgt_r' : MeasurableSet[𝓕 r] {ω | (s : WithTop ℝ≥0) < τ ω} := by
        rw [hgt_eq]
        exact ((𝓕.mono hsr') _ (hτ.measurableSet_le s)).compl
      exact ((𝓕.mono hsr') A hA).inter hgt_r'

private lemma ae_nonneg_stoppedValue_of_le_const {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {N : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (N : WithTop ℝ≥0)) :
    0 ≤ᵐ[P] stoppedValue Z σ := by
  have hσweak : IsWeaklyOptional 𝓕 σ := fun t _ => hσ.measurableSet_lt t
  obtain ⟨ρ, hρ_stop, hρ_count, hρ_spec⟩ :=
    Kallenberg.exists_isStoppingTime_antitone (𝓕 := 𝓕) (τ := σ) hσweak
  let η : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (ρ n ω) ((N + 1 : ℝ≥0) : WithTop ℝ≥0)
  have hη_stop (n : ℕ) : IsStoppingTime 𝓕 (η n) := (hρ_stop n).min_const (N + 1)
  have hη_count (n : ℕ) : (Set.range (η n)).Countable := by
    refine ((hρ_count n).image fun x : WithTop ℝ≥0 => min x ((N + 1 : ℝ≥0) : WithTop ℝ≥0)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨ρ n ω, ⟨ω, rfl⟩, rfl⟩
  have hη_le (n : ℕ) (ω : Ω) : η n ω ≤ ((N + 1 : ℝ≥0) : WithTop ℝ≥0) :=
    min_le_right (ρ n ω) ((N + 1 : ℝ≥0) : WithTop ℝ≥0)
  have hmart : Martingale Z 𝓕 P := martingale_of_isLocalDensity hZ
  have hη_nonneg (n : ℕ) : 0 ≤ᵐ[P] stoppedValue Z (η n) := by
    have hcond := MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      hmart (hη_stop n) (hη_le n) (hη_count n)
    have hc : 0 ≤ᵐ[P] P[Z (N + 1) | (hη_stop n).measurableSpace] := condExp_nonneg (hZ.nonneg (N + 1))
    filter_upwards [hcond, hc] with ω hω hcω
    rw [hω]
    exact hcω
  have hconv : ∀ ω, Tendsto (fun n => stoppedValue Z (η n) ω) atTop (𝓝 (stoppedValue Z σ ω)) := by
    intro ω
    have hσfin : σ ω ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N)) (hσ_le ω)
    have hρ_ge (n : ℕ) : σ ω ≤ ρ n ω := by
      exact le_of_tendsto (hρ_spec ω).2
        (Eventually.mono (eventually_ge_atTop n) fun m hm => (hρ_spec ω).1 hm)
    have hη_ge (n : ℕ) : σ ω ≤ η n ω :=
      le_min (hρ_ge n) ((hσ_le ω).trans (WithTop.coe_le_coe.2 (by simp : N ≤ N + 1)))
    have hηne (n : ℕ) : η n ω ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top (a := N + 1)) (hη_le n ω)
    have hη_tend : Tendsto (fun n => η n ω) atTop (𝓝 (σ ω)) := by
      have hmin := (hρ_spec ω).2.min (tendsto_const_nhds (x := ((N + 1 : ℝ≥0) : WithTop ℝ≥0)))
      have hmin_eq : min (σ ω) ((N + 1 : ℝ≥0) : WithTop ℝ≥0) = σ ω :=
        min_eq_left ((hσ_le ω).trans (WithTop.coe_le_coe.2 (by simp : N ≤ N + 1)))
      rw [hmin_eq] at hmin
      simpa [η] using hmin
    have hun : Tendsto (fun n => (η n ω).untopA) atTop (𝓝 ((σ ω).untopA)) :=
      (WithTop.tendsto_untopA hσfin).comp hη_tend
    have hge : ∀ n : ℕ, (σ ω).untopA ≤ (η n ω).untopA :=
      fun n => WithTop.untopA_mono (hηne n) (hη_ge n)
    have hun_within : Tendsto (fun n => (η n ω).untopA) atTop
        (𝓝[Set.Ici ((σ ω).untopA)] ((σ ω).untopA)) :=
      tendsto_nhdsWithin_iff.2 ⟨hun, Eventually.of_forall hge⟩
    have hcont : ContinuousWithinAt (fun t => Z t ω) (Set.Ici ((σ ω).untopA)) ((σ ω).untopA) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hZrc ω ((σ ω).untopA))
    have hZtend : Tendsto (fun n => Z ((η n ω).untopA) ω) atTop (𝓝 (Z ((σ ω).untopA) ω)) :=
      hcont.tendsto.comp hun_within
    simpa [stoppedValue] using hZtend
  have hAll_nonneg : ∀ᵐ ω ∂P, ∀ n, 0 ≤ stoppedValue Z (η n) ω := by
    rw [ae_all_iff]
    exact hη_nonneg
  filter_upwards [hAll_nonneg, Eventually.of_forall hconv] with ω hω hlim
  exact ge_of_tendsto hlim (Eventually.of_forall hω)

private lemma bounded_density_stoppedValue {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {N : ℝ≥0}
    (hσ_le : ∀ ω, σ ω ≤ (N : WithTop ℝ≥0)) :
    (0 ≤ᵐ[P] stoppedValue Z σ) ∧
      Measurable[hσ.ambientSpace] (stoppedValue Z σ) ∧
      (∀ Y : Ω → ℝ, Measurable[hσ.ambientSpace] Y →
        (Integrable Y Q ↔ Integrable (fun ω => Y ω * stoppedValue Z σ ω) P)) ∧
      (∀ (Y : Ω → ℝ) (A : Set Ω), Measurable[hσ.ambientSpace] Y →
        MeasurableSet[hσ.ambientSpace] A →
        ∫ ω in A, Y ω ∂Q = ∫ ω in A, Y ω * stoppedValue Z σ ω ∂P) := by
  have hZσ_nonneg : 0 ≤ᵐ[P] stoppedValue Z σ :=
    ae_nonneg_stoppedValue_of_le_const hZ hZrc hσ hσ_le
  have hZσ_meas : Measurable[hσ.ambientSpace] (stoppedValue Z σ) :=
    measurable_stoppedValue_ambientSpace_of_isRightContinuous hZ.stronglyAdapted.adapted hZrc hσ
  let hmσ : hσ.ambientSpace ≤ m := fun _ h => h.1
  have hσfin : ∀ ω, σ ω < ⊤ := fun ω => lt_of_le_of_lt (hσ_le ω) (WithTop.coe_lt_top N)
  have hQtrim : Q.trim hmσ = (P.trim hmσ).withDensity
      (fun ω => ENNReal.ofReal (stoppedValue Z σ ω)) := by
    refine @Measure.ext Ω hσ.ambientSpace _ _ fun A hA => ?_
    rw [trim_measurableSet_eq hmσ hA, withDensity_apply _ hA,
      setLIntegral_trim hmσ hZσ_meas.ennreal_ofReal hA]
    have hlt_univ : {ω | σ ω < ⊤} = Set.univ := by
      ext ω
      simp [hσfin ω]
    have h := measure_inter_lt_top_eq_lintegral_stoppedValue hZ (Eventually.of_forall hZrc) hσ hA
    simpa [hlt_univ] using h
  have hZσ_nonneg_trim : 0 ≤ᵐ[P.trim hmσ] stoppedValue Z σ := by
    have hset_meas : MeasurableSet[hσ.ambientSpace] {ω | stoppedValue Z σ ω < 0} :=
      measurableSet_lt hZσ_meas measurable_const
    have hP0 : P {ω | stoppedValue Z σ ω < 0} = 0 := by
      simpa [not_le] using (ae_iff.mp hZσ_nonneg)
    have htrim0 : (P.trim hmσ) {ω | stoppedValue Z σ ω < 0} = 0 := by
      rw [trim_measurableSet_eq hmσ hset_meas, hP0]
    show ∀ᵐ ω ∂(P.trim hmσ), 0 ≤ stoppedValue Z σ ω
    rw [ae_iff]
    simpa [not_le] using htrim0
  have hYtoReal {Y : Ω → ℝ} :
      (fun ω => (ENNReal.ofReal (stoppedValue Z σ ω)).toReal • Y ω) =ᵐ[P.trim hmσ]
        fun ω => Y ω * stoppedValue Z σ ω := by
    filter_upwards [hZσ_nonneg_trim] with ω hω
    rw [smul_eq_mul, ENNReal.toReal_ofReal hω, mul_comm]
  have h_int (Y : Ω → ℝ) (hY : Measurable[hσ.ambientSpace] Y) :
      Integrable Y Q ↔ Integrable (fun ω => Y ω * stoppedValue Z σ ω) P := by
    have hYstrong : StronglyMeasurable[hσ.ambientSpace] Y := hY.stronglyMeasurable
    have hZprod_strong : StronglyMeasurable[hσ.ambientSpace] (fun ω => Y ω * stoppedValue Z σ ω) :=
      (hY.mul hZσ_meas).stronglyMeasurable
    calc
      Integrable Y Q ↔ Integrable Y (Q.trim hmσ) :=
        ⟨fun h => h.trim hmσ hYstrong, fun h => integrable_of_integrable_trim hmσ h⟩
      _ ↔ Integrable Y ((P.trim hmσ).withDensity (fun ω => ENNReal.ofReal (stoppedValue Z σ ω))) := by
        rw [hQtrim]
      _ ↔ Integrable (fun ω => (ENNReal.ofReal (stoppedValue Z σ ω)).toReal • Y ω) (P.trim hmσ) :=
        integrable_withDensity_iff_integrable_smul' hZσ_meas.ennreal_ofReal
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
      _ ↔ Integrable (fun ω => Y ω * stoppedValue Z σ ω) (P.trim hmσ) :=
        integrable_congr hYtoReal
      _ ↔ Integrable (fun ω => Y ω * stoppedValue Z σ ω) P :=
        ⟨fun h => integrable_of_integrable_trim hmσ h,
          fun h => h.trim hmσ hZprod_strong⟩
  refine ⟨hZσ_nonneg, hZσ_meas, h_int, fun Y A hY hA => ?_⟩
  have hYstrong : StronglyMeasurable[hσ.ambientSpace] Y := hY.stronglyMeasurable
  have hZprod_strong : StronglyMeasurable[hσ.ambientSpace] (fun ω => Y ω * stoppedValue Z σ ω) :=
    (hY.mul hZσ_meas).stronglyMeasurable
  calc
    ∫ ω in A, Y ω ∂Q = ∫ ω in A, Y ω ∂(Q.trim hmσ) :=
      setIntegral_trim hmσ hYstrong hA
    _ = ∫ ω in A, Y ω ∂((P.trim hmσ).withDensity
          (fun ω => ENNReal.ofReal (stoppedValue Z σ ω))) := by
      rw [hQtrim]
    _ = ∫ ω in A, (ENNReal.ofReal (stoppedValue Z σ ω)).toReal • Y ω ∂(P.trim hmσ) :=
      @setIntegral_withDensity_eq_setIntegral_toReal_smul Ω ℝ hσ.ambientSpace _ _ _ _ A
        hZσ_meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) Y hA
    _ = ∫ ω in A, Y ω * stoppedValue Z σ ω ∂(P.trim hmσ) := by
      refine setIntegral_congr_ae hA ?_
      exact hYtoReal.mono fun ω hω _ => hω
    _ = ∫ ω in A, Y ω * stoppedValue Z σ ω ∂P :=
      (setIntegral_trim hmσ hZprod_strong hA).symm

private lemma stoppedProcess_density_at {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} {Z X : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    (hX : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (u : ℝ≥0) :
    (Integrable (stoppedProcess X τ u) Q ↔
        Integrable (stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ u) P) ∧
      ∀ A : Set Ω, MeasurableSet[(hτ.min_const u).ambientSpace] A →
        ∫ ω in A, stoppedProcess X τ u ω ∂Q =
          ∫ ω in A, stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ u ω ∂P := by
  let σ : Ω → WithTop ℝ≥0 := fun ω => min (τ ω) (u : WithTop ℝ≥0)
  have hσ : IsStoppingTime 𝓕 σ := hτ.min_const u
  have hσ_le : ∀ ω, σ ω ≤ (u : WithTop ℝ≥0) := fun ω => min_le_right _ _
  have hXσ_meas : Measurable[hσ.ambientSpace] (stoppedValue X σ) :=
    measurable_stoppedValue_ambientSpace_of_isRightContinuous hX hXrc hσ
  have hbd := bounded_density_stoppedValue hZ hZrc hσ hσ_le
  have hX_stop : stoppedValue X σ = stoppedProcess X τ u := by
    funext ω
    simp only [stoppedValue, stoppedProcess, σ, min_comm]
  have hY_stop : (fun ω => stoppedValue X σ ω * stoppedValue Z σ ω) =
      stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ u := by
    funext ω
    simp only [stoppedValue, stoppedProcess, σ, min_comm]
  constructor
  · constructor
    · intro h
      have h' : Integrable (fun ω => stoppedValue X σ ω * stoppedValue Z σ ω) P :=
        (hbd.2.2.1 (stoppedValue X σ) hXσ_meas).mp (by simpa [← hX_stop] using h)
      simpa [hY_stop] using h'
    · intro h
      have h' : Integrable (fun ω => stoppedValue X σ ω * stoppedValue Z σ ω) P := by
        simpa [← hY_stop] using h
      have hQ' : Integrable (stoppedValue X σ) Q :=
        (hbd.2.2.1 (stoppedValue X σ) hXσ_meas).mpr h'
      simpa [hX_stop] using hQ'
  · intro A hA
    have heq := hbd.2.2.2 (stoppedValue X σ) A hXσ_meas hA
    simpa [← hX_stop, hY_stop] using heq

/-- [kallenberg2021], proof of Lemma 19.18 (v): for one fixed optional time `τ`, the stopped process
`X^τ` is a martingale for `Q` iff `(X Z)^τ` is a martingale for `P`. The paths of `X` and `Z` are
right-continuous for every `ω`, and no condition on the filtration is needed. -/
theorem martingale_stoppedProcess_iff_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess X τ) 𝓕 Q ↔ Martingale (stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ) 𝓕 P := by
  let X' : ℝ≥0 → Ω → ℝ := stoppedProcess X τ
  let Y' : ℝ≥0 → Ω → ℝ := stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ
  have hX'_strong : StronglyAdapted 𝓕 X' := by
    have hprog := Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      (fun t => (hX t).stronglyMeasurable) hXrc
    exact hprog.stronglyAdapted_stoppedProcess hτ
  have hZ'_strong : StronglyAdapted 𝓕 (stoppedProcess Z τ) := by
    have hprog := Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
      hZ.stronglyAdapted hZrc
    exact hprog.stronglyAdapted_stoppedProcess hτ
  have hY'_strong : StronglyAdapted 𝓕 Y' := by
    rw [show Y' = stoppedProcess X τ * stoppedProcess Z τ by
      funext t ω
      rfl]
    exact hX'_strong.mul hZ'_strong
  have hdens (u : ℝ≥0) := stoppedProcess_density_at hZ hZrc hX hXrc hτ u
  have hint_iff (u : ℝ≥0) : Integrable (X' u) Q ↔ Integrable (Y' u) P := (hdens u).1
  have hset_dens (u : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[(hτ.min_const u).ambientSpace] A) :
      ∫ ω in A, X' u ω ∂Q = ∫ ω in A, Y' u ω ∂P := (hdens u).2 A hA
  constructor
  · intro hM
    have hintX : ∀ u, Integrable (X' u) Q := fun u => hM.integrable u
    have hintY : ∀ u, Integrable (Y' u) P := fun u => (hint_iff u).mp (hintX u)
    refine (martingale_iff_setIntegral_eq hY'_strong hintY).2 ?_
    intro s t hst A hA
    let C : Set Ω := A ∩ {ω | τ ω ≤ (s : WithTop ℝ≥0)}
    let B : Set Ω := A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}
    have hC_meas_s : MeasurableSet[𝓕 s] C := hA.inter (hτ.measurableSet_le s)
    have hgt_s : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hgt_eq : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hgt_eq]
      exact (hτ.measurableSet_le s).compl
    have hB_meas_s : MeasurableSet[𝓕 s] B := hA.inter hgt_s
    have hC_meas : MeasurableSet C := (𝓕.le s) C hC_meas_s
    have hB_meas : MeasurableSet B := (𝓕.le s) B hB_meas_s
    have hA_union : A = C ∪ B := by
      ext ω
      simp only [C, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hle : τ ω ≤ (s : WithTop ℝ≥0)
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, lt_of_not_ge hle⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hCB : Disjoint C B := by
      rw [Set.disjoint_left]
      intro ω hωC hωB
      change ω ∈ A ∧ τ ω ≤ (s : WithTop ℝ≥0) at hωC
      change ω ∈ A ∧ (s : WithTop ℝ≥0) < τ ω at hωB
      exact (not_lt_of_ge hωC.2) hωB.2
    have hC_eqY : Set.EqOn (Y' s) (Y' t) C := by
      intro ω hω
      have hτs : τ ω ≤ (s : WithTop ℝ≥0) := hω.2
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.2 hst)
      simp only [Y', stoppedProcess, min_eq_right hτs, min_eq_right hτt]
    have hB_amb_s : MeasurableSet[(hτ.min_const s).ambientSpace] B :=
      measurableSet_inter_gt_ambientSpace_min hτ hA le_rfl
    have hB_amb_t : MeasurableSet[(hτ.min_const t).ambientSpace] B :=
      measurableSet_inter_gt_ambientSpace_min hτ hA hst
    have hInt_s_Y : ∫ ω in A, Y' s ω ∂P =
        ∫ ω in C, Y' s ω ∂P + ∫ ω in B, Y' s ω ∂P := by
      rw [hA_union]
      exact setIntegral_union hCB hB_meas (hintY s).integrableOn (hintY s).integrableOn
    have hInt_t_Y : ∫ ω in A, Y' t ω ∂P =
        ∫ ω in C, Y' t ω ∂P + ∫ ω in B, Y' t ω ∂P := by
      rw [hA_union]
      exact setIntegral_union hCB hB_meas (hintY t).integrableOn (hintY t).integrableOn
    have hC_Y : ∫ ω in C, Y' s ω ∂P = ∫ ω in C, Y' t ω ∂P :=
      setIntegral_congr_fun hC_meas hC_eqY
    have hB_Ys : ∫ ω in B, Y' s ω ∂P = ∫ ω in B, X' s ω ∂Q :=
      (hset_dens s hB_amb_s).symm
    have hB_Yt : ∫ ω in B, Y' t ω ∂P = ∫ ω in B, X' t ω ∂Q :=
      (hset_dens t hB_amb_t).symm
    have hB_X : ∫ ω in B, X' s ω ∂Q = ∫ ω in B, X' t ω ∂Q :=
      hM.setIntegral_eq hst hB_meas_s
    calc
      ∫ ω in A, Y' s ω ∂P = ∫ ω in C, Y' s ω ∂P + ∫ ω in B, Y' s ω ∂P := hInt_s_Y
      _ = ∫ ω in C, Y' t ω ∂P + ∫ ω in B, X' s ω ∂Q := by rw [hC_Y, hB_Ys]
      _ = ∫ ω in C, Y' t ω ∂P + ∫ ω in B, X' t ω ∂Q := by rw [hB_X]
      _ = ∫ ω in C, Y' t ω ∂P + ∫ ω in B, Y' t ω ∂P := by rw [← hB_Yt]
      _ = ∫ ω in A, Y' t ω ∂P := hInt_t_Y.symm
  · intro hM
    have hintY : ∀ u, Integrable (Y' u) P := fun u => hM.integrable u
    have hintX : ∀ u, Integrable (X' u) Q := fun u => (hint_iff u).mpr (hintY u)
    refine (martingale_iff_setIntegral_eq hX'_strong hintX).2 ?_
    intro s t hst A hA
    let C : Set Ω := A ∩ {ω | τ ω ≤ (s : WithTop ℝ≥0)}
    let B : Set Ω := A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}
    have hC_meas_s : MeasurableSet[𝓕 s] C := hA.inter (hτ.measurableSet_le s)
    have hgt_s : MeasurableSet[𝓕 s] {ω | (s : WithTop ℝ≥0) < τ ω} := by
      have hgt_eq : {ω | (s : WithTop ℝ≥0) < τ ω} = {ω | τ ω ≤ (s : WithTop ℝ≥0)}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      rw [hgt_eq]
      exact (hτ.measurableSet_le s).compl
    have hB_meas_s : MeasurableSet[𝓕 s] B := hA.inter hgt_s
    have hC_meas : MeasurableSet C := (𝓕.le s) C hC_meas_s
    have hB_meas : MeasurableSet B := (𝓕.le s) B hB_meas_s
    have hA_union : A = C ∪ B := by
      ext ω
      simp only [C, B, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        by_cases hle : τ ω ≤ (s : WithTop ℝ≥0)
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, lt_of_not_ge hle⟩
      · rintro (h | h)
        · exact h.1
        · exact h.1
    have hCB : Disjoint C B := by
      rw [Set.disjoint_left]
      intro ω hωC hωB
      change ω ∈ A ∧ τ ω ≤ (s : WithTop ℝ≥0) at hωC
      change ω ∈ A ∧ (s : WithTop ℝ≥0) < τ ω at hωB
      exact (not_lt_of_ge hωC.2) hωB.2
    have hC_eqX : Set.EqOn (X' s) (X' t) C := by
      intro ω hω
      have hτs : τ ω ≤ (s : WithTop ℝ≥0) := hω.2
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.2 hst)
      simp only [X', stoppedProcess, min_eq_right hτs, min_eq_right hτt]
    have hB_amb_s : MeasurableSet[(hτ.min_const s).ambientSpace] B :=
      measurableSet_inter_gt_ambientSpace_min hτ hA le_rfl
    have hB_amb_t : MeasurableSet[(hτ.min_const t).ambientSpace] B :=
      measurableSet_inter_gt_ambientSpace_min hτ hA hst
    have hInt_s_X : ∫ ω in A, X' s ω ∂Q =
        ∫ ω in C, X' s ω ∂Q + ∫ ω in B, X' s ω ∂Q := by
      rw [hA_union]
      exact setIntegral_union hCB hB_meas (hintX s).integrableOn (hintX s).integrableOn
    have hInt_t_X : ∫ ω in A, X' t ω ∂Q =
        ∫ ω in C, X' t ω ∂Q + ∫ ω in B, X' t ω ∂Q := by
      rw [hA_union]
      exact setIntegral_union hCB hB_meas (hintX t).integrableOn (hintX t).integrableOn
    have hC_X : ∫ ω in C, X' s ω ∂Q = ∫ ω in C, X' t ω ∂Q :=
      setIntegral_congr_fun hC_meas hC_eqX
    have hB_Xs : ∫ ω in B, X' s ω ∂Q = ∫ ω in B, Y' s ω ∂P := hset_dens s hB_amb_s
    have hB_Xt : ∫ ω in B, X' t ω ∂Q = ∫ ω in B, Y' t ω ∂P := hset_dens t hB_amb_t
    have hB_Y : ∫ ω in B, Y' s ω ∂P = ∫ ω in B, Y' t ω ∂P :=
      hM.setIntegral_eq hst hB_meas_s
    calc
      ∫ ω in A, X' s ω ∂Q = ∫ ω in C, X' s ω ∂Q + ∫ ω in B, X' s ω ∂Q := hInt_s_X
      _ = ∫ ω in C, X' t ω ∂Q + ∫ ω in B, Y' s ω ∂P := by rw [hC_X, hB_Xs]
      _ = ∫ ω in C, X' t ω ∂Q + ∫ ω in B, Y' t ω ∂P := by rw [hB_Y]
      _ = ∫ ω in C, X' t ω ∂Q + ∫ ω in B, X' t ω ∂Q := by rw [← hB_Xt]
      _ = ∫ ω in A, X' t ω ∂Q := hInt_t_X.symm

end ChangeOfMeasure

end Kallenberg.Internal.BrownianCalculus
