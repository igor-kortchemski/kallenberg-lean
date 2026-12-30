/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.JumpSquareSummability
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.LevyProcesses.SmallJumpSecondMoments

/-! # Processes with independent increments are semi-martingales after centering

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.SemimartingaleIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] in
/-- Single future increments of a process with independent future increments are independent of the
filtration at the initial time. -/
private lemma indep_future_increment {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasIndepFutureIncrements X 𝓕 P) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P := by
  have e : (fun ω ↦ X t ω - X s ω) =
      (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t - s)) ∘
        fun ω (u : ℝ≥0) ↦ X (s + u) ω - X s ω := by
    funext ω
    simp [add_tsub_cancel_of_le hst]
  rw [e, ← MeasurableSpace.comap_comp]
  refine indep_of_indep_of_le_left (hX.indep s) ?_
  exact MeasurableSpace.comap_mono (measurable_pi_apply (t - s)).comap_le

/-- A process with independent future increments has independent increments. -/
private lemma hasIndepIncrements_of_hasIndepFutureIncrements
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : HasIndepFutureIncrements X 𝓕 P) :
    HasIndepIncrements X P :=
  hasIndepIncrements_of_indep_filtration hX.adapted fun _ _ hst ↦ indep_future_increment hX hst

end Basic

section LargeJumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

omit [IsProbabilityMeasure P] in
/-- Almost surely, every `t` gives an integrable jump-vector integral over the large jumps. -/
private lemma ae_integrableOn_largeJumps (hη : IsExtendedPoissonProcess η P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (largeJumps (EuclideanSpace ℝ (Fin d)) t) (η ω) := by
  have hmeas : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  filter_upwards [ae_lintegral_largeJumps_lt_top (η := η) hη t] with ω hω
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral] using hω

omit [IsProbabilityMeasure P] in
/-- The large-jump integral is almost surely càdlàg. -/
private lemma ae_isCadlag_largeJumpIntegral (hη : IsExtendedPoissonProcess η P) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦
      ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂η ω := by
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    {p | 1 < ‖p.2.val‖}
  have hAmeas : MeasurableSet A :=
    measurableSet_lt measurable_const (measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd))
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (largeJumps (EuclideanSpace ℝ (Fin d)) (n : ℝ≥0)) (η ω) :=
    ae_all_iff.2 fun n ↦ ae_integrableOn_largeJumps hη (n : ℝ≥0)
  filter_upwards [hnat] with ω hω
  have hint : ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (A ∩ {p | p.1 ∈ Set.Ioc 0 t}) (η ω) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hset : A ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Set.Ioc 0 t} =
        largeJumps (EuclideanSpace ℝ (Fin d)) t := by
      ext p
      simp only [A, largeJumps, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
      tauto
    rw [hset]
    exact (hω n).mono_set (by
      rintro p ⟨hp, hp2⟩
      exact ⟨⟨hp.1, hp.2.trans hn⟩, hp2⟩)
  have hcad := isCadlag_setIntegral (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
    (A := A) hAmeas hint
  have hset_eq : ∀ t : ℝ≥0,
      A ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Set.Ioc 0 t} =
        largeJumps (EuclideanSpace ℝ (Fin d)) t := by
    intro t
    ext p
    simp only [A, largeJumps, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc]
    tauto
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hrc := (hcad.isRightContinuous t).tendsto
    have hlim : (∫ p in A ∩ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Set.Ioc 0 t},
        p.2.val ∂η ω) =
        ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂η ω := by
      rw [hset_eq t]
    rw [hlim] at hrc
    refine hrc.congr' ?_
    filter_upwards with s
    rw [hset_eq s]
  · obtain ⟨l, hl⟩ := hcad.tendsto_nhdsLT t
    refine ⟨l, hl.congr' ?_⟩
    filter_upwards with s
    rw [hset_eq s]

/-- The variation of a coordinate of the large-jump integral is bounded by the integral of the
norm of the jump vector. -/
private lemma eVariationOn_largeJumps_le
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ t : ℝ≥0, IntegrableOn f (largeJumps (EuclideanSpace ℝ (Fin d)) t) ρ)
    (hfn : ∀ t : ℝ≥0, IntegrableOn (fun p ↦ ‖f p‖) (largeJumps (EuclideanSpace ℝ (Fin d)) t) ρ)
    (a b : ℝ≥0) (i : Fin d) :
    eVariationOn (fun t ↦ (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) i)
      (Set.Icc a b) ≤ ENNReal.ofReal (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) b, ‖f p‖ ∂ρ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : ℝ≥0 × JumpVector E → ℝ := fun p ↦ (f p) i
  let F : ℝ≥0 → ℝ := fun t ↦ ∫ p in largeJumps E t, g p ∂ρ
  have hFcoord : ∀ t : ℝ≥0, (∫ p in largeJumps E t, f p ∂ρ) i = F t := by
    intro t
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj i) (hf t)
    simpa [F, g, EuclideanSpace.coe_proj] using h.symm
  have hg_int : ∀ t : ℝ≥0, IntegrableOn g (largeJumps E t) ρ := by
    intro t
    refine ⟨(EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable (hf t).1, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (hfn t).2
    have h_norm : ‖‖f p‖‖ₑ = ENNReal.ofReal ‖f p‖ := by simp
    rw [Real.enorm_eq_ofReal_abs, h_norm]
    exact ENNReal.ofReal_le_ofReal (abs_coord_le_norm (f p) i)
  have hbound : ∫⁻ p in largeJumps E b, ‖f p‖ₑ ∂ρ =
      ENNReal.ofReal (∫ p in largeJumps E b, ‖f p‖ ∂ρ) := by
    let A := largeJumps E b
    have h := (ofReal_integral_eq_lintegral_ofReal (μ := ρ.restrict A)
      (f := fun p ↦ ‖f p‖) (hfn b) (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    simpa [A, ofReal_norm] using h
  rw [← hbound]
  change eVariationOn (fun t ↦ (∫ p in largeJumps E t, f p ∂ρ) i) (Set.Icc a b) ≤ _
  have hfun : (fun t : ℝ≥0 ↦ (∫ p in largeJumps E t, f p ∂ρ) i) = F := funext hFcoord
  rw [hfun]
  refine iSup_le ?_
  rintro ⟨n, u, hu, hux⟩
  have hstep : ∀ k ∈ Finset.range n,
      edist (F (u (k + 1))) (F (u k)) ≤
        ∫⁻ p in largeJumps E (u (k + 1)) \ largeJumps E (u k), ‖f p‖ₑ ∂ρ := by
    intro k _
    have hle : u k ≤ u (k + 1) := hu (Nat.le_succ k)
    have hsub : largeJumps E (u k) ⊆ largeJumps E (u (k + 1)) := by
      intro p hp
      exact ⟨⟨hp.1.1, hp.1.2.trans hle⟩, hp.2⟩
    have hdiff : F (u (k + 1)) - F (u k) =
        ∫ p in largeJumps E (u (k + 1)) \ largeJumps E (u k), g p ∂ρ := by
      simp only [F]
      rw [← setIntegral_sdiff (measurableSet_largeJumps _ (u k)) (hg_int (u (k + 1))) hsub]
    rw [edist_eq_enorm_sub, hdiff]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun p ↦ ?_
    have hgp : ‖g p‖ₑ ≤ ‖f p‖ₑ := by
      rw [Real.enorm_eq_ofReal_abs,
        show ‖f p‖ₑ = ENNReal.ofReal ‖f p‖ from (ofReal_norm _).symm]
      exact ENNReal.ofReal_le_ofReal (abs_coord_le_norm (f p) i)
    exact hgp
  calc
    (∑ k ∈ Finset.range n, edist (F (u (k + 1))) (F (u k)))
        ≤ ∑ k ∈ Finset.range n,
            ∫⁻ p in largeJumps E (u (k + 1)) \ largeJumps E (u k), ‖f p‖ₑ ∂ρ :=
          Finset.sum_le_sum hstep
    _ = ∫⁻ p in ⋃ k ∈ Finset.range n,
          (largeJumps E (u (k + 1)) \ largeJumps E (u k)), ‖f p‖ₑ ∂ρ := by
          rw [← lintegral_biUnion_finset]
          · intro k _ l _ hkl
            refine Set.disjoint_left.2 ?_
            intro p hpk hpl
            rcases lt_or_gt_of_ne hkl with hkl' | hkl'
            · have h1 : p.1 ≤ u (k + 1) := hpk.1.1.2
              have h2 : u (k + 1) ≤ u l := hu (Nat.succ_le_of_lt hkl')
              have h3 : u l < p.1 :=
                lt_of_not_ge fun hle ↦ hpl.2 ⟨⟨hpl.1.1.1, hle⟩, hpl.1.2⟩
              exact not_lt_of_ge h1 (h2.trans_lt h3)
            · have h1 : p.1 ≤ u (l + 1) := hpl.1.1.2
              have h2 : u (l + 1) ≤ u k := hu (Nat.succ_le_of_lt hkl')
              have h3 : u k < p.1 :=
                lt_of_not_ge fun hle ↦ hpk.2 ⟨⟨hpk.1.1.1, hle⟩, hpk.1.2⟩
              exact not_lt_of_ge h1 (h2.trans_lt h3)
          · intro k _
            exact (measurableSet_largeJumps _ (u (k + 1))).diff
              (measurableSet_largeJumps _ (u k))
    _ ≤ ∫⁻ p in largeJumps E b, ‖f p‖ₑ ∂ρ := by
          refine lintegral_mono_set ?_
          refine Set.iUnion₂_subset fun k hk p hp ↦ ?_
          have hkb : u (k + 1) ≤ b := (hux (k + 1)).2
          exact ⟨⟨hp.1.1.1, hp.1.1.2.trans hkb⟩, hp.1.2⟩

omit [IsProbabilityMeasure P] in
/-- The large-jump integral has almost surely locally finite variation in every coordinate. -/
private lemma ae_hasLocallyFiniteVariation_largeJumpIntegral (hη : IsExtendedPoissonProcess η P) :
    ∀ᵐ ω ∂P, ∀ i : Fin d,
      LocallyBoundedVariationOn (fun t ↦ (largeJumpIntegral η t ω) i) Set.univ := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ p in largeJumps (EuclideanSpace ℝ (Fin d)) (n : ℝ≥0), ‖p.2.val‖ₑ ∂η ω < ∞ :=
    ae_all_iff.2 fun n ↦ ae_lintegral_largeJumps_lt_top (η := η) hη (n : ℝ≥0)
  filter_upwards [hnat] with ω hω
  have hint_norm : ∀ t : ℝ≥0,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖)
        (largeJumps (EuclideanSpace ℝ (Fin d)) t) (η ω) := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hsub : largeJumps (EuclideanSpace ℝ (Fin d)) t ⊆
        largeJumps (EuclideanSpace ℝ (Fin d)) (n : ℝ≥0) := by
      intro p hp
      exact ⟨⟨hp.1.1, hp.1.2.trans hn⟩, hp.2⟩
    refine ⟨(measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)).aestronglyMeasurable, ?_⟩
    have hfin : ∫⁻ p in largeJumps (EuclideanSpace ℝ (Fin d)) (n : ℝ≥0), ‖p.2.val‖ₑ ∂η ω < ∞ :=
      hω n
    change ∫⁻ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, ‖‖p.2.val‖‖ₑ ∂η ω < ∞
    simpa [ofReal_norm, norm_norm] using lt_of_le_of_lt (lintegral_mono_set hsub) hfin
  have hint : ∀ t : ℝ≥0,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (largeJumps (EuclideanSpace ℝ (Fin d)) t) (η ω) := by
    intro t
    refine ⟨(JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) (hint_norm t).2
    simp
  intro i a b _ _
  have hle := eVariationOn_largeJumps_le (ρ := η ω)
    (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) hint hint_norm a b i
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
    simpa [largeJumpIntegral] using hle)

omit [IsProbabilityMeasure P] in
/-- A complete filtration and an adapted process `Y` whose jump measure is `η`: the large-jump
integral at time `t` is measurable with respect to `𝓕 t`. -/
private lemma stronglyMeasurable_largeJumpIntegral_of_adapted
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P)
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hYm : ∀ r : ℝ≥0, StronglyMeasurable[𝓕 r] (Y r))
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hηY : ∀ᵐ ω ∂P, η ω = jumpMeasure Y ω)
    (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (fun ω ↦ largeJumpIntegral η t ω) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨J, hJm, _hJq, hJc, _hJprops⟩ :=
    exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin d))
  let ft : Ω → (ℝ≥0 → E) := fun ω u ↦ Y (min u t) ω - Y 0 ω
  have hft : Measurable[𝓕 t] ft := by
    let : MeasurableSpace Ω := 𝓕 t
    refine measurable_pi_iff.mpr fun u ↦ ?_
    have hm1 : StronglyMeasurable[𝓕 t] (Y (min u t)) :=
      (hYm (min u t)).mono (𝓕.mono (min_le_right u t))
    have hm0 : StronglyMeasurable[𝓕 t] (Y 0) :=
      (hYm 0).mono (𝓕.mono zero_le)
    exact hm1.measurable.sub hm0.measurable
  have hρ : Measurable[𝓕 t] fun ω ↦ J (ft ω) := hJm.comp hft
  have hval : Measurable fun p : ℝ≥0 × JumpVector E ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hlarge : MeasurableSet (largeJumps E t) := measurableSet_largeJumps _ t
  have hg : Measurable fun ρ : Measure (ℝ≥0 × JumpVector E) ↦
      ∫ p in largeJumps E t, p.2.val ∂ρ :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval hlarge
  have hmeas_alt : StronglyMeasurable[𝓕 t]
      (fun ω ↦ ∫ p in largeJumps E t, p.2.val ∂J (ft ω)) :=
    (hg.comp hρ).stronglyMeasurable
  refine Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq h𝓕 hmeas_alt ?_
  filter_upwards [hYcad, hηY] with ω hYcadω hηω
  have hf_eq : ft ω = fun u : ℝ≥0 ↦ Y (min (max u 0) t) ω - Y 0 ω := by
    funext u
    simp [ft]
  have hclamp : IsCadlag (fun u : ℝ≥0 ↦ Y (min (max u 0) t) ω - Y 0 ω) := by
    simpa using isCadlag_clamp_sub hYcadω 0 t
  have hJft : J (ft ω) = (jumpPointMeasure (fun u : ℝ≥0 ↦ Y u ω)).restrict
      (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E))) := by
    rw [hf_eq, hJc _ hclamp]
    exact (jumpPointMeasure_restrict_Ioc hYcadω 0 t).symm
  have hη_path : η ω = jumpPointMeasure (fun u : ℝ≥0 ↦ Y u ω) := hηω
  have hsub : largeJumps E t ⊆
      Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)) := by
    intro p hp
    exact ⟨hp.1, trivial⟩
  have hres : (J (ft ω)).restrict (largeJumps E t) =
      (η ω).restrict (largeJumps E t) := by
    rw [hJft, hη_path, Measure.restrict_restrict_of_subset hsub]
  calc
    (∫ p in largeJumps E t, p.2.val ∂J (ft ω))
        = ∫ p, p.2.val ∂((J (ft ω)).restrict (largeJumps E t)) := rfl
    _ = ∫ p, p.2.val ∂((η ω).restrict (largeJumps E t)) := by rw [hres]
    _ = largeJumpIntegral η t ω := rfl

end LargeJumps

section MartingalePart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The sum of the large jumps in `(s, t]` is the sum of the large jumps up to `t - s` of the path
after `s`. -/
private lemma setIntegral_largeJumps_shift {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) {s t : ℝ≥0}
    (hst : s ≤ t)
    (hint : IntegrableOn (fun p ↦ p.2.val) (largeJumps (EuclideanSpace ℝ (Fin d)) t) (jumpPointMeasure x)) :
    ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) (t - s), p.2.val ∂jumpPointMeasure (fun u ↦ x (s + u) - x s) =
      (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂jumpPointMeasure x) -
        ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) s, p.2.val ∂jumpPointMeasure x := by
  have hg : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1 - s, p.2) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hsub : largeJumps (EuclideanSpace ℝ (Fin d)) s ⊆ largeJumps (EuclideanSpace ℝ (Fin d)) t :=
    fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans hst⟩, hp.2⟩
  have hset : (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (p.1 - s, p.2)) ⁻¹'
      largeJumps (EuclideanSpace ℝ (Fin d)) (t - s) ∩ Set.Ioi s ×ˢ Set.univ =
      largeJumps (EuclideanSpace ℝ (Fin d)) t \ largeJumps (EuclideanSpace ℝ (Fin d)) s := by
    ext p
    constructor
    · rintro ⟨⟨⟨-, h2⟩, h3⟩, h4, -⟩
      exact ⟨⟨⟨pos_of_gt h4, (tsub_le_tsub_iff_right hst).1 h2⟩, h3⟩, fun h ↦ absurd h.1.2 (not_le.2 h4)⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      have h5 : s < p.1 := not_le.1 fun h ↦ h4 ⟨⟨h1, h⟩, h3⟩
      exact ⟨⟨⟨tsub_pos_of_lt h5, tsub_le_tsub_right h2 s⟩, h3⟩, h5, trivial⟩
  have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  rw [jumpPointMeasure_shift hx s, setIntegral_map (measurableSet_largeJumps _ _)
    hval.aestronglyMeasurable hg.aemeasurable,
    Measure.restrict_restrict (hg (measurableSet_largeJumps _ _)), hset,
    ← setIntegral_sdiff (measurableSet_largeJumps _ s) hint hsub]

/-- For a process `X` with independent future increments, the process `X - X_0 - b - L`, where `L`
is the sum of the large jumps, is a martingale if it is adapted, integrable and centered. -/
private lemma martingale_sub_largeJumpIntegral (hX : HasIndepFutureIncrements X 𝓕 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hηX : ∀ᵐ ω ∂P, η ω = jumpMeasure (fun t ω ↦ X t ω - X 0 ω) ω) {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hM : ∀ t ω, M t ω = X t ω - X 0 ω - b t - largeJumpIntegral η t ω)
    (hMad : StronglyAdapted 𝓕 M) (hMi : ∀ t, Integrable (M t) P) (hM0 : ∀ t, ∫ ω, M t ω ∂P = 0) :
    Martingale M 𝓕 P := by
  refine ⟨hMad, fun s t hst ↦ ?_⟩
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin d))
  let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun y ↦
    y (t - s) - (b t - b s) - ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) (t - s), p.2.val ∂J y
  have hΦ : Measurable Φ := ((measurable_pi_apply _).sub_const _).sub
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (JumpVector.measurable_val.comp measurable_snd)
      (measurableSet_largeJumps _ _)).comp hJm)
  have hXm : ∀ u, Measurable (X u) := fun u ↦ (hX.adapted u).mono (𝓕.le u) le_rfl
  have hinc : M t - M s =ᵐ[P] fun ω ↦ Φ fun u ↦ X (s + u) ω - X s ω := by
    filter_upwards [hcadlag, hηX, ae_integrableOn_largeJumps hη t] with ω hc hω hint
    rw [hω] at hint
    have hc0 : IsCadlag fun t ↦ X t ω - X 0 ω := by simpa only [zero_add] using isCadlag_shift_sub hc 0
    have h1 := setIntegral_largeJumps_shift hc0 hst hint
    simp only [sub_sub_sub_cancel_right] at h1
    simp only [Φ, Pi.sub_apply, hM, hJc _ (isCadlag_shift_sub hc s), h1, largeJumpIntegral, hω, jumpMeasure,
      add_tsub_cancel_of_le hst]
    abel
  have hpath : Measurable fun ω (u : ℝ≥0) ↦ X (s + u) ω - X s ω :=
    measurable_pi_iff.2 fun u ↦ (hXm _).sub (hXm _)
  have h1 := condExp_indep_eq (μ := P) hpath.comap_le (𝓕.le s)
    (hΦ.comp (comap_measurable _)).stronglyMeasurable (hX.indep s)
  have h2 : ∫ ω, Φ (fun u ↦ X (s + u) ω - X s ω) ∂P = 0 := by
    rw [← integral_congr_ae hinc]
    exact (integral_sub (hMi t) (hMi s)).trans (by rw [hM0, hM0, sub_zero])
  have h3 := condExp_sub (hMi t) (hMi s) (𝓕 s)
  have h4 : P[M s | 𝓕 s] = M s := condExp_of_stronglyMeasurable (𝓕.le s) (hMad s) (hMi s)
  filter_upwards [condExp_congr_ae (m := 𝓕 s) hinc, h1, h3] with ω e1 e2 e3
  have e4 : (0 : EuclideanSpace ℝ (Fin d)) = (P[M t | 𝓕 s]) ω - M s ω := by
    rw [← h2, ← h4]
    exact (e1.trans e2).symm.trans e3
  exact sub_eq_zero.1 e4.symm

/-- Step for [kallenberg2021], Corollary 16.10 (i): let `X` be a process in `ℝᵈ` with increments
after `t` independent of `𝓕 t`, almost surely right-continuous with left limits. Let
`X - X_0 = b + G + Z` be the decomposition of Theorem 16.3, with jump point process `η`, and let
`L_t` be the sum of the jumps of size `> 1` up to time `t`. Then `X - X_0 - b - L` is a square
integrable martingale for `𝓕`, and `L` is adapted and of locally finite variation in each
coordinate. Both have almost surely right-continuous paths with left limits. -/
theorem exists_martingale_add_largeJumps (h𝓕 : 𝓕.IsCompleteFor P) (hX : HasIndepFutureIncrements X 𝓕 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (M L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsAdditiveDecomposition (fun t ω ↦ X t ω - X 0 ω) b G Z η P ∧
      (∀ t ω, L t ω = ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂η ω) ∧
      (∀ t ω, X t ω = X 0 ω + b t + M t ω + L t ω) ∧
      Martingale M 𝓕 P ∧ (∀ t, MemLp (M t) 2 P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧
      Adapted 𝓕 L ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω) ∧
      ∀ᵐ ω ∂P, ∀ i, LocallyBoundedVariationOn (fun t ↦ L t ω i) Set.univ := by
  let X₀ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X t ω - X 0 ω
  have hXs : ∀ t, StronglyMeasurable[𝓕 t] (X t) := fun t ↦ (hX.adapted t).stronglyMeasurable
  have hX₀s : ∀ t, StronglyMeasurable[𝓕 t] (X₀ t) := fun t ↦
    (hXs t).sub ((hXs 0).mono (𝓕.mono zero_le))
  have hX₀m : ∀ t, AEMeasurable (X₀ t) P := fun t ↦ ((hX₀s t).mono (𝓕.le t)).measurable.aemeasurable
  have hX₀c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X₀ t ω := hcadlag.mono fun ω h ↦ by
    simpa only [zero_add] using isCadlag_shift_sub h 0
  have hX₀i : HasIndepIncrements X₀ P := fun n t ht ↦ by
    simpa only [X₀, sub_sub_sub_cancel_right] using hasIndepIncrements_of_hasIndepFutureIncrements hX n t ht
  obtain ⟨Y, b, G, Z, η, hver, hYc, hdec⟩ := exists_isAdditiveDecomposition hX₀m
    (isCadlagInProbability_of_isVersion hX₀m (fun _ ↦ .rfl) hX₀c) hX₀i (.of_forall fun ω ↦ sub_self _)
  have hXY := ae_eq_of_isVersion_of_isCadlag hver hX₀c hYc
  have hdec' : IsAdditiveDecomposition X₀ b G Z η P :=
    { hdec with
      ae_eq := by
        filter_upwards [hXY, hdec.ae_eq] with ω h1 h2 t
        rw [h1, h2]
      ae_eq_jumpMeasure := by
        filter_upwards [hXY, hdec.ae_eq_jumpMeasure] with ω h1 h2
        rw [h2, jumpMeasure, jumpMeasure, funext h1] }
  have hη := hdec'.isExtendedPoissonProcess
  let M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ X t ω - X 0 ω - b t - largeJumpIntegral η t ω
  have hLs : ∀ t, StronglyMeasurable[𝓕 t] (largeJumpIntegral η t) :=
    stronglyMeasurable_largeJumpIntegral_of_adapted h𝓕 hX₀s hX₀c hdec'.ae_eq_jumpMeasure
  have hMs : StronglyAdapted 𝓕 M := fun t ↦ ((hX₀s t).sub stronglyMeasurable_const).sub (hLs t)
  have hG2 : ∀ t, MemLp (G t) 2 P := fun t ↦
    (hdec'.isContinuousGaussianAdditive.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hZL := memLp_and_integral_zero_sub_largeJumpIntegral hη hdec'.isJumpIntensity
    hdec'.isCompensatedJumpIntegral
  have hMe : ∀ t, G t + (fun ω ↦ Z t ω - largeJumpIntegral η t ω) =ᵐ[P] M t := fun t ↦ by
    filter_upwards [hdec'.ae_eq] with ω h
    have h1 : X t ω - X 0 ω = b t + G t ω + Z t ω := h t
    simp only [Pi.add_apply, M, h1]
    abel
  have hM2 : ∀ t, MemLp (M t) 2 P := fun t ↦ ((hG2 t).add (hZL t).1).ae_eq (hMe t)
  have hM0 : ∀ t, ∫ ω, M t ω ∂P = 0 := fun t ↦ by
    rw [← integral_congr_ae (hMe t)]
    refine (integral_add ((hG2 t).integrable one_le_two) ((hZL t).1.integrable one_le_two)).trans ?_
    rw [(hZL t).2, hdec'.isContinuousGaussianAdditive.integral_eq_zero, add_zero]
  refine ⟨b, G, Z, η, M, largeJumpIntegral η, hdec', fun _ _ ↦ rfl, fun t ω ↦ ?_,
    martingale_sub_largeJumpIntegral hX hcadlag hη hdec'.ae_eq_jumpMeasure (fun _ _ ↦ rfl) hMs
      (fun t ↦ (hM2 t).integrable one_le_two) hM0, hM2, ?_, fun t ↦ (hLs t).measurable,
    ae_isCadlag_largeJumpIntegral hη, ae_hasLocallyFiniteVariation_largeJumpIntegral hη⟩
  · simp only [M]
    abel
  · filter_upwards [hX₀c, ae_isCadlag_largeJumpIntegral hη] with ω h1 h2
    exact (h1.fun_sub hdec'.isCadlag_drift).fun_sub h2

end MartingalePart

section Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 16.10 (i) (Jacod): let `X` be a process in `ℝᵈ`, adapted, with
increments after `t` independent of `𝓕 t`, and almost surely right-continuous with left limits. Then
there is a function `b`, right-continuous with left limits, such that `X - b` is a semi-martingale
in `ℝᵈ`: each coordinate is a semi-martingale. By `isVectorSemimartingale_iff_exists_decomposition`,
this means that `X - b` is the sum of a local martingale in `ℝᵈ` and of an adapted process in `ℝᵈ`
of locally finite variation. -/
theorem exists_isVectorSemimartingale_sub (h𝓕 : 𝓕.IsCompleteFor P) (hX : HasIndepFutureIncrements X 𝓕 P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧ IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω - b t) i := by
  obtain ⟨b, G, Z, η, M, L, hdec, hL, hXe, hM, -, hMc, hLa, hLc, hLv⟩ := exists_martingale_add_largeJumps h𝓕 hX hcadlag
  refine ⟨b, hdec.isCadlag_drift, fun i ↦ ?_⟩
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by
    have h1 := hXe 0 ω
    have h2 : L 0 ω = 0 := by simp [hL, largeJumps]
    rw [hdec.drift_zero, h2, add_zero, add_zero] at h1
    simpa using h1
  have hMi : Martingale (fun t ω ↦ M t ω i) 𝓕 P := by
    refine ⟨fun t ↦ π.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), fun s t hst ↦ ?_⟩
    refine (π.comp_condExp_comm (μ := P) (m := 𝓕 s) (hM.integrable t)).symm.trans ?_
    filter_upwards [hM.condExp_ae_eq hst] with ω h
    exact congrArg π h
  have hN : IsLocalMartingale 𝓕 P fun t ω ↦ X 0 ω i + M t ω i := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    · exact (π.continuous.comp_stronglyMeasurable
        ((hX.adapted 0).stronglyMeasurable.mono (𝓕.mono zero_le))).add (hMi.stronglyAdapted t)
    · simpa [stoppedProcess_const_top, hM0] using hMi
  obtain ⟨h1, h2, h3⟩ :=
    Kallenberg.Internal.Semimartingales.isSemimartingale_of_isLocalMartingale_and_linear (P := P) h𝓕
  have h := h3 _ _
    (h1 _ hN (hMc.mono fun ω h ↦ (h.continuous_comp π.continuous).continuous_comp (continuous_const_add (X 0 ω i))))
    (h2 (fun t ω ↦ L t ω i) (fun t ↦ π.continuous.measurable.comp (hLa t))
      (hLc.mono fun ω h ↦ h.continuous_comp π.continuous) (hLv.mono fun ω h ↦ h i)) 1 1
  convert h using 3 with t ω
  change (X t ω - b t) i = _
  rw [hXe t ω]
  simp only [PiLp.sub_apply, PiLp.add_apply]
  ring

end Semimartingales

end Kallenberg.Internal.LevyProcesses
