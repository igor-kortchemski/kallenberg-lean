/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.NaturalProcesses
public import Kallenberg.Internal.Compensator.Rao
public import Kallenberg.Internal.Compensator.ConstantMartingales

/-! # Auxiliary results ([kallenberg2021], 10.12)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.NaturalProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Compensator

section NodeC10Doleans

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma nodePred_le_prod (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace ℝ≥0).prod m := by
  rw [predictable_eq_generateFrom_prod]
  refine MeasurableSpace.generateFrom_le ?_
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact MeasurableSet.prod MeasurableSet.univ (𝓕.le 0 A hA)
  · exact MeasurableSet.prod measurableSet_Ioi (𝓕.le t A hA)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_measurable_uncurry_of_predictable {A : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable 𝓕 A) : Measurable (Function.uncurry A) :=
  hpred.measurable.mono (nodePred_le_prod 𝓕) le_rfl

/-- The terminal value of a non-decreasing process is the supremum over the integers. -/
lemma terminalValue_eq_iSup_natCast {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (ω : Ω) :
    terminalValue A ω = ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
  unfold terminalValue
  refine le_antisymm ?_ ?_
  · refine iSup_le fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (hmono ω hn.le))
  · refine iSup_le fun n => ?_
    exact le_iSup_of_le (n : ℝ≥0) le_rfl

private lemma node_measurable_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hmeas : ∀ t, Measurable (A t)) :
    Measurable (terminalValue A) := by
  have hEq : terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
    funext ω
    exact terminalValue_eq_iSup_natCast hmono ω
  rw [hEq]
  exact Measurable.iSup fun n => (hmeas n).ennreal_ofReal

omit [IsProbabilityMeasure P] in
private lemma node_terminalValue_lt_top_ae {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hmeas : ∀ t, Measurable (A t))
    (hint : HasIntegrableLimit P A) :
    ∀ᵐ ω ∂P, terminalValue A ω < ⊤ :=
  ae_lt_top (node_measurable_terminalValue hmono hmeas) hint.ne

omit [IsProbabilityMeasure P] in
/-- The values of an increasing process with an integrable terminal value are integrable. -/
lemma integrable_of_hasIntegrableLimit {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hzero : ∀ ω, A 0 ω = 0)
    (hmeas : ∀ t, Measurable (A t)) (hint : HasIntegrableLimit P A) (t : ℝ≥0) :
    Integrable (A t) P := by
  have hnonneg : ∀ ω, 0 ≤ A t ω := fun ω => by
    have h := hmono ω (show (0 : ℝ≥0) ≤ t by positivity)
    simpa [hzero ω] using h
  have haesm : AEStronglyMeasurable (A t) P := (hmeas t).aestronglyMeasurable
  have hfin : HasFiniteIntegral (A t) P := by
    rw [HasFiniteIntegral]
    calc
      ∫⁻ ω, ‖A t ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (A t ω) ∂P := by
        congr 1
        funext ω
        exact Real.enorm_eq_ofReal (hnonneg ω)
      _ ≤ ∫⁻ ω, terminalValue A ω ∂P := by
        refine lintegral_mono fun ω => ?_
        exact le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
      _ < ⊤ := hint
  exact ⟨haesm, hfin⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_stoppingTime_finite_measurable
    (τ : {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)}) :
    Measurable τ.1 := by
  refine measurable_of_Iic fun t => ?_
  have heq : τ.1 ⁻¹' Set.Iic t =
      {ω | (τ.1 ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
  rw [heq]
  exact 𝓕.le t _ (τ.2 t)

omit [𝓕.IsRightContinuous] in
private lemma node_submartingale_of_increasing {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    Submartingale A 𝓕 P := by
  have hint_t : ∀ t, Integrable (A t) P := fun t =>
    integrable_of_hasIntegrableLimit hA.mono hA.zero (fun t => (hA.adapted t).mono (𝓕.le t) le_rfl) hint t
  have hstrong : StronglyAdapted 𝓕 A := fun t => (hA.adapted t).stronglyMeasurable
  refine ⟨hstrong, ?_, hint_t⟩
  intro i j hij
  have hle : A i ≤ᵐ[P] A j := Eventually.of_forall fun ω => hA.mono ω hij
  have hmono := condExp_mono (m := 𝓕 i) (hint_t i) (hint_t j) hle
  have hci : P[A i | 𝓕 i] = A i :=
    condExp_of_stronglyMeasurable (𝓕.le i) (hstrong i) (hint_t i)
  filter_upwards [hmono] with ω h1
  rw [congrFun hci ω] at h1
  exact h1

omit [IsProbabilityMeasure P] in
private lemma node_integrable_processLimit {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t => A t ω) (hmeas : ∀ t, Measurable (A t))
    (hint : HasIntegrableLimit P A) :
    Integrable (fun ω => (terminalValue A ω).toReal) P := by
  have hfin := node_terminalValue_lt_top_ae hmono hmeas hint
  have hEq : (fun ω => ENNReal.ofReal ((terminalValue A ω).toReal)) =ᵐ[P] terminalValue A := by
    filter_upwards [hfin] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hne : (∫⁻ ω, ENNReal.ofReal ((terminalValue A ω).toReal) ∂P) ≠ ⊤ := by
    rw [lintegral_congr_ae hEq]
    exact hint.ne
  have hmeasR : Measurable (fun ω => (terminalValue A ω).toReal) :=
    (node_measurable_terminalValue hmono hmeas).ennreal_toReal
  exact (lintegral_ofReal_ne_top_iff_integrable hmeasR.aestronglyMeasurable
    (Eventually.of_forall fun ω => ENNReal.toReal_nonneg)).1 hne

omit [IsProbabilityMeasure P] in
private lemma node_uniformIntegrable_of_norm_le {ι : Type*} {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hg : Integrable g P) (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ‖f i ω‖ ≤ ‖g ω‖) :
    UniformIntegrable f 1 P := by
  have hg_const : UniformIntegrable (fun _ : ι => g) 1 P :=
    uniformIntegrable_const (le_refl (1 : ℝ≥0∞)) (by simp) (memLp_one_iff_integrable.mpr hg)
  refine ⟨?_, ?_⟩
  · refine hg_const.1.ae_mono hf ?_
    intro i
    filter_upwards [hbound i] with ω hω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hω)
  · obtain ⟨C, hC⟩ := hg_const.2
    refine ⟨C, fun i => ?_⟩
    refine (eLpNorm_mono_enorm_ae (hf i) ?_).trans (hC i)
    filter_upwards [hbound i] with ω hω
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hω)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_classD_of_increasing_of_predictable {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A)
    (hpred : IsStronglyPredictable 𝓕 A) : IsClassD 𝓕 P A := by
  refine ⟨node_measurable_uncurry_of_predictable hpred, ?_⟩
  let ι := {τ : Ω → ℝ≥0 // IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)}
  let g : Ω → ℝ := fun ω => (terminalValue A ω).toReal
  have hg : Integrable g P :=
    node_integrable_processLimit hA.mono (fun t => (hA.adapted t).mono (𝓕.le t) le_rfl) hint
  have hpair (i : ι) : Measurable fun ω : Ω => (i.1 ω, ω) :=
    (node_stoppingTime_finite_measurable i).prodMk measurable_id
  have hf : ∀ i : ι, AEStronglyMeasurable (fun ω => A (i.1 ω) ω) P := fun i =>
    ((node_measurable_uncurry_of_predictable hpred).comp (hpair i)).aestronglyMeasurable
  refine node_uniformIntegrable_of_norm_le hg hf ?_
  intro i
  filter_upwards [node_terminalValue_lt_top_ae hA.mono (fun t => (hA.adapted t).mono (𝓕.le t) le_rfl) hint] with ω hfin
  have hnonnegA : 0 ≤ A (i.1 ω) ω := by
    have h := hA.mono ω (show (0 : ℝ≥0) ≤ i.1 ω by positivity)
    simpa [hA.zero ω] using h
  have hle : ENNReal.ofReal (A (i.1 ω) ω) ≤ terminalValue A ω :=
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) (i.1 ω)
  have hAle : A (i.1 ω) ω ≤ g ω :=
    (ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 hle
  rw [Real.norm_eq_abs, abs_of_nonneg hnonnegA, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact hAle

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_eVariationOn_sub_le_of_monotone {a b : ℝ≥0 → ℝ} {Ra Rb : ℝ}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hamono : Monotone a) (hbmono : Monotone b)
    (haR : ∀ t, a t ≤ Ra) (hbR : ∀ t, b t ≤ Rb) :
    eVariationOn (fun t => a t - b t) Set.univ ≤ ENNReal.ofReal (Ra + Rb) := by
  rw [eVariationOn]
  refine iSup_le ?_
  rintro ⟨n, u, hu, _⟩
  have hincA (i : ℕ) : 0 ≤ a (u (i + 1)) - a (u i) :=
    sub_nonneg.mpr (hamono (hu (Nat.le_succ i)))
  have hincB (i : ℕ) : 0 ≤ b (u (i + 1)) - b (u i) :=
    sub_nonneg.mpr (hbmono (hu (Nat.le_succ i)))
  have hterm (i : ℕ) :
      edist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i)) ≤
        ENNReal.ofReal ((a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i))) := by
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (a (u (i + 1)) - b (u (i + 1))) - (a (u i) - b (u i)) =
        (a (u (i + 1)) - a (u i)) - (b (u (i + 1)) - b (u i)) := by ring
    rw [heq]
    calc
      |(a (u (i + 1)) - a (u i)) - (b (u (i + 1)) - b (u i))|
          ≤ |a (u (i + 1)) - a (u i)| + |b (u (i + 1)) - b (u i)| := abs_sub _ _
      _ = (a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i)) := by
        rw [abs_of_nonneg (hincA i), abs_of_nonneg (hincB i)]
  have hsum :
      ∑ i ∈ Finset.range n, edist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i)) ≤
        ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i))) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hnonneg (i : ℕ) :
      0 ≤ (a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i)) :=
    add_nonneg (hincA i) (hincB i)
  calc
    ∑ i ∈ Finset.range n, edist (a (u (i + 1)) - b (u (i + 1))) (a (u i) - b (u i))
        ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i))) := hsum
    _ = ENNReal.ofReal
          (∑ i ∈ Finset.range n,
            ((a (u (i + 1)) - a (u i)) + (b (u (i + 1)) - b (u i)))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)]
    _ = ENNReal.ofReal ((a (u n) - a (u 0)) + (b (u n) - b (u 0))) := by
        congr 1
        rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => a (u i)),
          Finset.sum_range_sub (fun i => b (u i))]
    _ ≤ ENNReal.ofReal (Ra + Rb) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have ha_u0 : 0 ≤ a (u 0) := by
          simpa [ha0] using hamono (show (0 : ℝ≥0) ≤ u 0 by positivity)
        have hb_u0 : 0 ≤ b (u 0) := by
          simpa [hb0] using hbmono (show (0 : ℝ≥0) ≤ u 0 by positivity)
        have hRa : a (u n) ≤ Ra := haR (u n)
        have hRb : b (u n) ≤ Rb := hbR (u n)
        linarith

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_lintegral_eVariationOn_add_le {M A B : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hB : IsIncreasingProcess 𝓕 B)
    (hintA : HasIntegrableLimit P A) (hintB : HasIntegrableLimit P B)
    (hMB : Indistinguishable P A fun t ω => M t ω + B t ω) :
    ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P < ⊤ := by
  have hAmeas : ∀ t, Measurable (A t) := fun t => (hA.adapted t).mono (𝓕.le t) le_rfl
  have hBmeas : ∀ t, Measurable (B t) := fun t => (hB.adapted t).mono (𝓕.le t) le_rfl
  have hfinA := node_terminalValue_lt_top_ae hA.mono hAmeas hintA
  have hfinB := node_terminalValue_lt_top_ae hB.mono hBmeas hintB
  have hpoint : ∀ᵐ ω ∂P,
      eVariationOn (fun t => M t ω) Set.univ ≤ terminalValue A ω + terminalValue B ω := by
    filter_upwards [hfinA, hfinB, hMB] with ω hfinAω hfinBω hMBω
    have hfun : (fun t => M t ω) = fun t => A t ω - B t ω := by
      funext t
      have ht := hMBω t
      linarith
    rw [hfun]
    have hbound := node_eVariationOn_sub_le_of_monotone (Ra := (terminalValue A ω).toReal)
      (Rb := (terminalValue B ω).toReal) (hA.zero ω) (hB.zero ω) (hA.mono ω) (hB.mono ω)
      (fun t => (ENNReal.ofReal_le_iff_le_toReal hfinAω.ne).1
        (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t))
      (fun t => (ENNReal.ofReal_le_iff_le_toReal hfinBω.ne).1
        (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (B s ω)) t))
    have hEq : ENNReal.ofReal ((terminalValue A ω).toReal + (terminalValue B ω).toReal) =
        terminalValue A ω + terminalValue B ω := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfinAω.ne, ENNReal.ofReal_toReal hfinBω.ne]
    simpa only [hEq] using hbound
  have hle : (∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P) ≤
      ∫⁻ ω, (terminalValue A ω + terminalValue B ω) ∂P :=
    lintegral_mono_ae hpoint
  rw [lintegral_add_left (node_measurable_terminalValue hA.mono hAmeas)] at hle
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hintA, hintB⟩)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_isNatural_of_indistinguishable {A B : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hintA : HasIntegrableLimit P A)
    (hB : IsNatural 𝓕 P B) (hAB : Indistinguishable P A B) :
    IsNatural 𝓕 P A := by
  refine ⟨hA, hintA, fun N hN => ?_⟩
  have hEq : ∀ᵐ ω ∂P,
      stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A ω =
        stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) B ω := by
    filter_upwards [hAB] with ω hω
    have hpath : (fun t : ℝ≥0 => A t ω) = fun t : ℝ≥0 => B t ω := funext hω
    simp only [stieltjesIntegral, hpath]
  calc
    ∫ ω, stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) A ω ∂P
        = ∫ ω, stieltjesIntegral (fun t ω => pathJump (fun s => N s ω) t) B ω ∂P :=
          integral_congr_ae hEq
    _ = 0 := hB.integral_jump_eq_zero N hN

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_isStronglyPredictable_sub {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hY : IsStronglyPredictable 𝓕 Y) :
    IsStronglyPredictable 𝓕 (fun t ω => X t ω - Y t ω) := by
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry fun t ω => X t ω - Y t ω)
  have hfun : (Function.uncurry fun t ω => X t ω - Y t ω) =
      Function.uncurry X - Function.uncurry Y := by
    funext p
    rfl
  rw [hfun]
  exact hX.sub hY

/-- [kallenberg2021], Theorem 10.12, in the direction using Lemma 10.10 as a hypothesis:
an integrable increasing process is natural iff it is predictable. -/
theorem isNatural_iff_isStronglyPredictable_of_natural (h𝓕 : 𝓕.IsCompleteFor P)
    (h1010 : ∀ B : ℝ≥0 → Ω → ℝ, IsNatural 𝓕 P B → IsStronglyPredictable 𝓕 B)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A := by
  constructor
  · intro hNat
    exact h1010 A hNat
  · intro hpred
    have hsub : Submartingale A 𝓕 P :=
      node_submartingale_of_increasing hA hint
    have hrcA : ∀ᵐ ω ∂P, IsRightContinuous fun t => A t ω :=
      Eventually.of_forall hA.isRightContinuous
    have hD : IsClassD 𝓕 P A :=
      node_classD_of_increasing_of_predictable hA hint hpred
    obtain ⟨M, B, hM_mart, _, hM_cad, hB_nat, h_indist⟩ :=
      exists_martingale_add_isNatural h𝓕 hsub hrcA hD
    have hpredB : IsStronglyPredictable 𝓕 B := h1010 B hB_nat
    have hpred_sub : IsStronglyPredictable 𝓕 (fun t ω => A t ω - B t ω) :=
      node_isStronglyPredictable_sub hpred hpredB
    have hM_indist_sub : Indistinguishable P M (fun t ω => A t ω - B t ω) := by
      filter_upwards [h_indist] with ω hω
      intro t
      have ht := hω t
      linarith
    have hrcM : ∀ ω, IsRightContinuous fun t => M t ω :=
      fun ω => (hM_cad ω).isRightContinuous
    have hpredM : IsStronglyPredictable 𝓕 M :=
      isStronglyPredictable_of_indistinguishable h𝓕 hpred_sub hM_indist_sub hrcM
    have hvarM : (∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P) < ⊤ :=
      node_lintegral_eVariationOn_add_le hA hB_nat.isIncreasingProcess hint
        hB_nat.hasIntegrableLimit h_indist
    have hM_const : ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω :=
      ae_const_of_isStronglyPredictable h𝓕 hM_mart (Eventually.of_forall hrcM) hvarM hpredM
    have hAB : Indistinguishable P A B := by
      filter_upwards [h_indist, hM_const] with ω hω hconst
      intro t
      have hM0 : M 0 ω = 0 := by
        have h0 := hω 0
        rw [hA.zero ω, hB_nat.isIncreasingProcess.zero ω] at h0
        linarith
      calc
        A t ω = M t ω + B t ω := hω t
        _ = M 0 ω + B t ω := by rw [hconst t]
        _ = B t ω := by rw [hM0, zero_add]
    exact node_isNatural_of_indistinguishable hA hint hB_nat hAB

end NodeC10Doleans

section Final

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 10.12: an integrable increasing process is natural iff it is
predictable. -/
theorem isNatural_iff_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    IsNatural 𝓕 P A ↔ IsStronglyPredictable 𝓕 A :=
  isNatural_iff_isStronglyPredictable_of_natural h𝓕 (fun _ ↦ isStronglyPredictable_of_isNatural h𝓕) hA hint

end Final

end Kallenberg.Internal.Compensator
