/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.IntegralInProbability
public import Kallenberg.Internal.PointProcesses.PoissonIntegralCriteria
public import Kallenberg.Internal.PointProcesses.PoissonMoments
public import Kallenberg.Internal.PointProcesses.SymmetrizedIntegral
public import Kallenberg.Internal.PointProcesses.SymmetrizedIntegralBounds
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # CompensatedIntegral

Convergence in probability and tightness estimates for compensated elementary Poisson integrals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma iIndepFun_fst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i : ι, MeasurableSpace (β i)] {X : ∀ i : ι, Ω → β i} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P) : iIndepFun (fun (i : ι) (p : Ω × Ω) => X i p.1) (P.prod P) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map] at h ⊢
  let F : Ω → ∀ i, β i := fun ω i => X i ω
  have hF : Measurable F := measurable_pi_iff.2 hX
  calc
    (P.prod P).map (fun (p : Ω × Ω) (i : ι) => X i p.1) = (P.prod P).map (F ∘ Prod.fst) := rfl
    _ = P.map F := by rw [← Measure.map_map hF measurable_fst, measurePreserving_fst.map_eq]
    _ = Measure.pi (fun i => P.map (X i)) := h
    _ = Measure.pi (fun i => (P.prod P).map (fun p => X i p.1)) := by
      apply congrArg (fun G : ∀ i, Measure (β i) => Measure.pi G)
      funext i
      change P.map (X i) = (P.prod P).map (X i ∘ Prod.fst)
      rw [← Measure.map_map (hX i) measurable_fst, measurePreserving_fst.map_eq]
  · intro i
    exact (hX i).comp measurable_fst |>.aemeasurable
  · exact fun i => (hX i).aemeasurable

private lemma iIndepFun_snd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i : ι, MeasurableSpace (β i)] {X : ∀ i : ι, Ω → β i} (hX : ∀ i, Measurable (X i))
    (h : iIndepFun X P) : iIndepFun (fun (i : ι) (p : Ω × Ω) => X i p.2) (P.prod P) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map] at h ⊢
  let F : Ω → ∀ i, β i := fun ω i => X i ω
  have hF : Measurable F := measurable_pi_iff.2 hX
  calc
    (P.prod P).map (fun (p : Ω × Ω) (i : ι) => X i p.2) = (P.prod P).map (F ∘ Prod.snd) := rfl
    _ = P.map F := by rw [← Measure.map_map hF measurable_snd, measurePreserving_snd.map_eq]
    _ = Measure.pi (fun i => P.map (X i)) := h
    _ = Measure.pi (fun i => (P.prod P).map (fun p => X i p.2)) := by
      apply congrArg (fun G : ∀ i, Measure (β i) => Measure.pi G)
      funext i
      change P.map (X i) = (P.prod P).map (X i ∘ Prod.snd)
      rw [← Measure.map_map (hX i) measurable_snd, measurePreserving_snd.map_eq]
  · intro i
    exact (hX i).comp measurable_snd |>.aemeasurable
  · exact fun i => (hX i).aemeasurable

private lemma isPoissonProcess_fst {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) : IsPoissonProcess (fun p : Ω × Ω => ξ p.1) μ (P.prod P) := by
  refine ⟨hξ.measurable.comp measurable_fst, hξ.sigmaFinite, ?_, ?_⟩
  · intro B hB hfin
    simpa only [Function.comp_def] using
      (hξ.hasLaw_apply B hB hfin).comp measurePreserving_fst.hasLaw
  · intro n B hBm hfin hdisj
    apply iIndepFun_fst (fun i => (Measure.measurable_coe (hBm i)).comp hξ.measurable)
    exact hξ.iIndepFun_apply n B hBm hfin hdisj

private lemma isPoissonProcess_snd {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) : IsPoissonProcess (fun p : Ω × Ω => ξ p.2) μ (P.prod P) := by
  refine ⟨hξ.measurable.comp measurable_snd, hξ.sigmaFinite, ?_, ?_⟩
  · intro B hB hfin
    simpa only [Function.comp_def] using
      (hξ.hasLaw_apply B hB hfin).comp measurePreserving_snd.hasLaw
  · intro n B hBm hfin hdisj
    apply iIndepFun_snd (fun i => (Measure.measurable_coe (hBm i)).comp hξ.measurable)
    exact hξ.iIndepFun_apply n B hBm hfin hdisj

private lemma lintegral_min_sq_lt_top_of_isTightMeasureSet_compensated {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f)
    (ht : IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ => μ) f P)) :
    ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let Q : Measure (Ω × Ω) := P.prod P
  let Ξ : Ω × Ω → Measure S := fun p => ξ p.1
  let Θ : Ω × Ω → Measure S := fun p => ξ p.2
  have hΞ : IsPoissonProcess Ξ μ Q := isPoissonProcess_fst hξ
  have hΘ : IsPoissonProcess Θ μ Q := isPoissonProcess_snd hξ
  have hind : IndepFun Ξ Θ Q := indepFun_prod hξ.measurable hξ.measurable
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hξ.measurable measurable_const hξb hμb] at ht
  apply lintegral_min_sq_lt_top_of_isTightMeasureSet_symmetrized hΞ hΘ hind hf
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hΞ.measurable hΘ.measurable
    (ae_isBoundedlyFinite_of_isPoissonProcess hΞ) (ae_isBoundedlyFinite_of_isPoissonProcess hΘ)]
  intro ε hε
  obtain ⟨M, hM⟩ := ht (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
  refine ⟨2 * M, fun g hg => ?_⟩
  let U : Ω → ℝ := elementaryIntegral ξ (fun _ => μ) g
  let Z : Ω × Ω → ℝ := elementaryIntegral Ξ Θ g
  have hU : AEMeasurable U P :=
    (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb hμb hg).1
  have hA : MeasurableSet {x : ℝ | M < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have hUfst : AEMeasurable U (Q.map Prod.fst) := by
    rw [measurePreserving_fst.map_eq]
    exact hU
  have hmap₁ : Q ((U ∘ Prod.fst) ⁻¹' {x | M < |x|}) = P (U ⁻¹' {x | M < |x|}) := by
    calc
      _ = Q.map (U ∘ Prod.fst) {x | M < |x|} :=
        (Measure.map_apply_of_aemeasurable (hUfst.comp_aemeasurable measurable_fst.aemeasurable)
          hA).symm
      _ = P.map U {x | M < |x|} := by
        rw [← hUfst.map_map_of_aemeasurable measurable_fst.aemeasurable, measurePreserving_fst.map_eq]
      _ = _ := Measure.map_apply_of_aemeasurable hU hA
  have hUsnd : AEMeasurable U (Q.map Prod.snd) := by
    rw [measurePreserving_snd.map_eq]
    exact hU
  have hmap₂ : Q ((U ∘ Prod.snd) ⁻¹' {x | M < |x|}) = P (U ⁻¹' {x | M < |x|}) := by
    calc
      _ = Q.map (U ∘ Prod.snd) {x | M < |x|} :=
        (Measure.map_apply_of_aemeasurable (hUsnd.comp_aemeasurable measurable_snd.aemeasurable)
          hA).symm
      _ = P.map U {x | M < |x|} := by
        rw [← hUsnd.map_map_of_aemeasurable measurable_snd.aemeasurable, measurePreserving_snd.map_eq]
      _ = _ := Measure.map_apply_of_aemeasurable hU hA
  have hsub : {p | 2 * M < |Z p|} ⊆
      (U ∘ Prod.fst) ⁻¹' {x | M < |x|} ∪ (U ∘ Prod.snd) ⁻¹' {x | M < |x|} := by
    intro p hp
    by_cases h₁ : p ∈ (U ∘ Prod.fst) ⁻¹' {x | M < |x|}
    · exact Or.inl h₁
    · apply Or.inr
      by_contra h₂
      have h₁' : |U p.1| ≤ M := le_of_not_gt h₁
      have h₂' : |U p.2| ≤ M := le_of_not_gt h₂
      have heq : Z p = U p.1 - U p.2 := by
        let a : ℝ := ∫ s, g s ∂ξ p.1
        let b : ℝ := ∫ s, g s ∂ξ p.2
        let c : ℝ := ∫ s, g s ∂μ
        change a - b = (a - c) - (b - c)
        abel
      change 2 * M < |Z p| at hp
      rw [heq] at hp
      have htri : |U p.1 - U p.2| ≤ |U p.1| + |U p.2| := abs_sub _ _
      linarith
  calc
    Q {p | 2 * M < |Z p|} ≤ Q ((U ∘ Prod.fst) ⁻¹' {x | M < |x|} ∪
        (U ∘ Prod.snd) ⁻¹' {x | M < |x|}) := measure_mono hsub
    _ ≤ Q ((U ∘ Prod.fst) ⁻¹' {x | M < |x|}) + Q ((U ∘ Prod.snd) ⁻¹' {x | M < |x|}) :=
      measure_union_le _ _
    _ = P {ω | M < |U ω|} + P {ω | M < |U ω|} := by rw [hmap₁, hmap₂]; rfl
    _ ≤ ε / 2 + ε / 2 := add_le_add (hM g hg) (hM g hg)
    _ = ε := ENNReal.add_halves ε

private lemma lintegral_lt_top_of_isTightMeasureSet_compensated_nonneg {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f F : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hF : Measurable F)
    (hF0 : ∀ s, 0 ≤ F s) (hFle : ∀ s, |F s| ≤ |f s|)
    (hint : ∀ᵐ ω ∂P, Integrable F (ξ ω))
    (ht : IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ => μ) f P)) :
    ∫⁻ s, ENNReal.ofReal (F s) ∂μ < ∞ := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  let g : ℕ → S → ℝ := truncatedFunction F
  let X : Ω → ℝ := fun ω => ∫ s, F s ∂ξ ω
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  have hX : AEMeasurable X P := (hasIntegralInProbability_of_ae_integrable hξ hF hint).aemeasurable
  obtain ⟨M₀, hM₀⟩ := exists_abs_tail_le hX (ε := 1 / 4) (by norm_num)
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hξ.measurable measurable_const hξb hμb] at ht
  obtain ⟨M, hM⟩ := ht (1 / 4) (by norm_num)
  have hg (n : ℕ) : IsElementaryAbsLE f (g n) := by
    have h := isElementaryAbsLE_truncatedFunction hF n
    exact IsElementaryAbsLE.mono h hFle
  have hg0 (n : ℕ) (s : S) : 0 ≤ g n s := truncatedFunction_nonneg hF0 n s
  have hgF (n : ℕ) (s : S) : g n s ≤ F s := by
    by_cases hs : s ∈ truncSet F n
    · simp [g, truncatedFunction, Set.indicator_of_mem hs]
    · simp [g, truncatedFunction, Set.indicator_of_notMem hs, hF0 s]
  have hpoint (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ (∫ s, g n s ∂ξ ω) ∧ (∫ s, g n s ∂ξ ω) ≤ X ω := by
    have hi := (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb hμb (hg n)).2
    filter_upwards [hi, hint] with ω hω hFω
    exact ⟨integral_nonneg (hg0 n), integral_mono hω.1 hFω (hgF n)⟩
  have hbound (n : ℕ) : (∫ s, g n s ∂μ) ≤ M + M₀ := by
    by_contra hn
    have hμ : M + M₀ < ∫ s, g n s ∂μ := lt_of_not_ge hn
    let Bc : Set Ω := {ω | M < |elementaryIntegral ξ (fun _ => μ) (g n) ω|}
    let Bx : Set Ω := {ω | M₀ < |X ω|}
    have hcover : ∀ᵐ ω ∂P, ω ∈ Bc ∪ Bx := by
      filter_upwards [hpoint n] with ω hω
      by_cases hc : ω ∈ Bc
      · exact Or.inl hc
      · apply Or.inr
        by_contra hx
        have hc' : |elementaryIntegral ξ (fun _ => μ) (g n) ω| ≤ M := le_of_not_gt hc
        have hx' : |X ω| ≤ M₀ := le_of_not_gt hx
        have hle : (∫ s, g n s ∂ξ ω) ≤ X ω := hω.2
        have hXle : X ω ≤ M₀ := (le_abs_self _).trans hx'
        have hZ : (∫ s, g n s ∂ξ ω) - (∫ s, g n s ∂μ) ≤ M :=
          (le_abs_self _).trans hc'
        change (∫ s, g n s ∂ξ ω) - (∫ s, g n s ∂μ) ≤ M at hZ
        have hZlow : -M ≤ (∫ s, g n s ∂ξ ω) - (∫ s, g n s ∂μ) := by
          have h := (neg_le_neg hc').trans (neg_abs_le (elementaryIntegral ξ (fun _ => μ) (g n) ω))
          change -M ≤ (∫ s, g n s ∂ξ ω) - (∫ s, g n s ∂μ)
          exact h
        nlinarith [hμ, hZ, hZlow, hle, hXle]
    have hcover' : Set.univ ≤ᵐ[P] Bc ∪ Bx := hcover.mono fun _ h _ => h
    have hprob : (1 : ℝ≥0∞) ≤ P (Bc ∪ Bx) := by
      have h := measure_mono_ae hcover'
      simpa using h
    have hle : P (Bc ∪ Bx) ≤ 1 / 4 + 1 / 4 :=
      (measure_union_le _ _).trans (add_le_add (hM (g n) (hg n)) hM₀)
    have hprob' : P (Bc ∪ Bx) = 1 := le_antisymm prob_le_one hprob
    rw [hprob'] at hle
    have hhalf : (1 / 4 : ℝ≥0∞) + 1 / 4 = 1 / 2 := by
      rw [ENNReal.div_add_div_same, ← two_mul]
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      exact ENNReal.mul_div_mul_left (c := 2) (1 : ℝ≥0∞) 2 (by norm_num) (by norm_num)
    rw [hhalf] at hle
    exact (by norm_num : ¬(1 : ℝ≥0∞) ≤ 1 / 2) hle
  have hboundE (n : ℕ) : (∫⁻ s, ENNReal.ofReal (g n s) ∂μ) ≤ ENNReal.ofReal (M + M₀) := by
    have hi : Integrable (g n) μ := integrable_of_isElementaryAbsLE (μ := μ) ‹_› (hg n)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (hg0 n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have hm (n : ℕ) : Measurable (fun s => ENNReal.ofReal (g n s)) :=
    ENNReal.measurable_ofReal.comp (hg n).measurable
  have hmono : Monotone (fun n s => ENNReal.ofReal (g n s)) := by
    intro m n hmn s
    exact ENNReal.ofReal_le_ofReal (monotone_truncatedFunction hF0 hmn s)
  have hsup : (⨆ n, ∫⁻ s, ENNReal.ofReal (g n s) ∂μ) = ∫⁻ s, ENNReal.ofReal (F s) ∂μ := by
    rw [← lintegral_iSup hm hmono]
    congr 1
    funext s
    apply tendsto_nhds_unique (tendsto_atTop_iSup (fun m n hmn => hmono hmn s))
    exact ENNReal.tendsto_ofReal (tendsto_truncatedFunction F s)
  rw [← hsup]
  exact (iSup_le hboundE).trans_lt ENNReal.ofReal_lt_top

private lemma eLpNorm_compensated_elementary_sq {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f g : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) (hg : IsElementaryAbsLE f g) :
    eLpNorm (elementaryIntegral ξ (fun _ => μ) g) 2 P ^ (2 : ℕ) =
      ENNReal.ofReal (∫ s, g s ^ 2 ∂μ) := by
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  have hZ := (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb hμb hg).1
  have hs := integral_sq_compensated_elementary hξ hg
  change MemLp (elementaryIntegral ξ (fun _ => μ) g) 2 P ∧
    (∫ ω, (elementaryIntegral ξ (fun _ => μ) g ω) ^ 2 ∂P) = ∫ s, g s ^ 2 ∂μ at hs
  rw [eLpNorm_two_sq_eq_lintegral_ofReal_sq hZ, ← ofReal_integral_eq_lintegral_ofReal hs.1.integrable_sq
    (Filter.Eventually.of_forall fun ω => sq_nonneg (elementaryIntegral ξ (fun _ => μ) g ω))]
  exact congrArg ENNReal.ofReal hs.2

private lemma cauchySeq_compensated_toLp {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite] {f : S → ℝ}
    (hξ : IsPoissonProcess ξ μ P) {v : ℕ → S → ℝ} (hv : ∀ n, IsElementaryAbsLE f (v n))
    (hD : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ L : ℕ → Lp ℝ 2 P, CauchySeq L ∧
      ∀ n, (L n : Ω → ℝ) =ᵐ[P] elementaryIntegral ξ (fun _ => μ) (v n) := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  have hmem (n : ℕ) : MemLp (elementaryIntegral ξ (fun _ => μ) (v n)) 2 P := by
    change MemLp (fun ω => (∫ s, v n s ∂ξ ω) - ∫ s, v n s ∂μ) 2 P
    exact (integral_sq_compensated_elementary hξ (hv n)).1
  let L : ℕ → Lp ℝ 2 P := fun n => (hmem n).toLp _
  have hL (n : ℕ) : (L n : Ω → ℝ) =ᵐ[P] elementaryIntegral ξ (fun _ => μ) (v n) :=
    (hmem n).coeFn_toLp
  refine ⟨L, ?_, hL⟩
  apply cauchySeq_iff_tendsto_dist_atTop_0.2
  have hdist (p : ℕ × ℕ) : dist (L p.1) (L p.2) ^ 2 ≤ ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ := by
    have hcoe : ((L p.1 : Ω → ℝ) - (L p.2 : Ω → ℝ)) =ᵐ[P]
        elementaryIntegral ξ (fun _ => μ) (v p.1) - elementaryIntegral ξ (fun _ => μ) (v p.2) :=
      (hL p.1).sub (hL p.2)
    have hsub := elementaryIntegral_sub hξ.measurable measurable_const hξb hμb (hv p.1) (hv p.2)
    have heq : eLpNorm ((L p.1 : Ω → ℝ) - (L p.2 : Ω → ℝ)) 2 P =
        eLpNorm (elementaryIntegral ξ (fun _ => μ) (v p.1 - v p.2)) 2 P := by
      apply eLpNorm_congr_ae
      exact hcoe.trans (hsub.mono fun ω hω => hω.symm)
    have hb := eLpNorm_compensated_elementary_sq hξ (isElementaryAbsLE_sub (hv p.1) (hv p.2))
    rw [Lp.dist_def, ← ENNReal.toReal_pow, heq, hb]
    have h0 : 0 ≤ ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ := integral_nonneg fun s => sq_nonneg _
    simp only [Pi.sub_apply]
    exact (ENNReal.toReal_ofReal h0).le
  have hsq : Tendsto (fun p : ℕ × ℕ => dist (L p.1) (L p.2) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun p => sq_nonneg _) hdist hD
  have ht := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using ht

/-- If `∫ min (f²) |f| dμ < ∞`, then the compensated elementary integrals of `f` converge in
probability. -/
lemma existsIntegralInProbability_compensated_of_lintegral_min_sq_abs {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f)
    (hmin : ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) |f s|) ∂μ < ∞) :
    ExistsIntegralInProbability ξ (fun _ => μ) f P := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have hμb : ∀ᵐ ω ∂P, μ.IsBoundedlyFinite := Filter.Eventually.of_forall fun _ => ‹_›
  rw [existsIntegralInProbability_iff_forall_exists hξ.measurable measurable_const hξb hμb hf]
  intro u hu
  let B : Set S := {s | |f s| ≤ 1}
  let f₀ : S → ℝ := B.indicator f
  let f₁ : S → ℝ := Bᶜ.indicator f
  let v : ℕ → S → ℝ := fun n => B.indicator (u n)
  let w : ℕ → S → ℝ := fun n => Bᶜ.indicator (u n)
  have hB : MeasurableSet B := measurableSet_le (by simpa only [Real.norm_eq_abs] using hf.norm) measurable_const
  have hv (n : ℕ) : IsElementaryAbsLE f₀ (v n) := isElementaryAbsLE_indicator hB (hu.isElementaryAbsLE n)
  have hw (n : ℕ) : IsElementaryAbsLE f₁ (w n) := isElementaryAbsLE_indicator hB.compl (hu.isElementaryAbsLE n)
  have hvA : IsElementaryApprox f₀ v := isElementaryApprox_indicator hB hu
  have hwA : IsElementaryApprox f₁ w := isElementaryApprox_indicator hB.compl hu
  have hf₀ : Measurable f₀ := hf.indicator hB
  have hf₁ : Measurable f₁ := hf.indicator hB.compl
  have hf₀sq : Integrable (fun s => f₀ s ^ 2) μ := by
    apply integrable_of_lintegral_toNNReal_abs_lt_top (hf₀.pow_const 2)
    have hle : (∫⁻ s, (Real.toNNReal |f₀ s ^ 2| : ℝ≥0∞) ∂μ) ≤
        ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) |f s|) ∂μ := by
      apply lintegral_mono
      intro s
      change (Real.toNNReal |f₀ s ^ 2| : ℝ≥0∞) ≤ ENNReal.ofReal (min (f s ^ 2) |f s|)
      rw [abs_of_nonneg (sq_nonneg (f₀ s))]
      apply ENNReal.ofReal_le_ofReal
      by_cases hs : s ∈ B
      · have hs' : |f s| ≤ 1 := hs
        have hsq : f s ^ 2 ≤ |f s| := by
          calc
            f s ^ 2 = |f s| * |f s| := by rw [← sq_abs]; ring
            _ ≤ 1 * |f s| := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
            _ = |f s| := one_mul _
        simp [f₀, Set.indicator_of_mem hs, min_eq_left hsq]
      · have hs' : f₀ s = 0 := by simp [f₀, Set.indicator_of_notMem hs]
        simp [hs', sq_nonneg, abs_nonneg]
    exact hle.trans_lt hmin
  have hEpoint (s : S) : Tendsto (fun n => (v n s - f₀ s) ^ 2) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => f₀ s) atTop (𝓝 (f₀ s)) := tendsto_const_nhds
    have h0 : Tendsto (fun n => v n s - f₀ s) atTop (𝓝 0) := by
      simpa only [sub_self] using (hvA.tendsto s).sub hc
    simpa only [pow_two, zero_mul] using h0.mul h0
  have hEbound (n : ℕ) (s : S) : (v n s - f₀ s) ^ 2 ≤ 4 * f₀ s ^ 2 := by
    have habs : |v n s - f₀ s| ≤ |f₀ s| + |f₀ s| :=
      (abs_sub _ _).trans (add_le_add ((hv n).abs_le_abs s) le_rfl)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : (0 : ℝ) ≤ |f₀ s| + |f₀ s|)).2 habs
    calc
      _ = |v n s - f₀ s| ^ 2 := (sq_abs _).symm
      _ ≤ (|f₀ s| + |f₀ s|) ^ 2 := hsq
      _ = 4 * f₀ s ^ 2 := by ring_nf; rw [sq_abs]
  have hE : Tendsto (fun n => ∫ s, (v n s - f₀ s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun s => 4 * f₀ s ^ 2)
      (fun n => (((hv n).measurable.sub hf₀).pow_const 2).aestronglyMeasurable)
      (hf₀sq.const_mul 4) (fun n => Filter.Eventually.of_forall fun s => by
        change |(v n s - f₀ s) ^ 2| ≤ 4 * f₀ s ^ 2
        rw [abs_of_nonneg (sq_nonneg (v n s - f₀ s))]
        exact hEbound n s)
      (Filter.Eventually.of_forall hEpoint)
    simpa using h
  have hInt (n : ℕ) : Integrable (fun s => (v n s - f₀ s) ^ 2) μ := by
    apply integrable_of_lintegral_toNNReal_abs_lt_top (f := fun s => (v n s - f₀ s) ^ 2)
      (((hv n).measurable.sub hf₀).pow_const 2)
    have hle : (∫⁻ s, (Real.toNNReal |(v n s - f₀ s) ^ 2| : ℝ≥0∞) ∂μ) ≤
        ∫⁻ s, ENNReal.ofReal (4 * f₀ s ^ 2) ∂μ := by
      apply lintegral_mono
      intro s
      change (Real.toNNReal |(v n s - f₀ s) ^ 2| : ℝ≥0∞) ≤ ENNReal.ofReal (4 * f₀ s ^ 2)
      rw [abs_of_nonneg (sq_nonneg (v n s - f₀ s))]
      exact ENNReal.ofReal_le_ofReal (hEbound n s)
    exact hle.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf₀sq.const_mul 4)
        (Filter.Eventually.of_forall fun s => by positivity)]
      exact ENNReal.ofReal_lt_top)
  have hD : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpoint (p : ℕ × ℕ) (s : S) : (v p.1 s - v p.2 s) ^ 2 ≤
        2 * (v p.1 s - f₀ s) ^ 2 + 2 * (v p.2 s - f₀ s) ^ 2 := by
      nlinarith [sq_nonneg (v p.1 s + v p.2 s - 2 * f₀ s)]
    have hdiff (p : ℕ × ℕ) : Integrable (fun s => (v p.1 s - v p.2 s) ^ 2) μ := by
      have hmem₁ : MemLp (fun s => v p.1 s - f₀ s) 2 μ :=
        (memLp_two_iff_integrable_sq (((hv p.1).measurable.sub hf₀).aestronglyMeasurable)).2 (hInt p.1)
      have hmem₂ : MemLp (fun s => v p.2 s - f₀ s) 2 μ :=
        (memLp_two_iff_integrable_sq (((hv p.2).measurable.sub hf₀).aestronglyMeasurable)).2 (hInt p.2)
      have h := (hmem₁.sub hmem₂).integrable_sq
      convert h using 1
      funext s
      change (v p.1 s - v p.2 s) ^ 2 = ((v p.1 s - f₀ s) - (v p.2 s - f₀ s)) ^ 2
      congr 1
      ring
    have hbound (p : ℕ × ℕ) : (∫ s, (v p.1 s - v p.2 s) ^ 2 ∂μ) ≤
        2 * (∫ s, (v p.1 s - f₀ s) ^ 2 ∂μ) + 2 * ∫ s, (v p.2 s - f₀ s) ^ 2 ∂μ := by
      calc
        _ ≤ ∫ s, (2 * (v p.1 s - f₀ s) ^ 2 + 2 * (v p.2 s - f₀ s) ^ 2) ∂μ :=
          integral_mono (hdiff p) (((hInt p.1).const_mul 2).add ((hInt p.2).const_mul 2)) (hpoint p)
        _ = _ := by
          rw [integral_add ((hInt p.1).const_mul 2) ((hInt p.2).const_mul 2),
            integral_const_mul, integral_const_mul]
    apply squeeze_zero (fun p => integral_nonneg fun s => sq_nonneg _) hbound
    rw [← prod_atTop_atTop_eq]
    have h₁ : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.1 s - f₀ s) ^ 2 ∂μ)
        (atTop ×ˢ atTop) (𝓝 0) := hE.comp tendsto_fst
    have h₂ : Tendsto (fun p : ℕ × ℕ => ∫ s, (v p.2 s - f₀ s) ^ 2 ∂μ)
        (atTop ×ˢ atTop) (𝓝 0) := hE.comp tendsto_snd
    simpa using (h₁.const_mul 2).add (h₂.const_mul 2)
  obtain ⟨L, hLc, hL⟩ := cauchySeq_compensated_toLp hξ hv hD
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete hLc
  have hWnorm := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hW
  have hsmall₀ : TendstoInMeasure P (fun n => (L n : Ω → ℝ)) atTop (W : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hWnorm
  have hsmall : TendstoInMeasure P (fun n => elementaryIntegral ξ (fun _ => μ) (v n)) atTop (W : Ω → ℝ) :=
    hsmall₀.congr_left hL
  have hmin₁ : (∫⁻ s, ENNReal.ofReal (min |f₁ s| 1) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hmin
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc, sq_nonneg]
    · have hs' : 1 < |f s| := lt_of_not_ge hs
      have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc, hs'.le]
  have hintξ : ∀ᵐ ω ∂P, Integrable f₁ (ξ ω) :=
    (ae_integrable_iff_lintegral_min_abs_lt_top hξ hf₁).2 hmin₁
  have hintμ : Integrable f₁ μ := by
    apply integrable_of_lintegral_toNNReal_abs_lt_top hf₁
    apply lt_of_le_of_lt _ hmin
    apply lintegral_mono
    intro s
    change ENNReal.ofReal |f₁ s| ≤ ENNReal.ofReal (min (f s ^ 2) |f s|)
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc]
    · have hs' : 1 < |f s| := lt_of_not_ge hs
      have hsq : |f s| ≤ f s ^ 2 := by
        calc
          |f s| = 1 * |f s| := (one_mul _).symm
          _ ≤ |f s| * |f s| := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg _)
          _ = f s ^ 2 := by rw [← sq_abs]; ring
      have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc, min_eq_right hsq]
  let Y : Ω → ℝ := fun ω => (∫ s, f₁ s ∂ξ ω) - ∫ s, f₁ s ∂μ
  have hYlim : ∀ᵐ ω ∂P, Tendsto (fun n => elementaryIntegral ξ (fun _ => μ) (w n) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hintξ] with ω hω
    exact (tendsto_integral_of_isElementaryApprox_of_integrable hω hwA).sub
      (tendsto_integral_of_isElementaryApprox_of_integrable hintμ hwA)
  have hwm (n : ℕ) : AEMeasurable (elementaryIntegral ξ (fun _ => μ) (w n)) P :=
    (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb hμb (hw n)).1
  have hlarge : TendstoInMeasure P (fun n => elementaryIntegral ξ (fun _ => μ) (w n)) atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hwm n).aestronglyMeasurable) hYlim
  have hadd := tendstoInMeasure_add_real hsmall hlarge
  have huv (n : ℕ) : v n + w n = u n := by
    funext s
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [v, w, Set.indicator_of_mem hs, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simp [v, w, Set.indicator_of_notMem hs, Set.indicator_of_mem hsc]
  have hvF (n : ℕ) : IsElementaryAbsLE f (v n) := by
    apply IsElementaryAbsLE.mono (hv n)
    intro s
    by_cases hs : s ∈ B
    · simp [f₀, Set.indicator_of_mem hs]
    · simp [f₀, Set.indicator_of_notMem hs]
  have hwF (n : ℕ) : IsElementaryAbsLE f (w n) := by
    apply IsElementaryAbsLE.mono (hw n)
    intro s
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc]
  refine ⟨(W : Ω → ℝ) + Y, ?_⟩
  apply hadd.congr_left
  intro n
  have he := elementaryIntegral_add hξ.measurable measurable_const hξb hμb (hvF n) (hwF n)
  filter_upwards [he] with ω hω
  calc
    _ = elementaryIntegral ξ (fun _ => μ) (v n + w n) ω := hω.symm
    _ = _ := by rw [huv]

/-- If the compensated elementary integral laws are tight, then the intensity integral of
`min (f²) |f|` is finite. -/
lemma lintegral_min_sq_abs_lt_top_of_isTightMeasureSet_compensated {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    {f : S → ℝ} (hξ : IsPoissonProcess ξ μ P) (hf : Measurable f)
    (ht : IsTightMeasureSet (elementaryIntegralLaws ξ (fun _ => μ) f P)) :
    ∫⁻ s, ENNReal.ofReal (min (f s ^ 2) |f s|) ∂μ < ∞ := by
  let B : Set S := {s | |f s| ≤ 1}
  let f₁ : S → ℝ := Bᶜ.indicator f
  let Fp : S → ℝ := Bᶜ.indicator (fun s => max (f s) 0)
  let Fn : S → ℝ := Bᶜ.indicator (fun s => max (-f s) 0)
  have hminSq : (∫⁻ s, ENNReal.ofReal (min (f s ^ 2) 1) ∂μ) < ∞ :=
    lintegral_min_sq_lt_top_of_isTightMeasureSet_compensated hξ hf ht
  have hmin₁ : (∫⁻ s, ENNReal.ofReal (min |f₁ s| 1) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hminSq
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [f₁, Set.indicator_of_notMem hsc, sq_nonneg]
    · have hs' : 1 < |f s| := lt_of_not_ge hs
      have hsc : s ∈ Bᶜ := hs
      simp [f₁, Set.indicator_of_mem hsc, hs'.le]
  have hB : MeasurableSet B := measurableSet_le (by simpa only [Real.norm_eq_abs] using hf.norm) measurable_const
  have hFp : Measurable Fp := (hf.max measurable_const).indicator hB.compl
  have hFn : Measurable Fn := (hf.neg.max measurable_const).indicator hB.compl
  have hFp0 (s : S) : 0 ≤ Fp s := Set.indicator_nonneg (fun s _ => le_max_right _ _) s
  have hFn0 (s : S) : 0 ≤ Fn s := Set.indicator_nonneg (fun s _ => le_max_right _ _) s
  have hFple (s : S) : |Fp s| ≤ |f s| := by
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [Fp, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      by_cases h0 : 0 ≤ f s
      · simp [Fp, Set.indicator_of_mem hsc, max_eq_left h0]
      · simp [Fp, Set.indicator_of_mem hsc, max_eq_right (le_of_not_ge h0)]
  have hFnle (s : S) : |Fn s| ≤ |f s| := by
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [Fn, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      by_cases h0 : f s ≤ 0
      · simp [Fn, Set.indicator_of_mem hsc, max_eq_left (neg_nonneg.mpr h0), abs_of_nonpos h0]
      · simp [Fn, Set.indicator_of_mem hsc, max_eq_right (neg_nonpos.mpr (le_of_not_ge h0))]
  have hFp_le_f₁ (s : S) : |Fp s| ≤ |f₁ s| := by
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [Fp, f₁, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simpa [f₁, Set.indicator_of_mem hsc] using hFple s
  have hFn_le_f₁ (s : S) : |Fn s| ≤ |f₁ s| := by
    by_cases hs : s ∈ B
    · have hsc : s ∉ Bᶜ := by simpa using hs
      simp [Fn, f₁, Set.indicator_of_notMem hsc]
    · have hsc : s ∈ Bᶜ := hs
      simpa [f₁, Set.indicator_of_mem hsc] using hFnle s
  have hminp : (∫⁻ s, ENNReal.ofReal (min |Fp s| 1) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hmin₁
    exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (min_le_min (hFp_le_f₁ s) le_rfl)
  have hminn : (∫⁻ s, ENNReal.ofReal (min |Fn s| 1) ∂μ) < ∞ := by
    apply lt_of_le_of_lt _ hmin₁
    exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (min_le_min (hFn_le_f₁ s) le_rfl)
  have hintp : ∀ᵐ ω ∂P, Integrable Fp (ξ ω) :=
    (ae_integrable_iff_lintegral_min_abs_lt_top hξ hFp).2 hminp
  have hintn : ∀ᵐ ω ∂P, Integrable Fn (ξ ω) :=
    (ae_integrable_iff_lintegral_min_abs_lt_top hξ hFn).2 hminn
  have hfinp : (∫⁻ s, ENNReal.ofReal (Fp s) ∂μ) < ∞ :=
    lintegral_lt_top_of_isTightMeasureSet_compensated_nonneg hξ hFp hFp0 hFple hintp ht
  have hfinn : (∫⁻ s, ENNReal.ofReal (Fn s) ∂μ) < ∞ :=
    lintegral_lt_top_of_isTightMeasureSet_compensated_nonneg hξ hFn hFn0 hFnle hintn ht
  have hineq (s : S) : ENNReal.ofReal (min (f s ^ 2) |f s|) ≤
      ENNReal.ofReal (min (f s ^ 2) 1) + ENNReal.ofReal (Fp s) + ENNReal.ofReal (Fn s) := by
    by_cases hs : s ∈ B
    · have hs' : |f s| ≤ 1 := hs
      have hsq : f s ^ 2 ≤ |f s| := by
        calc
          f s ^ 2 = |f s| * |f s| := by rw [← sq_abs]; ring
          _ ≤ 1 * |f s| := mul_le_mul_of_nonneg_right hs' (abs_nonneg _)
          _ = |f s| := one_mul _
      have hsq1 : f s ^ 2 ≤ 1 := hsq.trans hs'
      have hsc : s ∉ Bᶜ := by simpa using hs
      simp [Fp, Fn, Set.indicator_of_notMem hsc, min_eq_left hsq, min_eq_left hsq1]
    · have hs' : 1 < |f s| := lt_of_not_ge hs
      have hsq : |f s| ≤ f s ^ 2 := by
        calc
          |f s| = 1 * |f s| := (one_mul _).symm
          _ ≤ |f s| * |f s| := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg _)
          _ = f s ^ 2 := by rw [← sq_abs]; ring
      have hsq1 : 1 ≤ f s ^ 2 := hs'.le.trans hsq
      have hsc : s ∈ Bᶜ := hs
      have hsum : Fp s + Fn s = |f s| := by
        by_cases h0 : 0 ≤ f s
        · simp [Fp, Fn, Set.indicator_of_mem hsc, max_eq_left h0,
            max_eq_right (neg_nonpos.mpr h0), abs_of_nonneg h0]
        · have h0' : f s ≤ 0 := le_of_not_ge h0
          simp [Fp, Fn, Set.indicator_of_mem hsc, max_eq_right h0',
            max_eq_left (neg_nonneg.mpr h0'), abs_of_nonpos h0']
      calc
        _ ≤ ENNReal.ofReal (Fp s + Fn s) := by
          rw [hsum]
          exact ENNReal.ofReal_le_ofReal (min_eq_right hsq).le
        _ ≤ _ := by
          rw [ENNReal.ofReal_add (hFp0 s) (hFn0 s)]
          exact add_le_add (le_add_of_nonneg_left bot_le) le_rfl
  apply lt_of_le_of_lt _ (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hminSq, hfinp⟩, hfinn⟩)
  calc
    _ ≤ ∫⁻ s, (ENNReal.ofReal (min (f s ^ 2) 1) + ENNReal.ofReal (Fp s) + ENNReal.ofReal (Fn s)) ∂μ :=
      lintegral_mono hineq
    _ = _ := by
      have hm : Measurable (fun s => ENNReal.ofReal (min (f s ^ 2) 1) + ENNReal.ofReal (Fp s)) :=
        (ENNReal.measurable_ofReal.comp ((hf.pow_const 2).min measurable_const)).add
          (ENNReal.measurable_ofReal.comp hFp)
      have hminM : Measurable (fun s => ENNReal.ofReal (min (f s ^ 2) 1)) :=
        ENNReal.measurable_ofReal.comp ((hf.pow_const 2).min measurable_const)
      rw [lintegral_add_left hm, lintegral_add_left hminM]

end Kallenberg.Internal.PointProcesses
