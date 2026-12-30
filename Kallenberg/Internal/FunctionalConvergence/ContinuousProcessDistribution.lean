/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.ContinuousPathTightnessCriterion
public import Kallenberg.Internal.FunctionalConvergence.ProhorovTightness
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Auxiliary results: convergence in distribution of continuous processes

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousPathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The truncated modulus of continuity `x ↦ w_K (x, h) ∧ 1`, as a bounded continuous function on
`C(T, S)`. -/
private noncomputable def truncatedModulus {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S]
    {K : Set T} (hK : IsCompact K) (h : ℝ) : BoundedContinuousFunction (C(T, S)) ℝ≥0 :=
  let f : C(C(T, S), ℝ≥0) :=
    ⟨fun x => (min (modulusOfContinuityOn K (x : T → S) h) 1).toNNReal,
      ENNReal.continuousOn_toNNReal.comp_continuous
        ((continuous_modulusOfContinuityOn hK h).min continuous_const)
        (fun x => by simp)⟩
  BoundedContinuousFunction.mkOfBound f 1 (fun x y => by
    rw [NNReal.dist_eq]
    have hx0 : (0 : ℝ) ≤ (f x : ℝ) := by positivity
    have hx1 : (f x : ℝ) ≤ 1 := by
      exact_mod_cast ENNReal.toNNReal_mono ENNReal.one_ne_top (min_le_right _ _)
    have hy0 : (0 : ℝ) ≤ (f y : ℝ) := by positivity
    have hy1 : (f y : ℝ) ≤ 1 := by
      exact_mod_cast ENNReal.toNNReal_mono ENNReal.one_ne_top (min_le_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma truncatedModulus_apply {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S]
    {K : Set T} (hK : IsCompact K) (h : ℝ) (x : C(T, S)) :
    (truncatedModulus hK h x : ℝ≥0) =
      (min (modulusOfContinuityOn K (x : T → S) h) 1).toNNReal := rfl

private theorem tendsto_lintegral_modulus_of_tendstoInDistribution
    {Ω : ℕ → Type*} {Ω' T S : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] [MetricSpace S] [CompleteSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {X : ∀ n, Ω n → C(T, S)} {Z : Ω' → C(T, S)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hconv : TendstoInDistribution X atTop Z P P') {K : Set T} (hK : IsCompact K) (h : ℝ) :
    Tendsto (fun n => ∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n) atTop
      (𝓝 (∫⁻ ω, min (modulusOfContinuityOn K (Z ω) h) 1 ∂P')) := by
  let g : BoundedContinuousFunction (C(T, S)) ℝ≥0 := truncatedModulus hK h
  have hweak : Tendsto
      (fun n => ∫⁻ x, (g x : ℝ≥0∞) ∂((P n).map (X n))) atTop
      (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂(P'.map Z))) :=
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hconv.tendsto) g
  have hEqX (n : ℕ) :
      (∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n) =
        ∫⁻ x, (g x : ℝ≥0∞) ∂((P n).map (X n)) := by
    calc
      (∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n)
          = ∫⁻ ω, (g (X n ω) : ℝ≥0∞) ∂P n := by
            apply lintegral_congr
            intro ω
            rw [truncatedModulus_apply]
            exact (ENNReal.coe_toNNReal (by simp)).symm
      _ = ∫⁻ x, (g x : ℝ≥0∞) ∂((P n).map (X n)) := by
            symm
            exact lintegral_map'
              ((ENNReal.continuous_coe.comp g.continuous).measurable.aemeasurable) (hX n)
  have hEqZ :
      (∫⁻ ω, min (modulusOfContinuityOn K (Z ω) h) 1 ∂P') =
        ∫⁻ x, (g x : ℝ≥0∞) ∂(P'.map Z) := by
    calc
      (∫⁻ ω, min (modulusOfContinuityOn K (Z ω) h) 1 ∂P')
          = ∫⁻ ω, (g (Z ω) : ℝ≥0∞) ∂P' := by
            apply lintegral_congr
            intro ω
            rw [truncatedModulus_apply]
            exact (ENNReal.coe_toNNReal (by simp)).symm
      _ = ∫⁻ x, (g x : ℝ≥0∞) ∂(P'.map Z) := by
            symm
            exact lintegral_map'
              ((ENNReal.continuous_coe.comp g.continuous).measurable.aemeasurable) hZ
  simpa only [hEqX, hEqZ] using hweak

private theorem tendsto_lintegral_modulus_nhdsGT
    {Ω' T S : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace T] [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Z : Ω' → C(T, S)} (hZ : AEMeasurable Z P') {K : Set T} (hK : IsCompact K) :
    Tendsto (fun h : ℝ => ∫⁻ ω, min (modulusOfContinuityOn K (Z ω) h) 1 ∂P')
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEMeasurable
      (fun ω => min (modulusOfContinuityOn K (Z ω) h) 1) P' := by
    refine Eventually.of_forall fun h => ?_
    have hcont : Continuous fun x : C(T, S) =>
        min (modulusOfContinuityOn K (x : T → S) h) 1 :=
      (continuous_modulusOfContinuityOn hK h).min continuous_const
    exact hcont.measurable.comp_aemeasurable hZ
  have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P',
      min (modulusOfContinuityOn K (Z ω) h) 1 ≤ 1 :=
    Eventually.of_forall fun h => ae_of_all _ fun _ => min_le_right _ _
  have hfin : ∫⁻ a : Ω', (1 : ℝ≥0∞) ∂P' ≠ ∞ := by simp
  have hlim : ∀ᵐ ω ∂P', Tendsto
      (fun h : ℝ => min (modulusOfContinuityOn K (Z ω) h) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine ae_of_all _ fun ω => ?_
    have ht := tendsto_modulusOfContinuityOn hK (Z ω).continuous.continuousOn
    have hmin : Tendsto (fun x : ℝ≥0∞ => min x 1) (𝓝 0) (𝓝 (0 : ℝ≥0∞)) := by
      have hcont : Continuous (fun x : ℝ≥0∞ => min x 1) :=
        (continuous_id : Continuous fun x : ℝ≥0∞ => x).min
          (continuous_const : Continuous fun _ : ℝ≥0∞ => (1 : ℝ≥0∞))
      simpa using hcont.tendsto (0 : ℝ≥0∞)
    simpa [Function.comp_def] using hmin.comp ht
  have hDCT := tendsto_lintegral_filter_of_dominated_convergence'
    (μ := P') (l := 𝓝[>] (0 : ℝ))
    (F := fun h ω => min (modulusOfContinuityOn K (Z ω) h) 1)
    (f := fun _ => 0) (bound := fun _ => 1) hmeas hbound hfin hlim
  simpa using hDCT

private theorem tendsto_iSup_of_tendsto_limsup_nhdsGT
    {a : ℕ → ℝ → ℝ≥0∞}
    (hmono : ∀ n, Monotone (a n))
    (hper : ∀ n, Tendsto (a n) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlimsup : Tendsto (fun h => limsup (fun n => a n h) atTop) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun h => ⨆ n, a n h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let φ : ℝ≥0 → ℝ := fun r => ((r : ℝ) + 1)⁻¹
  have hcast : Tendsto (fun r : ℝ≥0 => (r : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlin : Tendsto (fun r : ℝ≥0 => (r : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 hcast
  have hφ : Tendsto φ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hlin
  let u : ℕ → ℝ≥0 → ℝ≥0∞ := fun n r => a n (φ r)
  have h_all : ∀ n, Tendsto (u n) atTop (𝓝 0) := fun n => (hper n).comp hφ
  have h_ls : Tendsto (fun r : ℝ≥0 => limsup (fun n => u n r) atTop) atTop (𝓝 0) := by
    simpa [u, Function.comp_def] using hlimsup.comp hφ
  have h_anti : ∀ n, Antitone (u n) := by
    intro n r r' hrr'
    apply hmono n
    apply inv_anti₀ (by positivity)
    have hrr'' : (r : ℝ) ≤ r' := by exact_mod_cast hrr'
    linarith
  have hmain := Nat.tendsto_iSup_of_tendsto_limsup h_all h_ls h_anti
  let g : ℝ → ℝ≥0∞ := fun h => ⨆ n, a n h
  have hgφ : Tendsto (fun r : ℝ≥0 => g (φ r)) atTop (𝓝 0) := by
    simpa [g, u, Function.comp_def] using hmain
  have hgmono : Monotone g := by
    intro h h' hh
    exact iSup_le fun n => (hmono n hh).trans (le_iSup (fun n => a n h') n)
  rw [ENNReal.tendsto_nhds_zero] at hgφ ⊢
  intro ε hε
  obtain ⟨R, hR⟩ := (eventually_atTop.mp (hgφ ε hε))
  have hφRpos : 0 < φ R := by positivity
  filter_upwards [Ioo_mem_nhdsGT hφRpos] with h hh
  exact (hgmono hh.2.le).trans (hR R le_rfl)

/-- [kallenberg2021], Corollary 23.5: a Borel probability measure on `C(T, S)` is determined by its
finite-dimensional laws at times in a dense set `A`. -/
theorem map_continuousMap_eq_of_forall_finset {T S : Type*} [MetricSpace T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] {A : Set T} (hA : Dense A) {μ ν : Measure C(T, S)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (k : ℕ) (t : Fin k → T), (∀ j, t j ∈ A) →
      Measure.map (fun x : C(T, S) => fun j => x (t j)) μ =
        Measure.map (fun x : C(T, S) => fun j => x (t j)) ν) :
    μ = ν := by
  classical
  let C : Set (Set C(T, S)) :=
    {s | ∃ (F : Finset A) (B : A → Set S), (∀ a, MeasurableSet (B a)) ∧
      s = {x : C(T, S) | ∀ a ∈ F, x (a : T) ∈ B a}}
  have hC_pi : IsPiSystem C := by
    rintro s ⟨F, B, hB, rfl⟩ t ⟨F', B', hB', rfl⟩ _
    refine ⟨F ∪ F', fun a =>
      (if a ∈ F then B a else Set.univ) ∩ (if a ∈ F' then B' a else Set.univ), ?_, ?_⟩
    · intro a
      by_cases hF : a ∈ F <;> by_cases hF' : a ∈ F' <;> simp [hF, hF', hB a, hB' a]
    · ext x
      constructor
      · rintro ⟨h1, h2⟩
        intro a ha
        rw [Finset.mem_union] at ha
        rcases ha with ha | ha
        · by_cases ha' : a ∈ F'
          · simp [ha, ha', h1 a ha, h2 a ha']
          · simp [ha, ha', h1 a ha]
        · by_cases ha1 : a ∈ F
          · simp [ha, ha1, h1 a ha1, h2 a ha]
          · simp [ha, ha1, h2 a ha]
      · intro hx
        constructor
        · intro a ha
          have hm := hx a (Finset.mem_union_left F' ha)
          simp only [ha, ite_true, Set.mem_inter_iff] at hm
          exact hm.1
        · intro a ha
          have hm := hx a (Finset.mem_union_right F ha)
          simp only [ha, ite_true, Set.mem_inter_iff] at hm
          exact hm.2
  have hmeas_gen : ∀ a : A, Measurable[MeasurableSpace.generateFrom C]
      (fun x : C(T, S) => x (a : T)) := by
    intro a
    apply Measurable.of_comap_le
    rw [MeasurableSpace.comap_eq_generateFrom]
    apply MeasurableSpace.generateFrom_le
    rintro t ⟨B, hB, rfl⟩
    apply MeasurableSpace.measurableSet_generateFrom
    refine ⟨{a}, fun _ => B, fun _ => hB, ?_⟩
    ext x
    simp
  have hmeas_all : ∀ x : T, Measurable[MeasurableSpace.generateFrom C]
      (fun path : C(T, S) => path x) := by
    intro x
    have hnear : ∀ n : ℕ, ∃ a : A, dist (a : T) x < 1 / ((n : ℝ) + 1) := by
      intro n
      have hnnonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hpos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr hnpos
      have hne : (Metric.ball x (1 / ((n : ℝ) + 1))).Nonempty :=
        ⟨x, Metric.mem_ball_self hpos⟩
      obtain ⟨y, hyA, hyball⟩ := hA.exists_mem_open Metric.isOpen_ball hne
      exact ⟨⟨y, hyA⟩, by rwa [Metric.mem_ball] at hyball⟩
    choose a ha using hnear
    have hseq : Tendsto (fun n : ℕ => (a n : T)) atTop (𝓝 x) := by
      refine tendsto_iff_dist_tendsto_zero.mpr ?_
      have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (ha n).le) hlim
    have hf : ∀ n : ℕ, Measurable[MeasurableSpace.generateFrom C]
        (fun path : C(T, S) => path (a n : T)) := fun n => hmeas_gen (a n)
    have hlim_fun : Tendsto (fun n : ℕ => fun path : C(T, S) => path (a n : T)) atTop
        (𝓝 (fun path : C(T, S) => path x)) := by
      rw [tendsto_pi_nhds]
      intro path
      exact (path.continuous.tendsto x).comp hseq
    exact @measurable_of_tendsto_metrizable (C(T, S)) S (MeasurableSpace.generateFrom C)
      inferInstance inferInstance inferInstance inferInstance _ _ hf hlim_fun
  have hgen : (inferInstance : MeasurableSpace C(T, S)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      apply iSup_le
      intro x
      exact measurable_iff_comap_le.mp (hmeas_all x)
    · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      apply MeasurableSpace.generateFrom_le
      rintro s ⟨F, B, hB, rfl⟩
      have hEval (a : A) : Measurable[⨆ x : T, MeasurableSpace.comap
          (fun path : C(T, S) => path x) (inferInstance : MeasurableSpace S)]
          (fun path : C(T, S) => path (a : T)) :=
        Measurable.of_comap_le (le_iSup (fun x : T =>
          MeasurableSpace.comap (fun path : C(T, S) => path x)
            (inferInstance : MeasurableSpace S)) (a : T))
      have hEq : {x : C(T, S) | ∀ a ∈ F, x (a : T) ∈ B a} =
          ⋂ a ∈ F, (fun path : C(T, S) => path (a : T)) ⁻¹' (B a) := by
        ext x
        simp
      rw [hEq]
      exact Finset.measurableSet_biInter F
        (fun a _ => (hEval a) (hB a))
  have hC_eq : ∀ s ∈ C, μ s = ν s := by
    rintro s ⟨F, B, hB, rfl⟩
    let e : F ≃ Fin F.card := F.equivFin
    let t : Fin F.card → T := fun j => (((e.symm j : F) : A) : T)
    have htA : ∀ j, t j ∈ A := fun j => ((e.symm j : F) : A).2
    let ev : C(T, S) → (Fin F.card → S) := fun x j => x (t j)
    let P : Set (Fin F.card → S) := {y | ∀ j, y j ∈ B (e.symm j)}
    have hPmeas : MeasurableSet P := by
      have hP : P = ⋂ j, (fun y : Fin F.card → S => y j) ⁻¹' B (e.symm j) := by
        ext y
        simp [P]
      rw [hP]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j (hB (e.symm j))
    have hev_meas : Measurable ev := by
      rw [measurable_pi_iff]
      intro j
      exact ContinuousMap.measurable_eval (t j)
    have hpre : {x : C(T, S) | ∀ a ∈ F, x (a : T) ∈ B a} = ev ⁻¹' P := by
      ext x
      constructor
      · intro hx j
        exact hx (e.symm j) (e.symm j).2
      · intro hx a ha
        have hm := hx (e ⟨a, ha⟩)
        simpa [P, ev, t] using hm
    have hlaw : Measure.map ev μ = Measure.map ev ν := h F.card t htA
    calc
      μ {x : C(T, S) | ∀ a ∈ F, x (a : T) ∈ B a}
          = μ (ev ⁻¹' P) := by rw [hpre]
      _ = (Measure.map ev μ) P := (Measure.map_apply hev_meas hPmeas).symm
      _ = (Measure.map ev ν) P := by rw [hlaw]
      _ = ν (ev ⁻¹' P) := Measure.map_apply hev_meas hPmeas
      _ = ν {x : C(T, S) | ∀ a ∈ F, x (a : T) ∈ B a} := by rw [hpre]
  exact ext_of_generate_finite C hgen hC_pi hC_eq (by simp)

private theorem isTightMeasureSet_range_map_of_tendstoInDistribution
    {Ω : ℕ → Type*} {Ω' S : Type*} {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {ξ : ∀ n, Ω n → S} {ζ : Ω' → S}
    (h : TendstoInDistribution ξ atTop ζ P P') :
    IsTightMeasureSet (Set.range fun n => (P n).map (ξ n)) := by
  let law : ℕ → ProbabilityMeasure S := fun n => ⟨(P n).map (ξ n), inferInstance⟩
  let lim : ProbabilityMeasure S := ⟨P'.map ζ, inferInstance⟩
  have hlaw : Tendsto law atTop (𝓝 lim) := h.tendsto
  have hins : IsCompact (insert lim (Set.range law)) := hlaw.isCompact_insert_range
  have hcomp : IsCompact (closure (insert lim (Set.range law))) := by
    rw [hins.isClosed.closure_eq]
    exact hins
  have htight := isTightMeasureSet_of_isCompact_closure
    (S := insert lim (Set.range law)) hcomp
  refine IsTightMeasureSet.subset htight ?_
  rintro μ ⟨n, rfl⟩
  exact ⟨law n, Or.inr ⟨n, rfl⟩, rfl⟩

/-- [kallenberg2021], Corollary 23.5 (Prohorov): let `Z, X 0, X 1, …` be continuous processes on `T`
with values in `S`, and `A` dense in `T`. Then `X n → Z` in distribution in `C(T, S)`, for the
locally uniform topology, iff (i) the finite-dimensional distributions converge for times in `A`,
and (ii) `limsup_n E (w_K (X n, h) ∧ 1) → 0` as `h → 0`, for every compact `K`. The space `T` need
not be complete. -/
theorem tendstoInDistribution_continuousMap_iff {Ω : ℕ → Type*} {Ω' T S : Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MetricSpace T] [LocallyCompactSpace T] [SecondCountableTopology T] [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {A : Set T} (hA : Dense A) {X : ∀ n, Ω n → C(T, S)} {Z : Ω' → C(T, S)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ K : Set T, IsCompact K →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  classical
  constructor
  · intro hconv
    refine ⟨?_, ?_⟩
    · intro k t ht
      have hcont : Continuous fun x : C(T, S) => fun j : Fin k => x (t j) :=
        continuous_pi fun j => continuous_eval_const (t j)
      have hcomp := hconv.continuous_comp hcont
      simpa [Function.comp_def] using hcomp
    · intro K hK
      have hlimsup_eq : (fun h : ℝ => limsup
          (fun n => ∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n) atTop) =
          (fun h : ℝ => ∫⁻ ω, min (modulusOfContinuityOn K (Z ω) h) 1 ∂P') := by
        funext h
        exact (tendsto_lintegral_modulus_of_tendstoInDistribution hX hZ hconv hK h).limsup_eq
      rw [hlimsup_eq]
      exact tendsto_lintegral_modulus_nhdsGT hZ hK
  · rintro ⟨hFD, hmod⟩
    have htight_eval : ∀ t ∈ A, IsTightMeasureSet
        (Set.range fun n => (P n).map fun ω => X n ω t) := by
      intro t ht
      have hvec := hFD 1 (fun _ : Fin 1 => t) (fun _ => ht)
      let g : (Fin 1 → S) → S := fun y => y 0
      have hg : Continuous g := continuous_apply 0
      have hscalar := hvec.continuous_comp hg
      have hscalar' : TendstoInDistribution (fun n ω => X n ω t) atTop
          (fun ω => Z ω t) P P' := by
        simpa [Function.comp_def, g] using hscalar
      exact isTightMeasureSet_range_map_of_tendstoInDistribution hscalar'
    have hmod_sup : ∀ K : Set T, IsCompact K →
        Tendsto (fun h => ⨆ n, ∫⁻ ω, min (modulusOfContinuityOn K (X n ω) h) 1 ∂P n)
          (𝓝[>] 0) (𝓝 0) := by
      intro K hK
      refine tendsto_iSup_of_tendsto_limsup_nhdsGT ?_ ?_ (hmod K hK)
      · intro n h h' hh
        exact lintegral_mono fun ω =>
          min_le_min (modulusOfContinuityOn_mono le_rfl hh) le_rfl
      · intro n
        exact tendsto_lintegral_modulus_nhdsGT (hX n) hK
    have htight : IsTightMeasureSet (Set.range fun n => (P n).map (X n)) :=
      (isTightMeasureSet_continuousMap_iff hA hX).mpr ⟨htight_eval, hmod_sup⟩
    have hrel : IsRelativelyCompactInDistribution X P :=
      isRelativelyCompactInDistribution_of_isTightMeasureSet hX htight
    let law : ℕ → ProbabilityMeasure C(T, S) := fun n => ⟨(P n).map (X n), inferInstance⟩
    let lim : ProbabilityMeasure C(T, S) := ⟨P'.map Z, inferInstance⟩
    have hlaw : Tendsto law atTop (𝓝 lim) := by
      refine tendsto_of_subseq_tendsto ?_
      intro u hu
      obtain ⟨φ, hφ, ν, hν, hconv⟩ := hrel u
      have huφat : Tendsto (fun n => u (φ n)) atTop atTop :=
        hu.comp hφ.tendsto_atTop
      have hνeq : ν = P'.map Z := by
        apply map_continuousMap_eq_of_forall_finset hA (μ := ν) (ν := P'.map Z)
        intro k t ht
        let eval_t : C(T, S) → (Fin k → S) := fun x j => x (t j)
        have hEval_cont : Continuous eval_t :=
          continuous_pi fun j => continuous_eval_const (t j)
        have hEval_meas : Measurable eval_t := hEval_cont.measurable
        have hconv_eval := hconv.continuous_comp hEval_cont
        have hFD_sub : TendstoInDistribution
            (fun n ω => eval_t (X (u (φ n)) ω)) atTop
            (fun ω => eval_t (Z ω)) (fun n => P (u (φ n))) P' := by
          refine ⟨?_, ?_, ?_⟩
          · intro n
            simpa [eval_t] using (hFD k t ht).forall_aemeasurable (u (φ n))
          · simpa [eval_t] using (hFD k t ht).aemeasurable_limit
          · have htend := (hFD k t ht).tendsto.comp huφat
            exact htend
        have huniq := MeasureTheory.tendstoInDistribution_unique
          (X := fun n ω => eval_t (X (u (φ n)) ω)) hconv_eval hFD_sub
        have hrhs : Measure.map eval_t (P'.map Z) =
            Measure.map (fun ω => eval_t (Z ω)) P' :=
          AEMeasurable.map_map_of_aemeasurable hEval_meas.aemeasurable hZ
        rw [hrhs]
        simpa [eval_t, Function.comp_def] using huniq
      have hconv_law : Tendsto (fun n => law (u (φ n))) atTop (𝓝 lim) := by
        simpa [law, lim, hνeq] using hconv.tendsto
      exact ⟨φ, hconv_law⟩
    exact ⟨hX, hZ, by simpa [law, lim] using hlaw⟩

end Kallenberg.Internal.FunctionalConvergence
