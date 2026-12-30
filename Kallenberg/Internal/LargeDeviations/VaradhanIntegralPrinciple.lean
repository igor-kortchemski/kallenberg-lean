/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Auxiliary results: Varadhan's integral principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal Real Topology

namespace Kallenberg.Internal.LargeDeviations

/-- A real exponential factor shifts the exponential rate by its exponent:
`limsup ε log (exp (a / ε) * m) ≤ a + limsup ε log m`. -/
theorem limsup_mul_log_exp_mul_le {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {m : ι → ℝ≥0∞} {a : ℝ}
    (hε : Tendsto ε l (𝓝[>] 0)) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log
        (ENNReal.ofReal (Real.exp (a / ε i)) * m i)) l ≤
      (a : EReal) + limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l := by
  rw [limsup_mul_log_le_iff hε]
  intro s hs
  obtain ⟨u, hu₁, hu₂⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  have hL : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l < ((u - a : ℝ) : EReal) := by
    have h := EReal.add_lt_add_right_coe hu₁ (-a)
    have h' : ((a : EReal) + limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l) + -(a : EReal) <
        (u : EReal) + -(a : EReal) := by
      simpa only [EReal.coe_neg] using h
    calc
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l
          = ((a : EReal) + limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l) - (a : EReal) :=
              EReal.add_sub_cancel_left.symm
      _ = ((a : EReal) + limsup (fun i ↦ (ε i : EReal) * ENNReal.log (m i)) l) + -(a : EReal) := by
              rw [sub_eq_add_neg]
      _ < (u : EReal) + -(a : EReal) := h'
      _ = ((u - a : ℝ) : EReal) := by
              simp [sub_eq_add_neg]
  have hus : u < s := EReal.coe_lt_coe_iff.1 hu₂
  filter_upwards [eventually_speed_pos hε, (limsup_mul_log_le_iff hε).1 le_rfl (u - a) hL] with i hi hm
  calc
    ENNReal.ofReal (Real.exp (a / ε i)) * m i
        ≤ ENNReal.ofReal (Real.exp (a / ε i)) *
            ENNReal.ofReal (Real.exp ((u - a) / ε i)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (a / ε i) * Real.exp ((u - a) / ε i)) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = ENNReal.ofReal (Real.exp (u / ε i)) := by
          congr 2
          rw [← Real.exp_add]
          congr 1
          field_simp [hi.ne']
          ring
    _ ≤ ENNReal.ofReal (Real.exp (s / ε i)) := by
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hus.le hi.le))

/-- Lower semicontinuity estimate for Varadhan's integral principle: the supremum of `f - I`
is at most the lower limit of `ε log ∫ exp (f / ε) dμ`. -/
private lemma iSup_sub_le_liminf_mul_log_lintegral
    {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}
    (h : HasLargeDeviationPrinciple μ ε l I) {f : S → ℝ} (hf : Continuous f) :
    (⨆ x, ((f x : ℝ) : EReal) - (I x : EReal)) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log
        (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l := by
  refine iSup_le fun x ↦ ?_
  by_cases hIx : I x = ⊤
  · simp [hIx]
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hIx
  have hIx_eq : I x = (a : ℝ≥0∞) := ha.symm
  rw [hIx_eq]
  let q : ℝ := f x - (a : ℝ)
  have hq : ((f x : ℝ) : EReal) - (((a : ℝ≥0∞) : EReal)) = (q : EReal) := by
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
  rw [hq, le_liminf_mul_log_iff h.tendsto_speed]
  intro s hs
  have hsq : s < q := EReal.coe_lt_coe_iff.1 hs
  let δ : ℝ := (q - s) / 4
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  let G : Set S := {y | f x - δ < f y}
  have hGopen : IsOpen G := isOpen_lt continuous_const hf
  have hxG : x ∈ G := by
    change f x - δ < f x
    linarith
  have hLDP := h.le_liminf_of_isOpen G hGopen
  have hleIx : (⨅ y ∈ G, I y) ≤ I x := iInf₂_le x hxG
  have hinf_le : (⨅ y ∈ G, I y) ≤ (a : ℝ≥0∞) := by
    simpa only [hIx_eq] using hleIx
  let s' : ℝ := -(a : ℝ) - δ
  have hs'_a : (s' : EReal) < -(((a : ℝ≥0∞) : EReal)) := by
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.2 (by dsimp [s']; linarith)
  have hneg_le : -(((a : ℝ≥0∞) : EReal)) ≤
      -((⨅ y ∈ G, I y : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_le)
  have hs'_inf : (s' : EReal) < -((⨅ y ∈ G, I y : ℝ≥0∞) : EReal) := hs'_a.trans_le hneg_le
  filter_upwards [eventually_speed_pos h.tendsto_speed,
    (le_liminf_mul_log_iff h.tendsto_speed).1 hLDP s' hs'_inf] with i hi hμG
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((f x - δ) / ε i))
  have hZge : c * μ i G ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i := by
    have hind : ∀ y, G.indicator (fun _ ↦ c) y ≤ ENNReal.ofReal (Real.exp (f y / ε i)) := by
      intro y
      by_cases hy : y ∈ G
      · rw [Set.indicator_of_mem hy]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_of_lt hy) hi.le))
      · rw [Set.indicator_of_notMem hy]
        exact bot_le
    calc
      c * μ i G = ∫⁻ y, G.indicator (fun _ ↦ c) y ∂μ i :=
        (lintegral_indicator_const hGopen.measurableSet c).symm
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i := lintegral_mono hind
  have hprod : ENNReal.ofReal (Real.exp (s / ε i)) ≤ c * ENNReal.ofReal (Real.exp (s' / ε i)) := by
    have hs_le : s ≤ f x - δ + s' := by
      dsimp [s', δ, q]
      linarith
    calc
      ENNReal.ofReal (Real.exp (s / ε i)) ≤
          ENNReal.ofReal (Real.exp ((f x - δ + s') / ε i)) :=
        ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hs_le hi.le))
      _ = c * ENNReal.ofReal (Real.exp (s' / ε i)) := by
        dsimp [c]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1
        rw [← Real.exp_add]
        congr 1
        field_simp [hi.ne']
  calc
    ENNReal.ofReal (Real.exp (s / ε i)) ≤ c * ENNReal.ofReal (Real.exp (s' / ε i)) := hprod
    _ ≤ c * μ i G := by gcongr
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (f y / ε i)) ∂μ i := hZge

/-- Every point of `[-N, C]` lies in one of the closed grid intervals of step `1 / k`
whose upper endpoint is at least `C`. -/
private lemma exists_grid_band {N C x : ℝ} {k : ℕ} (hk : 0 < k)
    (hxN : -N ≤ x) (hxC : x ≤ C) :
    ∃ j : ℕ, j < Nat.floor ((C + N) * (k : ℝ)) + 1 ∧
      -N + (j : ℝ) / (k : ℝ) ≤ x ∧
      x ≤ -N + ((j + 1 : ℕ) : ℝ) / (k : ℝ) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  let j : ℕ := Nat.floor ((x + N) * (k : ℝ))
  have hxNk_nonneg : 0 ≤ (x + N) * (k : ℝ) := by nlinarith
  have hfloor_le : (j : ℝ) ≤ (x + N) * (k : ℝ) := Nat.floor_le hxNk_nonneg
  have hfloor_lt : (x + N) * (k : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have harg_le : (x + N) * (k : ℝ) ≤ (C + N) * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hkR.le
  have hj_lt : j < Nat.floor ((C + N) * (k : ℝ)) + 1 := by
    have hreal : (j : ℝ) < ((Nat.floor ((C + N) * (k : ℝ)) + 1 : ℕ) : ℝ) := by
      calc
        (j : ℝ) ≤ (x + N) * (k : ℝ) := hfloor_le
        _ ≤ (C + N) * (k : ℝ) := harg_le
        _ < ((Nat.floor ((C + N) * (k : ℝ)) + 1 : ℕ) : ℝ) := by
              simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((C + N) * (k : ℝ))
    exact_mod_cast hreal
  refine ⟨j, hj_lt, ?_, ?_⟩
  · have hdiv : (j : ℝ) / (k : ℝ) ≤ x + N := (div_le_iff₀ hkR).2 hfloor_le
    linarith
  · have hdiv : x + N < (((j + 1 : ℕ) : ℝ)) / (k : ℝ) := by
      apply (lt_div_iff₀ hkR).2
      simpa only [Nat.cast_add, Nat.cast_one] using hfloor_lt
    linarith

/-- Upper semicontinuity estimate for Varadhan's integral principle: the upper limit of
`ε log ∫ exp (f / ε) dμ` is at most `sup (f - I)` for continuous `f` bounded above. -/
private lemma limsup_mul_log_lintegral_le_iSup
    {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}
    (h : HasLargeDeviationPrinciple μ ε l I) {f : S → ℝ} (hf : Continuous f)
    (hf' : BddAbove (Set.range f)) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤
      (⨆ x, ((f x : ℝ) : EReal) - (I x : EReal)) := by
  let M : EReal := ⨆ x, ((f x : ℝ) : EReal) - (I x : EReal)
  change limsup (fun i ↦ (ε i : EReal) * ENNReal.log
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤ M
  by_cases hMtop : M = ⊤
  · rw [hMtop]
    exact le_top
  have hkey : ∀ c : ℝ, M < (c : EReal) →
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log
        (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l ≤ (c : EReal) := by
    intro c hMc
    obtain ⟨u, hMu, huc⟩ := EReal.lt_iff_exists_real_btwn.1 hMc
    have hucR : u < c := EReal.coe_lt_coe_iff.1 huc
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by linarith : (0 : ℝ) < c - u)
    let k : ℕ := n + 1
    have hk : 0 < k := Nat.succ_pos n
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    let step : ℝ := (1 : ℝ) / (k : ℝ)
    have hstep : step < c - u := by simpa [step, k] using hn
    have hMplus : M + (step : EReal) < (c : EReal) := by
      have h2 : (step : EReal) < ((c - u : ℝ) : EReal) :=
        EReal.coe_lt_coe_iff.2 hstep
      have h := EReal.add_lt_add hMu h2
      rw [← EReal.coe_add] at h
      have huc' : u + (c - u) = c := by ring
      rwa [huc'] at h
    let N : ℝ := 1 - c
    have hNegN_lt : ((-N : ℝ) : EReal) < (c : EReal) := by
      apply EReal.coe_lt_coe_iff.2
      dsimp [N]
      linarith
    obtain ⟨C, hC⟩ := hf'
    let a : ℕ → ℝ := fun j => -N + (j : ℝ) / (k : ℝ)
    let bands : ℕ := Nat.floor ((C + N) * (k : ℝ)) + 1
    let A : ℕ → Set S := fun j => f ⁻¹' Set.Icc (a j) (a (j + 1))
    let T : Set S := f ⁻¹' Set.Iic (-N)
    have hAclosed : ∀ j, IsClosed (A j) := fun j => isClosed_Icc.preimage hf
    have hTclosed : IsClosed T := isClosed_Iic.preimage hf
    have hAmeas : ∀ j, MeasurableSet (A j) := fun j => (hAclosed j).measurableSet
    have hTmeas : MeasurableSet T := hTclosed.measurableSet
    let Z : ι → ℝ≥0∞ := fun i => ∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i
    let term : ι → ℕ → ℝ≥0∞ := fun i j =>
      ENNReal.ofReal (Real.exp (a (j + 1) / ε i)) * μ i (A j)
    let tail : ι → ℝ≥0∞ := fun i =>
      ENNReal.ofReal (Real.exp (-N / ε i)) * μ i T
    let total : ι → ℝ≥0∞ := fun i => (∑ j ∈ Finset.range bands, term i j) + tail i
    have hZle_eventually : ∀ᶠ i in l, Z i ≤ total i := by
      filter_upwards [eventually_speed_pos h.tendsto_speed] with i hi
      have hpoint : ∀ x, ENNReal.ofReal (Real.exp (f x / ε i)) ≤
          (∑ j ∈ Finset.range bands,
            (A j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x) +
          T.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-N / ε i))) x := by
        intro x
        by_cases hxT : x ∈ T
        · have hfxN : f x ≤ -N := hxT
          have hconst_le : ENNReal.ofReal (Real.exp (f x / ε i)) ≤
              ENNReal.ofReal (Real.exp (-N / ε i)) :=
            ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hfxN hi.le))
          rw [Set.indicator_of_mem hxT]
          exact hconst_le.trans
            (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ bot_le))
        · have hxN_lt : -N < f x := by
            change ¬ f x ≤ -N at hxT
            exact lt_of_not_ge hxT
          have hfxC : f x ≤ C := hC ⟨x, rfl⟩
          obtain ⟨j, hjlt, haj_le, hx_le⟩ :=
            exists_grid_band hk (le_of_lt hxN_lt) hfxC
          have hmemA : x ∈ A j := by
            simp only [A, Set.mem_preimage, Set.mem_Icc]
            exact ⟨haj_le, hx_le⟩
          have hband_le : ENNReal.ofReal (Real.exp (f x / ε i)) ≤
              ENNReal.ofReal (Real.exp (a (j + 1) / ε i)) :=
            ENNReal.ofReal_le_ofReal
              (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hx_le hi.le))
          have hterm_le : (A j).indicator
                (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x ≤
              ∑ l ∈ Finset.range bands,
                (A l).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (l + 1) / ε i))) x :=
            Finset.single_le_sum
              (s := Finset.range bands)
              (f := fun l ↦ (A l).indicator
                (fun _ ↦ ENNReal.ofReal (Real.exp (a (l + 1) / ε i))) x)
              (fun _ _ ↦ bot_le) (Finset.mem_range.2 hjlt)
          have hterm_eq : (A j).indicator
                (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x =
              ENNReal.ofReal (Real.exp (a (j + 1) / ε i)) :=
            Set.indicator_of_mem hmemA _
          have htail_nonneg : 0 ≤
              T.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-N / ε i))) x := bot_le
          calc
            ENNReal.ofReal (Real.exp (f x / ε i)) ≤
                ENNReal.ofReal (Real.exp (a (j + 1) / ε i)) := hband_le
            _ = (A j).indicator
                (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x := hterm_eq.symm
            _ ≤ ∑ l ∈ Finset.range bands,
                (A l).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (l + 1) / ε i))) x := hterm_le
            _ ≤ (∑ l ∈ Finset.range bands,
                (A l).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (l + 1) / ε i))) x) +
                T.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-N / ε i))) x :=
                  le_add_of_nonneg_right htail_nonneg
      have hsum_meas_ind : Measurable (fun x => ∑ j ∈ Finset.range bands,
          (A j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x) :=
        Finset.measurable_fun_sum (Finset.range bands) (fun j _ =>
          measurable_const.indicator (hAmeas j))
      calc
        Z i ≤ ∫⁻ x, ((∑ j ∈ Finset.range bands,
            (A j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x) +
            T.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-N / ε i))) x) ∂μ i :=
              lintegral_mono hpoint
        _ = (∫⁻ x, (∑ j ∈ Finset.range bands,
              (A j).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (a (j + 1) / ε i))) x) ∂μ i) +
            ∫⁻ x, T.indicator
              (fun _ ↦ ENNReal.ofReal (Real.exp (-N / ε i))) x ∂μ i := by
              rw [lintegral_add_left hsum_meas_ind]
        _ = total i := by
              dsimp [total, term, tail]
              rw [lintegral_finsetSum (Finset.range bands)
                (fun j _ => measurable_const.indicator (hAmeas j))]
              congr 1
              · apply Finset.sum_congr rfl
                intro j _
                exact lintegral_indicator_const (hAmeas j)
                  (ENNReal.ofReal (Real.exp (a (j + 1) / ε i)))
              · exact lintegral_indicator_const hTmeas
                  (ENNReal.ofReal (Real.exp (-N / ε i)))
    have hband_rate : ∀ j ∈ Finset.range bands,
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (term i j)) l ≤ (c : EReal) := by
      intro j _
      have h1 := limsup_mul_log_exp_mul_le (a := a (j + 1))
        (m := fun i => μ i (A j)) h.tendsto_speed
      have h2 := h.limsup_le_of_isClosed (A j) (hAclosed j)
      have ha_bound : ((a (j + 1) : ℝ) : EReal) +
          (-((⨅ y ∈ A j, I y : ℝ≥0∞) : EReal)) ≤ (c : EReal) := by
        have hneg : -((⨅ y ∈ A j, I y : ℝ≥0∞) : EReal) ≤
            (c : EReal) - ((a (j + 1) : ℝ) : EReal) := by
          rw [neg_iInf_mem_le_iff]
          intro y hy
          have hy' : a j ≤ f y ∧ f y ≤ a (j + 1) := by
            simpa only [A, Set.mem_preimage, Set.mem_Icc] using hy
          have hreal : a (j + 1) ≤ f y + step := by
            have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by norm_num
            have h := hy'.1
            dsimp [a, step] at h ⊢
            rw [hj1, add_div]
            linarith
          have haj_ereal : ((a (j + 1) : ℝ) : EReal) ≤
              ((f y : ℝ) : EReal) + (step : EReal) := by
            rw [← EReal.coe_add]
            exact EReal.coe_le_coe_iff.2 hreal
          have hM_y : ((f y : ℝ) : EReal) - (I y : EReal) ≤ M := by
            dsimp [M]
            exact le_iSup (fun x => ((f x : ℝ) : EReal) - (I x : EReal)) y
          have hstep_le : (((f y : ℝ) : EReal) - (I y : EReal)) + (step : EReal) ≤
              M + (step : EReal) :=
            add_le_add_left hM_y (step : EReal)
          have haj_sub_le : ((a (j + 1) : ℝ) : EReal) - (I y : EReal) ≤ (c : EReal) := by
            have hlt1 : ((a (j + 1) : ℝ) : EReal) - (I y : EReal) ≤
                (((f y : ℝ) : EReal) - (I y : EReal)) + (step : EReal) := by
              have htmp := add_le_add_left haj_ereal (-(I y : EReal))
              simpa [sub_eq_add_neg, add_right_comm] using htmp
            exact hlt1.trans (hstep_le.trans hMplus.le)
          have hcancel := add_le_add_left haj_sub_le (-((a (j + 1) : ℝ) : EReal))
          have hleft' : (((a (j + 1) : ℝ) : EReal) - (I y : EReal)) +
              (-((a (j + 1) : ℝ) : EReal)) = -(I y : EReal) := by
            rw [sub_eq_add_neg, ← sub_eq_add_neg]
            exact EReal.add_sub_cancel_left
          have hright' : (c : EReal) + (-((a (j + 1) : ℝ) : EReal)) =
              (c : EReal) - ((a (j + 1) : ℝ) : EReal) := by
            rw [sub_eq_add_neg]
          simpa only [hleft', hright'] using hcancel
        have hcancel2 := add_le_add_right hneg ((a (j + 1) : ℝ) : EReal)
        have hrhs : ((a (j + 1) : ℝ) : EReal) +
            ((c : EReal) - ((a (j + 1) : ℝ) : EReal)) = (c : EReal) := by
          rw [add_comm]
          exact EReal.sub_add_cancel
        simpa only [hrhs] using hcancel2
      calc
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (term i j)) l
            ≤ ((a (j + 1) : ℝ) : EReal) +
                limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i (A j))) l := h1
        _ ≤ ((a (j + 1) : ℝ) : EReal) +
              (-((⨅ y ∈ A j, I y : ℝ≥0∞) : EReal)) :=
            add_le_add_right h2 ((a (j + 1) : ℝ) : EReal)
        _ ≤ (c : EReal) := ha_bound
    have htail_rate : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (tail i)) l ≤ (c : EReal) := by
      have h1 := limsup_mul_log_exp_mul_le (a := -N) (m := fun i => μ i T) h.tendsto_speed
      have h2 := h.limsup_le_of_isClosed T hTclosed
      have hneg_nonpos : -((⨅ y ∈ T, I y : ℝ≥0∞) : EReal) ≤ (0 : EReal) := by
        have h0 : ((0 : ℝ≥0∞) : EReal) ≤ ((⨅ y ∈ T, I y : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 bot_le
        simpa using EReal.neg_le_neg_iff.2 h0
      have hsum_le : (((-N : ℝ) : EReal) +
          limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i T)) l) ≤ ((-N : ℝ) : EReal) := by
        calc
          ((-N : ℝ) : EReal) + limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i T)) l
              ≤ ((-N : ℝ) : EReal) + (-((⨅ y ∈ T, I y : ℝ≥0∞) : EReal)) :=
                add_le_add_right h2 ((-N : ℝ) : EReal)
          _ ≤ ((-N : ℝ) : EReal) + (0 : EReal) :=
                add_le_add_right hneg_nonpos ((-N : ℝ) : EReal)
          _ = ((-N : ℝ) : EReal) := by rw [add_zero]
      calc
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log (tail i)) l
            ≤ ((-N : ℝ) : EReal) +
                limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i T)) l := h1
        _ ≤ ((-N : ℝ) : EReal) := hsum_le
        _ ≤ (c : EReal) := le_of_lt hNegN_lt
    have hsum_rate : limsup (fun i ↦ (ε i : EReal) * ENNReal.log
        (∑ j ∈ Finset.range bands, term i j)) l ≤ (c : EReal) :=
      limsup_mul_log_sum_le h.tendsto_speed hband_rate
    have htotal_rate : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (total i)) l ≤ (c : EReal) := by
      have hadd := limsup_mul_log_add_le (a := fun i => ∑ j ∈ Finset.range bands, term i j)
        (b := tail) h.tendsto_speed
      exact hadd.trans (max_le hsum_rate htail_rate)
    have hZrate : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (Z i)) l ≤ (c : EReal) :=
      (limsup_mul_log_mono h.tendsto_speed hZle_eventually).trans htotal_rate
    simpa only [Z] using hZrate
  by_contra hle
  have hlt : M < limsup (fun i ↦ (ε i : EReal) * ENNReal.log
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x / ε i)) ∂μ i)) l := lt_of_not_ge hle
  obtain ⟨c, hMc, hcL⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  exact (not_lt_of_ge (hkey c hMc)) hcL

section Varadhan

variable {ι S : Type*} [TopologicalSpace S] [MeasurableSpace S]
  {μ : ι → Measure S} {ε : ι → ℝ} {l : Filter ι} {I : S → ℝ≥0∞}

/-- [kallenberg2021], Theorem 24.10 (i) (Varadhan): under a large deviation principle with rate `I`,
for continuous `f` bounded above, `ε log ∫ exp (f / ε) dμ` tends to `sup_x (f x - I x)`. -/
theorem tendsto_mul_cumulantFunctional_div [OpensMeasurableSpace S]
    (h : HasLargeDeviationPrinciple μ ε l I) {f : S → ℝ} (hf : Continuous f)
    (hf' : BddAbove (Set.range f)) :
    Tendsto (fun i ↦ (ε i : EReal) * cumulantFunctional (μ i) (fun x ↦ f x / ε i)) l
      (𝓝 (⨆ x, ((f x : ℝ) : EReal) - (I x : EReal))) := by
  simpa only [cumulantFunctional] using
    tendsto_of_le_liminf_of_limsup_le
      (iSup_sub_le_liminf_mul_log_lintegral h hf)
      (limsup_mul_log_lintegral_le_iSup h hf hf')

end Varadhan

end Kallenberg.Internal.LargeDeviations
