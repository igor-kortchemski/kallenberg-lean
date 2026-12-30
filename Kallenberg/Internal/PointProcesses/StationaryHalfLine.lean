/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Poisson
public import Kallenberg.Internal.PointProcesses.StationaryPoissonCriteria

/-! # StationaryHalfLine

Stationary deterministic measures on the half-line: a bounded finite stationary measure is a
multiple of Lebesgue measure, and a stationary Poisson process has a constant intensity. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Stationary deterministic measures on the half-line -/

/-- Two measures on `ℝ≥0` without mass at `0` that agree on intervals `(0, t]` are equal. -/
lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs ↦ hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The mass of `(0, h]` seen from time `t` under the image of a measure on `ℝ≥0` is the mass of
`(t, t + h]`. -/
private lemma futureFrom_map_coe_Ioc (μ : Measure ℝ≥0) (t h : ℝ≥0) :
    ((μ.map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)) (Set.Ioc 0 h) = μ (Set.Ioc t (t + h)) := by
  rw [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image]
  have himg : (fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' (Set.Ioc 0 h) =
      ((↑) : ℝ≥0 → ℝ) '' (Set.Ioc t (t + h)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x + t, ⟨?_, ?_⟩, ?_⟩
      · simpa [add_comm] using add_lt_add_left hx.1 t
      · simpa [add_comm] using add_le_add_left hx.2 t
      · simp [NNReal.coe_add]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x - t, ⟨?_, ?_⟩, ?_⟩
      · exact tsub_pos_of_lt hx.1
      · refine tsub_le_iff_right.mpr ?_
        simpa [add_comm] using hx.2
      · dsimp only [Function.comp_apply]
        rw [NNReal.coe_sub hx.1.le]
        ring
  rw [himg]
  have hmeas : MeasurableSet (((↑) : ℝ≥0 → ℝ) '' (Set.Ioc t (t + h))) :=
    Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.measurableSet_image.mpr
      measurableSet_Ioc
  rw [Measure.map_apply measurable_coe_nnreal_real hmeas,
    Set.preimage_image_eq _ NNReal.coe_injective]

/-- A stationary random measure on `ℝ≥0` has translates with the same expected mass. -/
private lemma bind_Ioc_translate_eq_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (t h : ℝ≥0) :
    P.bind ξ (Set.Ioc t (t + h)) = P.bind ξ (Set.Ioc 0 h) := by
  let f : Ω → Measure ℝ≥0 := fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (t : ℝ)
  let g : Ω → Measure ℝ≥0 := fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (0 : ℝ)
  have hf : AEMeasurable f P := by
    refine ((Kallenberg.Internal.Renewal.measurable_futureFrom (t : ℝ)).comp ?_).aemeasurable
    exact (Measure.measurable_map _ measurable_coe_nnreal_real).comp hξ.measurable
  have hg : AEMeasurable g P := by
    refine ((Kallenberg.Internal.Renewal.measurable_futureFrom (0 : ℝ)).comp ?_).aemeasurable
    exact (Measure.measurable_map _ measurable_coe_nnreal_real).comp hξ.measurable
  have hmap : P.map f = P.map g := (hst t).map_eq
  have hbind : P.bind f = P.bind g := by
    calc P.bind f = (P.map f).bind id := by
          have h := Measure.bind_map (m := P) (f := f) (g := id) hf aemeasurable_id
          simpa only [Function.comp_def, id_eq] using h.symm
      _ = (P.map g).bind id := by rw [hmap]
      _ = P.bind g := by
          have h := Measure.bind_map (m := P) (f := g) (g := id) hg aemeasurable_id
          simpa only [Function.comp_def, id_eq] using h
  have hval := congrArg (fun ν : Measure ℝ≥0 ↦ ν (Set.Ioc 0 h)) hbind
  rw [Measure.bind_apply measurableSet_Ioc hf, Measure.bind_apply measurableSet_Ioc hg] at hval
  rw [Measure.bind_apply measurableSet_Ioc hξ.measurable.aemeasurable,
    Measure.bind_apply measurableSet_Ioc hξ.measurable.aemeasurable]
  have h0shift : ∀ ω, ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom (0 : ℝ) (Set.Ioc 0 h) =
      ξ ω (Set.Ioc 0 h) := by
    intro ω
    simpa using futureFrom_map_coe_Ioc (ξ ω) 0 h
  simpa [f, g, h0shift, futureFrom_map_coe_Ioc, zero_add] using hval

/-- A measure on `ℝ≥0` with no mass at `0` whose translates have the same mass on intervals is
Lebesgue measure times a constant. -/
private lemma eq_smul_lebesgueNNReal_of_translate_Ioc (μ : Measure ℝ≥0) (hbf : μ.IsBoundedlyFinite)
    (h0 : μ {0} = 0) (htrans : ∀ t h : ℝ≥0, μ (Set.Ioc t (t + h)) = μ (Set.Ioc 0 h)) :
    ∃ c : ℝ≥0, μ = c • lebesgueNNReal := by
  have hfin (t : ℝ≥0) : μ (Set.Ioc 0 t) ≠ ∞ :=
    (hbf.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)).ne
  let g : ℝ≥0 → ℝ := fun t ↦ (μ (Set.Ioc 0 t)).toReal
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_add : ∀ a b : ℝ≥0, g (a + b) = g a + g b := by
    intro a b
    dsimp only [g]
    have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioc a (a + b)) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact not_lt_of_ge hx.2 hx'.1
    have hset : Set.Ioc 0 (a + b) = Set.Ioc 0 a ∪ Set.Ioc a (a + b) := by
      ext x
      constructor
      · intro hx
        rcases lt_or_ge x a with hlt | hge
        · exact Or.inl ⟨hx.1, hlt.le⟩
        · rcases eq_or_lt_of_le hge with rfl | hgt
          · exact Or.inl ⟨hx.1, le_rfl⟩
          · exact Or.inr ⟨hgt, hx.2⟩
      · rintro (hx | hx)
        · exact ⟨hx.1, hx.2.trans (le_add_of_nonneg_right zero_le)⟩
        · exact ⟨lt_of_le_of_lt zero_le hx.1, hx.2⟩
    rw [hset, measure_union hdisj measurableSet_Ioc, ENNReal.toReal_add (hfin a) ?_]
    · congr 1
      rw [htrans a b]
    · rw [htrans a b]
      exact hfin b
  have hg_mono : Monotone g := by
    intro a b hab
    dsimp only [g]
    exact ENNReal.toReal_mono (hfin b) (measure_mono (Set.Ioc_subset_Ioc_right hab))
  have hnat_mul : ∀ (n : ℕ) (x : ℝ≥0), g ((n : ℝ≥0) * x) = (n : ℝ) * g x := by
    intro n x
    induction n with
    | zero => simp [hg_zero]
    | succ n ih =>
        have h1 : ((n + 1 : ℕ) : ℝ≥0) * x = (n : ℝ≥0) * x + x := by
          push_cast
          ring
        rw [h1, hg_add, ih]
        push_cast
        ring
  have hdiv : ∀ (n : ℕ) (hn : 0 < n), g ((n : ℝ≥0)⁻¹) = ((n : ℝ)⁻¹) * g 1 := by
    intro n hn
    have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
    have hx : (n : ℝ≥0) * (n : ℝ≥0)⁻¹ = 1 := mul_inv_cancel₀ hn0
    have h := hnat_mul n ((n : ℝ≥0)⁻¹)
    rw [hx] at h
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [h, ← mul_assoc, inv_mul_cancel₀ hnR, one_mul]
  have hrat : ∀ q : ℚ≥0, g (q : ℝ≥0) = (q : ℝ) * g 1 := by
    intro q
    have hqcast : (q : ℝ≥0) = (q.num : ℝ≥0) * ((q.den : ℝ≥0)⁻¹) := by
      rw [NNRat.cast_def, div_eq_mul_inv]
    rw [hqcast, hnat_mul, hdiv q.den q.den_pos]
    have hqcastR : (q : ℝ) = (q.num : ℝ) * ((q.den : ℝ)⁻¹) := by
      rw [NNRat.cast_def, div_eq_mul_inv]
    rw [hqcastR]
    ring
  have hg1_nonneg : 0 ≤ g 1 := by
    dsimp only [g]
    exact ENNReal.toReal_nonneg
  have hg_eq (t : ℝ≥0) : g t = (t : ℝ) * g 1 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (g 1 + 1)
      have hδ_pos : 0 < δ := div_pos hε (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + δ by linarith)
      have hq0R : (0 : ℝ) ≤ (q : ℝ) := (t.coe_nonneg).trans hq1.le
      have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
      let qn : ℚ≥0 := ⟨q, hq0⟩
      have hqnR : (qn : ℝ) = (q : ℝ) := rfl
      have ht_q : t ≤ (qn : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact hq1.le
      have h1 : g t ≤ g (qn : ℝ≥0) := hg_mono ht_q
      have h2 : g (qn : ℝ≥0) = (qn : ℝ) * g 1 := hrat qn
      have hqq : (qn : ℝ) = (t : ℝ) + ((qn : ℝ) - (t : ℝ)) := by ring
      have hdiff : (qn : ℝ) - (t : ℝ) ≤ δ := by rw [hqnR]; linarith
      have hg1 : 0 ≤ g 1 := hg1_nonneg
      have h3 : (qn : ℝ) * g 1 ≤ (t : ℝ) * g 1 + ε := by
        calc (qn : ℝ) * g 1 = ((t : ℝ) + ((qn : ℝ) - (t : ℝ))) * g 1 := by ring
          _ = (t : ℝ) * g 1 + ((qn : ℝ) - (t : ℝ)) * g 1 := by ring
          _ ≤ (t : ℝ) * g 1 + δ * g 1 := by
              exact add_le_add_right (mul_le_mul_of_nonneg_right hdiff hg1) _
          _ ≤ (t : ℝ) * g 1 + ε := by
              have hδb : δ * g 1 ≤ ε := by
                have hpos : 0 < g 1 + 1 := by linarith
                calc δ * g 1 ≤ δ * (g 1 + 1) := by
                      exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
                  _ = ε := by
                      dsimp only [δ]
                      field_simp [hpos.ne']
              exact add_le_add_right hδb _
      exact (h1.trans_eq h2).trans h3
    · by_cases ht0 : t = 0
      · subst t
        simp [hg_zero]
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht0
        let δ : ℝ := min ((t : ℝ) / 2) (ε / (g 1 + 1))
        have hδ_pos : 0 < δ := lt_min (div_pos htpos two_pos) (div_pos hε (by linarith))
        have hδ_t : δ ≤ (t : ℝ) / 2 := min_le_left _ _
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
          (show (t : ℝ) - δ < (t : ℝ) by linarith)
        have hq0R : (0 : ℝ) ≤ (q : ℝ) := by linarith [t.coe_nonneg]
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq0R
        let qn : ℚ≥0 := ⟨q, hq0⟩
        have hqnR : (qn : ℝ) = (q : ℝ) := rfl
        have hqn_t : (qn : ℝ≥0) ≤ t := by
          rw [← NNReal.coe_le_coe]
          exact hq2.le
        have h1 : g (qn : ℝ≥0) ≤ g t := hg_mono hqn_t
        have h2 : (qn : ℝ) * g 1 = g (qn : ℝ≥0) := (hrat qn).symm
        have h3 : (qn : ℝ) * g 1 ≤ g t := h2.trans_le h1
        have hdiff : (t : ℝ) - (qn : ℝ) ≤ δ := by rw [hqnR]; linarith
        have hg1 : 0 ≤ g 1 := hg1_nonneg
        have h4 : (t : ℝ) * g 1 ≤ (qn : ℝ) * g 1 + ε := by
          calc (t : ℝ) * g 1 = ((qn : ℝ) + ((t : ℝ) - (qn : ℝ))) * g 1 := by ring
            _ = (qn : ℝ) * g 1 + ((t : ℝ) - (qn : ℝ)) * g 1 := by ring
            _ ≤ (qn : ℝ) * g 1 + δ * g 1 := by
                exact add_le_add_right (mul_le_mul_of_nonneg_right hdiff hg1) _
            _ ≤ (qn : ℝ) * g 1 + ε := by
                have hδb : δ * g 1 ≤ ε := by
                  have hpos : 0 < g 1 + 1 := by linarith
                  have hδ_eps : δ ≤ ε / (g 1 + 1) := min_le_right _ _
                  calc δ * g 1 ≤ (ε / (g 1 + 1)) * g 1 := by
                        exact mul_le_mul_of_nonneg_right hδ_eps hg1
                    _ ≤ (ε / (g 1 + 1)) * (g 1 + 1) := by
                        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
                    _ = ε := by field_simp [hpos.ne']
                exact add_le_add_right hδb _
        linarith [h4, h3]
  let c : ℝ≥0 := (μ (Set.Ioc 0 1)).toNNReal
  have hc : (c : ℝ≥0∞) = μ (Set.Ioc 0 1) := ENNReal.coe_toNNReal (hfin 1)
  refine ⟨c, ?_⟩
  have h_eq_Ioc : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) = (c : ℝ≥0∞) * (t : ℝ≥0∞) := by
    intro t
    have hgt : g t = (t : ℝ) * c := by
      have hcR : (c : ℝ) = g 1 := by
        have h := congrArg ENNReal.toReal hc
        simpa [g, c] using h
      rw [hg_eq t, hcR, mul_comm]
    dsimp only [g] at hgt
    have hcast : ENNReal.ofReal ((t : ℝ) * c) = (c : ℝ≥0∞) * (t : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_coe_nnreal, mul_comm]
    rw [← hcast, ← hgt, ENNReal.ofReal_toReal (hfin t)]
  refine measure_ext_Ioc_zero h0 ?_ hfin (fun t => ?_)
  · rw [Measure.smul_apply, lebesgueNNReal,
      Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply]
    simp
  · rw [Measure.smul_apply, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.smul_def,
      smul_eq_mul]
    simpa [tsub_zero] using h_eq_Ioc t

/-- A stationary random measure on `ℝ≥0`, whose expected mass is finite on bounded sets, is a
multiple of Lebesgue measure. -/
private lemma bind_eq_smul_lebesgueNNReal_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hbf : (P.bind ξ).IsBoundedlyFinite)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ∃ c : ℝ≥0, P.bind ξ = c • lebesgueNNReal := by
  have h0 : P.bind ξ {0} = 0 := bind_singleton_eq_zero_of_isStationaryOnHalfLine hξ hst 0
  have htrans : ∀ t h : ℝ≥0, (P.bind ξ) (Set.Ioc t (t + h)) = (P.bind ξ) (Set.Ioc 0 h) :=
    bind_Ioc_translate_eq_of_isStationaryOnHalfLine hξ hst
  exact eq_smul_lebesgueNNReal_of_translate_Ioc (P.bind ξ) hbf h0 htrans

/-- Lebesgue measure on `ℝ≥0` is finite on bounded intervals starting at zero. -/
private lemma lebesgueNNReal_Iic_lt_top (t : ℝ≥0) : lebesgueNNReal (Set.Iic t) < ∞ := by
  have himg : ((↑) : ℝ≥0 → ℝ) '' (Set.Iic t) = Set.Icc (0 : ℝ) t := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.coe_nonneg, NNReal.coe_le_coe.mpr hy⟩
    · rintro ⟨hx0, hxt⟩
      refine ⟨⟨x, hx0⟩, ?_, rfl⟩
      exact NNReal.coe_le_coe.mp hxt
  rw [lebesgueNNReal, Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.comap_apply,
    himg, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- A nonnegative multiple of Lebesgue measure on `ℝ≥0` is finite on bounded sets. -/
private lemma isBoundedlyFinite_smul_lebesgueNNReal (c : ℝ≥0) :
    (c • lebesgueNNReal).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [Metric.isBounded_iff_subset_ball (0 : ℝ≥0)] at hBb
  obtain ⟨r, hr⟩ := hBb
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hBsub : B ⊆ Set.Iic (n : ℝ≥0) := by
    intro x hx
    have hxr : (x : ℝ) < r := by
      have h := hr hx
      rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
        abs_of_nonneg x.coe_nonneg] at h
      exact h
    exact NNReal.coe_le_coe.mp (le_of_lt (lt_of_lt_of_le hxr hn))
  have hIic : lebesgueNNReal (Set.Iic (n : ℝ≥0)) < ∞ := lebesgueNNReal_Iic_lt_top n
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact lt_of_le_of_lt (by
      have hmono : lebesgueNNReal B ≤ lebesgueNNReal (Set.Iic (n : ℝ≥0)) := measure_mono hBsub
      exact mul_le_mul_right hmono (c : ℝ≥0∞)) (ENNReal.mul_lt_top ENNReal.coe_lt_top hIic)

/-- A stationary point process that is a Poisson process for some boundedly finite intensity is a
Poisson process of intensity `c` times Lebesgue measure. -/
lemma exists_isPoissonProcess_smul_lebesgueNNReal_iff {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsPointProcess ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    (∃ μ : Measure ℝ≥0, μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) ↔
      ∃ c : ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P := by
  constructor
  · rintro ⟨μ, hμbf, hμ⟩
    have hbind : P.bind ξ = μ := bind_eq_of_isPoissonProcess hμ
    have hbf : (P.bind ξ).IsBoundedlyFinite := by rw [hbind]; exact hμbf
    obtain ⟨c, hc⟩ := bind_eq_smul_lebesgueNNReal_of_isStationaryOnHalfLine hξ.toIsRandomMeasure hbf hst
    refine ⟨c, ?_⟩
    rw [← hc, hbind]
    exact hμ
  · rintro ⟨c, hc⟩
    exact ⟨c • lebesgueNNReal, isBoundedlyFinite_smul_lebesgueNNReal c, hc⟩

/-! ### A good version of the point process -/

end Kallenberg.Internal.PointProcesses
