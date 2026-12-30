/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.RenewalBrownianApproximation
public import Kallenberg.Internal.FunctionalConvergence.NearbyProcessFunctionals
public import Kallenberg.Internal.FunctionalConvergence.DonskerInvariancePrinciple
public import Mathlib.Order.Interval.Set.Nat

/-! # Auxiliary results: functional limit theorem for renewal processes

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.RenewalLimitTheorems`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Deterministic bounds for a renewal counting process with unit steps -/

/-- If the renewal times are `a, a + 1, a + 2, …` with `a ≥ 0`, the counting process differs from
time by at most `1 + a`. -/
private lemma abs_renewalCountingProcess_sub_le_of_eq_add_nat {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω} {a : ℝ}
    (ha : 0 ≤ a) (hY : ∀ n : ℕ, Y n ω = a + n) (v : ℝ≥0) :
    |renewalCountingProcess Y v ω - (v : ℝ)| ≤ 1 + a := by
  by_cases hv : (v : ℝ) < a
  · have hS : {n : ℕ | Y n ω ≤ (v : ℝ)} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [hY n]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hN0 : renewalCountingProcess Y v ω = 0 := by
      rw [renewalCountingProcess, Measure.real_def,
        Kallenberg.occupationMeasure_apply Y ω measurableSet_Iic]
      have hset : {n : ℕ | Y n ω ∈ Set.Iic (v : ℝ)} = {n : ℕ | Y n ω ≤ (v : ℝ)} := rfl
      rw [hset, hS]
      simp
    rw [hN0, zero_sub, abs_neg, abs_of_nonneg v.coe_nonneg]
    linarith
  · have hv' : a ≤ (v : ℝ) := le_of_not_gt hv
    let k : ℕ := ⌊(v : ℝ) - a⌋₊
    have hnonneg : 0 ≤ (v : ℝ) - a := sub_nonneg.2 hv'
    have hS : {n : ℕ | Y n ω ≤ (v : ℝ)} = Set.Iic k := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      rw [hY n]
      constructor
      · intro h
        have h1 : (n : ℝ) ≤ (v : ℝ) - a := by linarith
        exact (Nat.le_floor_iff hnonneg).2 h1
      · intro h
        have h1 : (n : ℝ) ≤ (v : ℝ) - a := by
          exact le_trans (by exact_mod_cast h) (Nat.floor_le hnonneg)
        linarith
    have hN : renewalCountingProcess Y v ω = (k : ℝ) + 1 := by
      rw [renewalCountingProcess, Measure.real_def,
        Kallenberg.occupationMeasure_apply Y ω measurableSet_Iic]
      have hset : {n : ℕ | Y n ω ∈ Set.Iic (v : ℝ)} = Set.Iic k := hS
      rw [hset]
      have hfin : (Set.Iic k : Set ℕ).Finite := Set.finite_le_nat k
      have hencard : (Set.Iic k : Set ℕ).encard = ((Set.Iic k : Set ℕ).ncard : ℕ∞) :=
        hfin.cast_ncard_eq.symm
      rw [hencard, Set.ncard_Iic_nat]
      have hcoe : (((k + 1 : ℕ) : ℕ∞) : ℝ≥0∞) = (k : ℝ≥0∞) + 1 := by simp
      rw [hcoe, ENNReal.toReal_add (by simp) (by simp)]
      simp
    rw [hN, abs_le]
    have hfloor_le : (k : ℝ) ≤ (v : ℝ) - a := Nat.floor_le hnonneg
    have hfloor_lt : (v : ℝ) - a < (k : ℝ) + 1 := Nat.lt_floor_add_one ((v : ℝ) - a)
    constructor <;> linarith

/-! ### A probability measure of mean `1` and variance `0` is a Dirac mass -/

private lemma eq_dirac_one_of_variance_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmean : ∫ x, x ∂μ = 1) (hμ2 : MemLp id 2 μ) (hvar : Var[id; μ] = 0) :
    μ = Measure.dirac 1 := by
  have hlt : evariance id μ < ∞ := evariance_lt_top hμ2
  have hvar' : (evariance id μ).toReal = 0 := hvar
  have hzero : evariance id μ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).1 hvar').resolve_right hlt.ne
  have hae : (fun x : ℝ ↦ x) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have h := (evariance_eq_zero_iff aemeasurable_id').1 hzero
    simpa only [hmean] using h
  have hzero_compl : μ {x : ℝ | x ≠ 1} = 0 := by
    have h' : ∀ᵐ x ∂μ, x = 1 := hae
    exact ae_iff.mp h'
  ext A hA
  by_cases h1 : (1 : ℝ) ∈ A
  · have hcompl : μ Aᶜ = 0 := by
      apply measure_mono_null (t := {x : ℝ | x ≠ 1}) ?_ hzero_compl
      intro x hx hxeq
      apply hx
      rw [hxeq]
      exact h1
    have hsum := measure_add_measure_compl (μ := μ) hA
    rw [hcompl, add_zero, measure_univ] at hsum
    rw [Measure.dirac_apply, Set.indicator_of_mem h1]
    exact hsum
  · have hA0 : μ A = 0 := by
      apply measure_mono_null (t := {x : ℝ | x ≠ 1}) ?_ hzero_compl
      intro x hx hxeq
      apply h1
      rw [hxeq] at hx
      exact hx
    rw [Measure.dirac_apply, Set.indicator_of_notMem h1]
    exact hA0

/-! ### Scaling of a càdlàg path on `[0, 1]` -/

/-- Multiplication of a càdlàg path on `[0, 1]` by a constant. -/
private def scaleCadlagMap (s : ℝ) (x : CadlagMap I ℝ) : CadlagMap I ℝ :=
  ⟨fun t ↦ s * x t, x.isCadlag.continuous_comp (continuous_const.mul continuous_id)⟩

private lemma measurable_scaleCadlagMap (s : ℝ) : Measurable (scaleCadlagMap s) := by
  rw [measurable_cadlagMap_iff]
  have heval : ∀ t : I, Measurable fun z : CadlagMap I ℝ ↦ z t :=
    (measurable_cadlagMap_iff (T := I) (E := ℝ) (Z := CadlagMap I ℝ) (g := id)).1 measurable_id
  intro t
  exact measurable_const.mul (heval t)

private lemma continuousAt_comp_scale {s : ℝ} {f : CadlagMap I ℝ → ℝ} {x : CadlagMap I ℝ}
    (hf : ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (scaleCadlagMap s x)) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] (fun y ↦ f (scaleCadlagMap s y)) x := by
  rw [continuousAt_locallyUniformTopology_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδh⟩ := hf ε hε
  have hden : 0 < |s| + 1 := by positivity
  refine ⟨δ / (|s| + 1), div_pos hδ hden, fun y hy ↦ ?_⟩
  refine hδh (scaleCadlagMap s y) fun t ↦ ?_
  simp only [scaleCadlagMap, CadlagMap.coe_mk]
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  simp only [Real.norm_eq_abs]
  have h1 : |s| * |y t - x t| ≤ |s| * (δ / (|s| + 1)) :=
    mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hy t).le) (abs_nonneg s)
  have h2 : |s| * (δ / (|s| + 1)) < δ := by
    have heq : |s| * (δ / (|s| + 1)) = (|s| * δ) / (|s| + 1) := by ring
    rw [heq, div_lt_iff₀ hden]
    nlinarith [abs_nonneg s, hδ]
  exact lt_of_le_of_lt h1 h2

/-! ### Functional limit theorem for renewal processes of positive variance -/

section Renewal

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ ν : Measure ℝ} {Y : ℕ → Ω → ℝ}

/-- [kallenberg2021], Corollary 22.14 (ii), with a positive variance: let `N` be the renewal process
`renewalCountingProcess Y`, with spacing law `μ` of mean `1` and variance `s² ∈ (0, ∞)`, and with
any delay law `ν` on `[0, ∞)`. Let `X r` be the process on `[0, 1]` with càdlàg paths
`X r t = (N (r t) - r t) / (s √r)`. Let `f` be a measurable functional, almost surely continuous,
for the uniform norm, at the path of a Brownian motion `B` on `[0, 1]`. Then `f (X r) → f B` in
distribution, as `r → ∞` through the real numbers. For `r = 0`, which the book excludes, the formula
gives `X 0 = 0` in Lean. A nonzero variance is finite, since an infinite one has the value `0` in
Lean. The number `s` is the `σ` of the book. -/
theorem tendstoInDistribution_comp_renewalCountingProcess_div (hY : IsRandomWalkFrom Y μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) {s : ℝ} (hs : 0 < s) (hvar : Var[id; μ] = s ^ 2)
    {X : ℝ≥0 → Ω → CadlagMap I ℝ}
    (hX : ∀ r, ∀ᵐ ω ∂P, ∀ t : I, X r ω t = (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / (s * √(r : ℝ)))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω)) :
    TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  have hvar' : Var[fun x ↦ x; μ] = s ^ 2 := hvar
  obtain ⟨Ω₁, m₁, P₁, π, V, hP₁, hπ, _, hV, hE1, -⟩ :=
    exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_renewalCountingProcess hY hμ hν hmean hs hvar'
  let _ : IsProbabilityMeasure P₁ := hP₁
  have hXmeas (r : ℝ≥0) : AEMeasurable (X r) P := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    have hform : AEMeasurable (fun ω ↦
        (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / (s * √(r : ℝ))) P :=
      ((aemeasurable_renewalCountingProcess hY (r * unitInterval.toNNReal t)).sub_const (r * t)).div_const
        (s * √(r : ℝ))
    apply hform.congr
    filter_upwards [hX r] with ω hω using (hω t).symm
  have hXπ (r : ℝ≥0) : AEMeasurable (fun ω ↦ X r (π ω)) P₁ := by
    simpa only [Function.comp_def] using
      (hXmeas r).comp_quasiMeasurePreserving hπ.quasiMeasurePreserving
  have hBm : AEMeasurable B P' := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    apply (hW.toIsPreBrownianReal.aemeasurable _).congr
    filter_upwards [hB] with ω hω using (hω t).symm
  have hYexists (r : ℝ≥0) : ∃ Y' : Ω₁ → CadlagMap I ℝ, Measurable Y' ∧ IdentDistrib Y' B P₁ P' ∧
      (r = 0 ∨ ∀ᵐ ω ∂P₁, ∀ t : I, Y' ω t = (√(r : ℝ))⁻¹ * V (r * unitInterval.toNNReal t) ω) := by
    by_cases hr : r = 0
    · obtain ⟨Y', hY'm, hY'law, -⟩ :=
        exists_cadlagMap_scaled hV hW hB (r := 1) zero_lt_one
      exact ⟨Y', hY'm, hY'law, Or.inl hr⟩
    · obtain ⟨Y', hY'm, hY'law, hY'eq⟩ := exists_cadlagMap_scaled hV hW hB
        (r := r) (pos_iff_ne_zero.2 hr)
      exact ⟨Y', hY'm, hY'law, Or.inr hY'eq⟩
  choose Yr hYrm hYrlaw hYreq using hYexists
  let D : ℝ≥0 → Ω₁ → ℝ := fun u ω ↦ renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω
  have hD (ε : ℝ≥0∞) (hε : 0 < ε) :
      Tendsto (fun r : ℝ≥0 ↦ P₁ {ω | ε * ENNReal.ofReal s ≤
        runningSup D r ω / ENNReal.ofReal √(r : ℝ)}) atTop (𝓝 0) := by
    have hη : 0 < ε * ENNReal.ofReal s := ENNReal.mul_pos hε.ne' (ENNReal.ofReal_pos.2 hs).ne'
    have h := hE1 (ε * ENNReal.ofReal s) hη
    simpa only [Function.comp_def, ENNReal.edist_zero_right, D] using h
  have hsub (r : ℝ≥0) (hr : 0 < r) (ε : ℝ≥0∞) :
      {ω | ε ≤ ⨆ t, edist (X r (π ω) t) (Yr r ω t)} ≤ᵐ[P₁]
        {ω | ε * ENNReal.ofReal s ≤ runningSup D r ω / ENNReal.ofReal √(r : ℝ)} := by
    have hYω : ∀ᵐ ω ∂P₁, ∀ t : I, Yr r ω t = (√(r : ℝ))⁻¹ * V (r * unitInterval.toNNReal t) ω :=
      (hYreq r).resolve_left hr.ne'
    filter_upwards [hπ.quasiMeasurePreserving.ae (hX r), hYω] with ω hXω hYω
    intro hmem
    have hsup : (⨆ t : I, edist (X r (π ω) t) (Yr r ω t)) ≤
        runningSup D r ω / (ENNReal.ofReal s * ENNReal.ofReal √(r : ℝ)) := by
      refine iSup_le fun t ↦ ?_
      rw [hXω t, hYω t]
      have hdet : edist ((renewalCountingProcess Y (r * unitInterval.toNNReal t) (π ω) - r * t) /
            (s * √(r : ℝ))) ((√(r : ℝ))⁻¹ * V (r * unitInterval.toNNReal t) ω) ≤
          runningSup D r ω / (ENNReal.ofReal s * ENNReal.ofReal √(r : ℝ)) := by
        have hrR : 0 < (r : ℝ) := hr
        let u : ℝ≥0 := r * unitInterval.toNNReal t
        have huval : (u : ℝ) = (r : ℝ) * (t : ℝ) := by
          simp [u]
        have hur : u ≤ r := by
          apply mul_le_of_le_one_right zero_le
          rw [← NNReal.coe_le_coe]
          simpa using t.2.2
        have hrun : ENNReal.ofReal |renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω| ≤
            runningSup D r ω := by
          rw [← Real.enorm_eq_ofReal_abs]
          simp only [runningSup, D]
          exact le_iSup₂ (f := fun u (_ : u ≤ r) ↦
            ‖renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω‖ₑ) u hur
        have hsr : 0 < s * √(r : ℝ) := mul_pos hs (Real.sqrt_pos.2 hrR)
        calc
          edist ((renewalCountingProcess Y (r * unitInterval.toNNReal t) (π ω) - r * t) /
                (s * √(r : ℝ))) ((√(r : ℝ))⁻¹ * V (r * unitInterval.toNNReal t) ω) =
              edist ((renewalCountingProcess Y u (π ω) - (u : ℝ)) / (s * √(r : ℝ)))
                ((√(r : ℝ))⁻¹ * V u ω) := by rw [← huval]
          _ = ENNReal.ofReal (|renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω| /
                (s * √(r : ℝ))) := by
            rw [edist_dist, Real.dist_eq]
            have hsub : (renewalCountingProcess Y u (π ω) - (u : ℝ)) / (s * √(r : ℝ)) -
                  (√(r : ℝ))⁻¹ * V u ω =
                (renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω) / (s * √(r : ℝ)) := by
              field_simp [hs.ne', (Real.sqrt_pos.2 hrR).ne']
            rw [hsub, abs_div, abs_of_pos hsr]
          _ = ENNReal.ofReal |renewalCountingProcess Y u (π ω) - (u : ℝ) - s * V u ω| /
                ENNReal.ofReal (s * √(r : ℝ)) := by
            rw [ENNReal.ofReal_div_of_pos hsr]
          _ ≤ runningSup D r ω / ENNReal.ofReal (s * √(r : ℝ)) := ENNReal.div_le_div_right hrun _
          _ = runningSup D r ω / (ENNReal.ofReal s * ENNReal.ofReal √(r : ℝ)) := by
            rw [ENNReal.ofReal_mul hs.le]
      simpa only [D] using hdet
    have hmem' : ε ≤ runningSup D r ω / (ENNReal.ofReal s * ENNReal.ofReal √(r : ℝ)) :=
      hmem.trans hsup
    have hBne : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.2 hs).ne'
    have hBfin : ENNReal.ofReal s ≠ ∞ := ENNReal.ofReal_ne_top
    have hCne : ENNReal.ofReal √(r : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hr)).ne'
    have hCfin : ENNReal.ofReal √(r : ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
    have hmul : ε * (ENNReal.ofReal s * ENNReal.ofReal √(r : ℝ)) ≤ runningSup D r ω :=
      (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hBne hCne))
        (Or.inl (ENNReal.mul_ne_top hBfin hCfin))).1 hmem'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hCne) (Or.inl hCfin)]
    simpa only [mul_assoc] using hmul
  have hXY : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun r : ℝ≥0 ↦ P₁ {ω | ε ≤ ⨆ t, edist (X r (π ω) t) (Yr r ω t)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hD ε hε)
      (Eventually.of_forall fun r ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
    exact measure_mono_ae (hsub r hr ε)
  have hDistExt : TendstoInDistribution (fun r ω ↦ f (X r (π ω))) atTop (fun ω ↦ f (B ω))
      (fun _ : ℝ≥0 ↦ P₁) P' :=
    tendstoInDistribution_comp_of_tendstoInMeasure_atTop hXπ hYrlaw hXY hf hfB
  have hXf (r : ℝ≥0) : AEMeasurable (fun ω ↦ f (X r ω)) P :=
    hf.comp_aemeasurable (hXmeas r)
  have hmapf (r : ℝ≥0) : P₁.map (fun ω ↦ f (X r (π ω))) = P.map (fun ω ↦ f (X r ω)) := by
    have hg : AEMeasurable (fun ω ↦ f (X r ω)) (P₁.map π) := by
      rw [hπ.map_eq]
      exact hXf r
    have hmap := hg.map_map_of_aemeasurable hπ.measurable.aemeasurable
    rw [hπ.map_eq] at hmap
    simpa only [Function.comp_def] using hmap.symm
  refine ⟨hXf, hf.comp_aemeasurable hBm, ?_⟩
  have hseq : (fun r : ℝ≥0 ↦ (⟨P.map (fun ω ↦ f (X r ω)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      (fun r : ℝ≥0 ↦ (⟨P₁.map (fun ω ↦ f (X r (π ω))), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    funext r
    apply Subtype.ext
    exact (hmapf r).symm
  rw [hseq]
  exact hDistExt.tendsto

/-- [kallenberg2021], Corollary 22.14 (ii), in a form that is true for every finite variance
`s² ≥ 0`: the limit of the processes `(N (r t) - r t) / √r` is `s W`, for a Brownian motion `W`. For
`s = 0` it is the zero path. -/
theorem tendstoInDistribution_comp_renewalCountingProcess_of_memLp (hY : IsRandomWalkFrom Y μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) (hmean : ∫ x, x ∂μ = 1) (hμ2 : MemLp id 2 μ) {s : ℝ} (hs : 0 ≤ s) (hvar : Var[id; μ] = s ^ 2)
    {X : ℝ≥0 → Ω → CadlagMap I ℝ}
    (hX : ∀ r, ∀ᵐ ω ∂P, ∀ t : I, X r ω t = (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / √(r : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = s * W (unitInterval.toNNReal t) ω) {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω)) :
    TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  by_cases hs0 : s = 0
  · let _ : IsProbabilityMeasure μ := hY.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
    have hvar0 : Var[id; μ] = 0 := by rw [hvar, hs0]; norm_num
    have hμd : μ = Measure.dirac 1 := eq_dirac_one_of_variance_zero hmean hμ2 hvar0
    have hY0_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y 0 ω := by
      rw [ae_iff]
      have h := hY.hasLaw_zero.measure_eq (p := fun x : ℝ ↦ x < 0) measurableSet_Iio
      simpa only [not_le] using h.trans hν
    have hYeq : ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω = Y 0 ω + n := by
      obtain ⟨-, ξ, -, hξlaw, -, hsum⟩ :=
        Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum.1 hY
      have hξ1 (k : ℕ) : ∀ᵐ ω ∂P, ξ k ω = 1 := by
        have hp : Measurable (fun x : ℝ ↦ x = 1) :=
          measurableSet_setOfPred.mp (by simp)
        have h := (hξlaw k).ae_iff (p := fun x : ℝ ↦ x = 1) hp
        have hμae : ∀ᵐ x ∂μ, x = 1 := by
          rw [hμd]
          exact (ae_dirac_iff (by simp)).2 rfl
        exact h.mpr hμae
      have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ξ k ω = 1 := ae_all_iff.2 hξ1
      filter_upwards [hsum, hall] with ω hω hξ
      intro n
      rw [hω n]
      congr 1
      simp [hξ]
    have hbound : ∀ᵐ ω ∂P, ∀ v : ℝ≥0, |renewalCountingProcess Y v ω - (v : ℝ)| ≤ 1 + Y 0 ω := by
      filter_upwards [hY0_nonneg, hYeq] with ω hnonneg hYω v
      exact abs_renewalCountingProcess_sub_le_of_eq_add_nat hnonneg hYω v
    let zeroPath : CadlagMap I ℝ := ⟨fun _ ↦ 0, IsCadlag.const⟩
    have hBzero : ∀ᵐ ω ∂P', B ω = zeroPath := by
      filter_upwards [hB] with ω hω
      ext t
      simp only [zeroPath, CadlagMap.coe_mk]
      rw [hω t, hs0]
      simp
    have hf0 : ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f zeroPath := by
      have hboth : ∀ᵐ ω ∂P',
          (ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω) ∧ B ω = zeroPath) :=
        hfB.and hBzero
      obtain ⟨ω₀, -, hωc, hωB⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := P') (s := Set.univ)
        (p := fun ω => ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (B ω) ∧ B ω = zeroPath)
        (by simp) (by simpa only [Measure.restrict_univ] using hboth)
      rwa [hωB] at hωc
    have hXmeas (r : ℝ≥0) : AEMeasurable (X r) P := by
      rw [aemeasurable_cadlagMap_iff]
      intro t
      have hform : AEMeasurable (fun ω ↦
          (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / √(r : ℝ)) P :=
        ((aemeasurable_renewalCountingProcess hY (r * unitInterval.toNNReal t)).sub_const (r * t)).div_const
          (√(r : ℝ))
      apply hform.congr
      filter_upwards [hX r] with ω hω using (hω t).symm
    let g : Ω → ℝ := fun ω ↦ 1 + Y 0 ω
    have hgm : AEMeasurable g P := aemeasurable_const.add hY.hasLaw_zero.aemeasurable
    have hMlim : Tendsto (fun M : ℝ ↦ P {ω | M ≤ g ω}) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := P)
        (s := fun M : ℝ ↦ {ω | M ≤ g ω})
        (fun M ↦ hgm.nullMeasurableSet_preimage measurableSet_Ici)
        (fun M M' hMM' ω hω ↦ le_trans hMM' hω)
        ⟨0, measure_ne_top P _⟩
      have hinter : (⋂ M : ℝ, {ω : Ω | M ≤ g ω}) = ∅ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨g ω + 1, by linarith⟩
      rw [hinter, measure_empty] at h
      exact h
    have hTIM_f : TendstoInMeasure P (fun r ω ↦ f (X r ω)) atTop (fun _ ↦ f zeroPath) := by
      rw [tendstoInMeasure_iff_dist]
      intro ε hε
      have hcont0 := (continuousAt_locallyUniformTopology_iff (f := f) (x := zeroPath)).1 hf0
      obtain ⟨δ, hδ, hδh⟩ := hcont0 ε hε
      have hsqrt : Tendsto (fun r : ℝ≥0 ↦ √(r : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
      have hM : Tendsto (fun r : ℝ≥0 ↦ δ * √(r : ℝ)) atTop atTop :=
        hsqrt.const_mul_atTop hδ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hMlim.comp hM)
        (Eventually.of_forall fun r ↦ zero_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with r hr
      have hsub : {ω | ε ≤ dist (f (X r ω)) (f zeroPath)} ≤ᵐ[P] {ω | δ * √(r : ℝ) ≤ g ω} := by
        have hsqrt_pos : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr
        filter_upwards [hX r, hbound] with ω hXω hboundω
        intro hbad
        by_contra hnot
        have hg_lt : g ω / √(r : ℝ) < δ := by
          have hlt : g ω < δ * √(r : ℝ) := not_le.1 hnot
          exact (div_lt_iff₀ hsqrt_pos).2 hlt
        have hdist_lt : ∀ t : I, dist (X r ω t) (zeroPath t) < δ := by
          intro t
          have hu : ((r * unitInterval.toNNReal t : ℝ≥0) : ℝ) = (r : ℝ) * (t : ℝ) := by simp
          have hb_v : |renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - (r * t)| ≤ g ω := by
            have h := hboundω (r * unitInterval.toNNReal t)
            simpa [g, hu] using h
          have hX_abs : |X r ω t| ≤ g ω / √(r : ℝ) := by
            rw [hXω t, abs_div, abs_of_pos hsqrt_pos]
            exact div_le_div_of_nonneg_right hb_v hsqrt_pos.le
          simp only [zeroPath, CadlagMap.coe_mk, dist_zero_right, Real.norm_eq_abs]
          exact lt_of_le_of_lt hX_abs hg_lt
        have hcont := hδh (X r ω) hdist_lt
        have hbad' : dist (f (X r ω)) (f zeroPath) < ε := by
          simpa [Real.dist_eq] using hcont
        exact not_lt.2 hbad hbad'
      exact measure_mono_ae hsub
    have hXf (r : ℝ≥0) : AEMeasurable (fun ω ↦ f (X r ω)) P :=
      hf.comp_aemeasurable (hXmeas r)
    have hdist0 : TendstoInDistribution (fun r ω ↦ f (X r ω)) atTop (fun _ ↦ f zeroPath)
        (fun _ ↦ P) P :=
      hTIM_f.tendstoInDistribution hXf
    have hBf_eq : (fun _ : Ω' ↦ f zeroPath) =ᵐ[P'] fun ω ↦ f (B ω) := by
      filter_upwards [hBzero] with ω hω
      rw [hω]
    have hBf_ae : AEMeasurable (fun ω ↦ f (B ω)) P' :=
      aemeasurable_const.congr hBf_eq
    have hlaw : P'.map (fun ω ↦ f (B ω)) = P.map (fun _ ↦ f zeroPath) := by
      rw [← Measure.map_congr hBf_eq]
      simp [Measure.map_const]
    refine ⟨hXf, hBf_ae, ?_⟩
    have hlim : (⟨P'.map (fun ω ↦ f (B ω)), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P.map (fun _ ↦ f zeroPath), inferInstance⟩ := by
      apply Subtype.ext
      exact hlaw
    rw [hlim]
    exact hdist0.tendsto
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let X' : ℝ≥0 → Ω → CadlagMap I ℝ := fun r ω ↦
      ⟨fun t ↦ X r ω t / s, (X r ω).isCadlag.continuous_comp (continuous_id.div_const s)⟩
    have hX' : ∀ r, ∀ᵐ ω ∂P, ∀ t : I, X' r ω t =
        (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / (s * √(r : ℝ)) := by
      intro r
      filter_upwards [hX r] with ω hω t
      simp only [X', CadlagMap.coe_mk]
      rw [hω t, div_div, mul_comm (√(r : ℝ)) s]
    have hf' : Measurable (fun x : CadlagMap I ℝ ↦ f (scaleCadlagMap s x)) :=
      hf.comp (measurable_scaleCadlagMap s)
    obtain ⟨B', -, hB'⟩ := exists_cadlagMap_of_isBrownianReal hW
    have hBscale : ∀ᵐ ω ∂P', B ω = scaleCadlagMap s (B' ω) := by
      filter_upwards [hB, hB'] with ω hBω hB'ω
      ext t
      simp only [scaleCadlagMap, CadlagMap.coe_mk]
      rw [hBω t, hB'ω t]
    have hf'B' : ∀ᵐ ω ∂P',
        ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] (fun x ↦ f (scaleCadlagMap s x)) (B' ω) := by
      filter_upwards [hfB, hBscale] with ω hωc hωB
      have hωc' : ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] f (scaleCadlagMap s (B' ω)) := by
        simpa [hωB] using hωc
      exact continuousAt_comp_scale hωc'
    have hdist' : TendstoInDistribution (fun r ω ↦ f (scaleCadlagMap s (X' r ω))) atTop
        (fun ω ↦ f (scaleCadlagMap s (B' ω))) (fun _ ↦ P) P' :=
      tendstoInDistribution_comp_renewalCountingProcess_div hY hμ hν hmean hs_pos hvar hX' hW hB' hf' hf'B'
    have hX'eq : ∀ r : ℝ≥0, (fun ω ↦ f (scaleCadlagMap s (X' r ω))) = fun ω ↦ f (X r ω) := by
      intro r
      funext ω
      congr 1
      ext t
      simp only [scaleCadlagMap, X', CadlagMap.coe_mk]
      exact mul_div_cancel₀ (X r ω t) hs_pos.ne'
    refine TendstoInDistribution.congr ?_ ?_ hdist'
    · intro r
      rw [hX'eq r]
    · filter_upwards [hBscale] with ω hω
      simp [hω]

end Renewal

end Kallenberg.Internal.FunctionalConvergence
