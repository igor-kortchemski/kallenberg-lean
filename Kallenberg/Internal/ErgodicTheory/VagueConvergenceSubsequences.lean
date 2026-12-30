/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization

/-! # Auxiliary results: Vague convergence in probability by almost surely convergent subsequences

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ExtendedConvergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The distance between the negative exponentials of two nonnegative extended real numbers. -/
private noncomputable def expNegDist (a b : ℝ≥0∞) : ℝ :=
  dist (ENNReal.expNeg a) (ENNReal.expNeg b)

/-! ### Extraction of a common almost-surely convergent subsequence -/

/-- For a countably indexed family of sequences in `[0, ∞]` converging in probability, a weighted
sum of the distances of their negative exponentials to the limit converges in probability to `0`. -/
private lemma tendstoInMeasure_weighted_tsum {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {D : ℕ → ℕ → Ω → ℝ}
    (hD : ∀ j, TendstoInMeasure P (fun n ω => D j n ω) atTop (fun _ => 0))
    (hD_nonneg : ∀ j n ω, 0 ≤ D j n ω) (hD_le_one : ∀ j n ω, D j n ω ≤ 1) :
    TendstoInMeasure P (fun n ω => ∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htail_lt : 2 * (1 / 2 : ℝ) ^ J < ε / 2 := by linarith
  let F : ℕ → Ω → ℝ := fun n ω =>
    ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) * D j n ω
  let δ : ℝ := ε / (2 * (J + 1))
  have hδ : 0 < δ := by positivity
  have hF_tendsto :
      Tendsto (fun n => ∑ j ∈ Finset.range J, P {ω | δ ≤ D j n ω}) atTop (𝓝 0) := by
    have hterm : ∀ j ∈ Finset.range J,
        Tendsto (fun n => P {ω | δ ≤ D j n ω}) atTop (𝓝 0) := by
      intro j _
      refine (tendstoInMeasure_iff_dist.mp (hD j) δ hδ).congr fun n => ?_
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        abs_of_nonneg (hD_nonneg j n ω)]
    have hsum := tendsto_finsetSum (Finset.range J)
      (f := fun j n => P {ω | δ ≤ D j n ω}) (a := fun _ => 0) hterm
    simpa using hsum
  have hJδ : (J : ℝ) * δ < ε / 2 := by
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    calc
      (J : ℝ) * δ = (ε / 2) * ((J : ℝ) / ((J : ℝ) + 1)) := by
        simp only [δ]
        field_simp
      _ < (ε / 2) * 1 := by
        gcongr
        rw [div_lt_one hJ1]
        linarith
      _ = ε / 2 := mul_one _
  have hsumm : ∀ n ω, Summable (fun j : ℕ => ((1 / 2 : ℝ) ^ j) * D j n ω) := by
    intro n ω
    exact Summable.of_nonneg_of_le (f := fun j : ℕ => (1 / 2 : ℝ) ^ j)
      (fun j => mul_nonneg (pow_nonneg (by norm_num) _) (hD_nonneg j n ω))
      (fun j => mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hD_le_one j n ω))
      (by simpa [mul_one] using summable_geometric_two)
  have hsubset₁ : ∀ n, {ω | ε ≤ dist (∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω) 0} ⊆
      {ω | ε / 2 ≤ F n ω} := by
    intro n ω hω
    change ε / 2 ≤ F n ω
    have hs := hsumm n ω
    have hsplit := (hs.sum_add_tsum_nat_add J).symm
    have hY_eq : (∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω) =
        F n ω + ∑' k, ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω := by
      simpa [F] using hsplit
    have htail_nonneg : 0 ≤ ∑' k, ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω :=
      tsum_nonneg fun k => mul_nonneg (pow_nonneg (by norm_num) _) (hD_nonneg (k + J) n ω)
    have hY_nonneg : 0 ≤ ∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω := by
      rw [hY_eq]
      exact add_nonneg (Finset.sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg (by norm_num) _) (hD_nonneg j n ω)) htail_nonneg
    have hεY : ε ≤ ∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω := by
      have hω' : ε ≤ |∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω| := by
        simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] using hω
      rwa [abs_of_nonneg hY_nonneg] at hω'
    have htail_bound :
        ∑' k, ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω ≤ 2 * (1 / 2 : ℝ) ^ J := by
      have hsumm_tail : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω) :=
        (summable_nat_add_iff J).2 hs
      have hsumm_bound : Summable (fun k : ℕ => ((1 / 2 : ℝ) ^ (k + J))) := by
        have h := summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ J)
        convert h using 1
        ext k
        rw [pow_add, mul_comm]
      calc
        ∑' k, ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω
            ≤ ∑' k, ((1 / 2 : ℝ) ^ (k + J)) := by
              refine hsumm_tail.tsum_le_tsum (fun k => ?_) hsumm_bound
              exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hD_le_one (k + J) n ω)
        _ = ((1 / 2 : ℝ) ^ J) * ∑' k, (1 / 2 : ℝ) ^ k := by
              simp_rw [pow_add]
              rw [tsum_mul_right, mul_comm]
        _ = 2 * (1 / 2 : ℝ) ^ J := by
              rw [tsum_geometric_two, mul_comm]
    have heq : ε ≤ F n ω + ε / 2 := by
      calc
        ε ≤ ∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω := hεY
        _ = F n ω + ∑' k, ((1 / 2 : ℝ) ^ (k + J)) * D (k + J) n ω := hY_eq
        _ ≤ F n ω + 2 * (1 / 2 : ℝ) ^ J := by
              gcongr
        _ ≤ F n ω + ε / 2 := by linarith
    linarith
  have hsubset₂ : ∀ n, {ω | ε / 2 ≤ F n ω} ⊆
      ⋃ j ∈ Finset.range J, {ω | δ ≤ D j n ω} := by
    intro n ω hω
    change ω ∈ ⋃ j ∈ Finset.range J, {ω | δ ≤ D j n ω}
    change ε / 2 ≤ F n ω at hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hDlt : ∀ j ∈ Finset.range J, D j n ω < δ := fun j hj => hnot j hj
    have hF_lt : F n ω < ε / 2 := by
      have hle : F n ω ≤ ∑ j ∈ Finset.range J, δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hw1 : ((1 / 2 : ℝ) ^ j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc
          ((1 / 2 : ℝ) ^ j) * D j n ω ≤ 1 * D j n ω :=
            mul_le_mul_of_nonneg_right hw1 (hD_nonneg j n ω)
          _ = D j n ω := one_mul _
          _ ≤ δ := le_of_lt (hDlt j hj)
      have hsum : ∑ j ∈ Finset.range J, δ = (J : ℝ) * δ := by
        simp [Finset.sum_const, nsmul_eq_mul]
      linarith
    exact not_le_of_gt hF_lt hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF_tendsto
    (fun n => zero_le) (fun n => ?_)
  calc
    P {ω | ε ≤ dist (∑' j, ((1 / 2 : ℝ) ^ j) * D j n ω) 0}
        ≤ P {ω | ε / 2 ≤ F n ω} := measure_mono (hsubset₁ n)
    _ ≤ P (⋃ j ∈ Finset.range J, {ω | δ ≤ D j n ω}) := measure_mono (hsubset₂ n)
    _ ≤ ∑ j ∈ Finset.range J, P {ω | δ ≤ D j n ω} := measure_biUnion_finset_le _ _

/-- For a countably indexed family of sequences in `[0, ∞]` that converge in probability, there is
a single strictly increasing subsequence along which all the sequences converge almost surely. -/
theorem exists_strictMono_subseq_forall_tendsto_ae_of_tendstoInMeasureENNReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → ℝ≥0∞}
    (h : ∀ j, TendstoInMeasureENNReal (X j) atTop (Z j) P) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, ∀ j, Tendsto (fun n ↦ X j (ψ n) ω) atTop (𝓝 (Z j ω)) := by
  let D : ℕ → ℕ → Ω → ℝ := fun j n ω => expNegDist (X j n ω) (Z j ω)
  have hT : ∀ j, TendstoInMeasure P (fun n ω => ENNReal.expNeg (X j n ω)) atTop
      (fun ω => ENNReal.expNeg (Z j ω)) := h
  have hD : ∀ j, TendstoInMeasure P (fun n ω => D j n ω) atTop (fun _ => 0) := by
    intro j
    have hj := tendstoInMeasure_iff_dist.mp (hT j)
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have h' := hj ε hε
    dsimp only [D]
    simpa only [expNegDist, Real.dist_eq, sub_zero, abs_abs] using h'
  have hD_nonneg : ∀ j n ω, 0 ≤ D j n ω := fun _ _ _ => dist_nonneg
  have hD_le_one : ∀ j n ω, D j n ω ≤ 1 := by
    intro j n ω
    dsimp only [D]
    rw [expNegDist, Real.dist_eq, abs_le]
    have h1 := Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg (X j n ω)
    have h2 := Kallenberg.Internal.LimitTheorems.Lind.expNeg_le_one (X j n ω)
    have h3 := Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg (Z j ω)
    have h4 := Kallenberg.Internal.LimitTheorems.Lind.expNeg_le_one (Z j ω)
    constructor <;> linarith
  have hY := tendstoInMeasure_weighted_tsum hD hD_nonneg hD_le_one
  obtain ⟨ψ, hψ, hψ_ae⟩ := hY.exists_seq_tendsto_ae
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hψ_ae] with ω hω
  intro j
  have hwpos : 0 < (1 / 2 : ℝ) ^ j := pow_pos (by norm_num) j
  have hlim_ratio :
      Tendsto (fun n => (∑' k, (1 / 2 : ℝ) ^ k * D k (ψ n) ω) / (1 / 2 : ℝ) ^ j)
        atTop (𝓝 0) := by
    simpa using hω.div_const ((1 / 2 : ℝ) ^ j)
  have hDj_le : ∀ n, D j (ψ n) ω ≤
      (∑' k, (1 / 2 : ℝ) ^ k * D k (ψ n) ω) / (1 / 2 : ℝ) ^ j := by
    intro n
    have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k * D k (ψ n) ω) :=
      Summable.of_nonneg_of_le (f := fun k : ℕ => (1 / 2 : ℝ) ^ k)
        (fun k => mul_nonneg (pow_nonneg (by norm_num) _) (hD_nonneg k (ψ n) ω))
        (fun k => mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (hD_le_one k (ψ n) ω))
        (by simpa [mul_one] using summable_geometric_two)
    have hterm : (1 / 2 : ℝ) ^ j * D j (ψ n) ω ≤
        ∑' k, (1 / 2 : ℝ) ^ k * D k (ψ n) ω :=
      hsumm.le_tsum j (fun k _ => mul_nonneg (pow_nonneg (by norm_num) _) (hD_nonneg k (ψ n) ω))
    rw [le_div_iff₀ hwpos]
    simpa only [mul_comm] using hterm
  have hDlim : Tendsto (fun n => D j (ψ n) ω) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_ratio
      (fun n => hD_nonneg j (ψ n) ω) hDj_le
  have hexp : Tendsto (fun n => ENNReal.expNeg (X j (ψ n) ω)) atTop
      (𝓝 (ENNReal.expNeg (Z j ω))) := tendsto_iff_dist_tendsto_zero.2 hDlim
  exact ENNReal.tendsto_expNeg_iff.mp hexp

/-- Check of `TendstoInMeasureVague`: for a sequence of random measures on a separable metric
space, it says that every subsequence has a further subsequence that converges almost surely for
the vague topology. -/
theorem tendstoInMeasureVague_iff_forall_exists_subseq
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {η : ℕ → Ω → Measure S} {θ : Ω → Measure S}
    (hη : ∀ n, IsRandomMeasure (η n) P) (hθ : IsRandomMeasure θ P) :
    TendstoInMeasureVague η atTop θ P ↔ ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ (η (φ (ψ n)) ω).boundedlyFiniteVersion) atTop
        (𝓝 (θ ω).boundedlyFiniteVersion) := by
  constructor
  · intro h φ hφ
    obtain ⟨g, hg, -, hemb⟩ :=
      Kallenberg.Internal.VagueConvergence.exists_seq_isEmbedding_lintegral (S := S) (T := ∅)
        Set.countable_empty (by simp)
    let X : ℕ → ℕ → Ω → ℝ≥0∞ := fun j n ω => ∫⁻ s, g j s ∂η n ω
    let Z : ℕ → Ω → ℝ≥0∞ := fun j ω => ∫⁻ s, g j s ∂θ ω
    have hX : ∀ j, TendstoInMeasureENNReal (fun n ω => X j (φ n) ω) atTop (Z j) P := by
      intro j
      have hgT : TendstoInMeasure P (fun n ω => ENNReal.expNeg (X j n ω)) atTop
          (fun ω => ENNReal.expNeg (Z j ω)) := h (g j) (hg j)
      exact hgT.comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hconv⟩ :=
      exists_strictMono_subseq_forall_tendsto_ae_of_tendstoInMeasureENNReal hX
    refine ⟨ψ, hψ, ?_⟩
    have hηbf : ∀ᵐ ω ∂P, ∀ n, (η (φ (ψ n)) ω).IsBoundedlyFinite := by
      rw [ae_all_iff]
      exact fun n => (hη (φ (ψ n))).ae_isBoundedlyFinite
    filter_upwards [hconv, hηbf, hθ.ae_isBoundedlyFinite] with ω hconvω hηbfω hθbfω
    let ν : BoundedlyFiniteMeasure S := (θ ω).boundedlyFiniteVersion
    let μ : ℕ → BoundedlyFiniteMeasure S := fun n => (η (φ (ψ n)) ω).boundedlyFiniteVersion
    let F : BoundedlyFiniteMeasure S → ℕ → ℝ≥0∞ := fun μ j => ∫⁻ s, g j s ∂μ.toMeasure
    have hF : Tendsto (F ∘ μ) atTop (𝓝 (F ν)) := by
      rw [tendsto_pi_nhds]
      intro j
      have hleft : ∀ n, (F ∘ μ) n j = ∫⁻ s, g j s ∂η (φ (ψ n)) ω := by
        intro n
        dsimp only [Function.comp_apply, F, μ]
        rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (hηbfω n)]
      have hright : (F ν) j = ∫⁻ s, g j s ∂θ ω := by
        dsimp only [F, ν]
        rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hθbfω]
      have h1 := (hconvω j).congr (fun n => (hleft n).symm)
      simpa only [hright] using h1
    have hembF : Topology.IsEmbedding F := hemb
    exact hembF.tendsto_nhds_iff.mpr hF
  · intro h f hf
    have hf_meas : Measurable (fun s : S => (f s : ℝ≥0∞)) :=
      ENNReal.continuous_coe.measurable.comp hf.continuous.measurable
    have hmeas : ∀ ξ : Ω → Measure S, Measurable ξ →
        AEMeasurable (fun ω => ∫⁻ s, f s ∂ξ ω) P := fun ξ hξ =>
      ((Measure.measurable_lintegral hf_meas).comp hξ).aemeasurable
    have hX_meas : ∀ n, AEMeasurable (fun ω => ∫⁻ s, f s ∂η n ω) P :=
      fun n => hmeas (η n) (hη n).measurable
    have hθ_meas : AEMeasurable (fun ω => ∫⁻ s, f s ∂θ ω) P :=
      hmeas θ hθ.measurable
    refine (tendstoInMeasureENNReal_iff_forall_exists_subseq hX_meas hθ_meas).mpr ?_
    intro φ hφ
    obtain ⟨ψ, hψ, hconv⟩ := h φ hφ
    refine ⟨ψ, hψ, ?_⟩
    have hηbf : ∀ᵐ ω ∂P, ∀ n, (η (φ (ψ n)) ω).IsBoundedlyFinite := by
      rw [ae_all_iff]
      exact fun n => (hη (φ (ψ n))).ae_isBoundedlyFinite
    filter_upwards [hconv, hηbf, hθ.ae_isBoundedlyFinite] with ω hconvω hηbfω hθbfω
    have hint := (Kallenberg.Internal.VagueConvergence.tendsto_boundedlyFiniteMeasure_iff.mp hconvω) f hf
    have hleft : ∀ n, ∫⁻ s, f s ∂(η (φ (ψ n)) ω).boundedlyFiniteVersion.toMeasure =
        ∫⁻ s, f s ∂η (φ (ψ n)) ω := fun n => by
      rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (hηbfω n)]
    have hright : ∫⁻ s, f s ∂(θ ω).boundedlyFiniteVersion.toMeasure =
        ∫⁻ s, f s ∂θ ω := by
      rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hθbfω]
    have h1 := hint.congr hleft
    simpa only [hright] using h1

end Kallenberg.Internal.ErgodicTheory
