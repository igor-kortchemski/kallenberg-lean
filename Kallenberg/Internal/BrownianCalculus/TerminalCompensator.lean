/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps

/-! # Terminal integrals and compensator approximation

Terminal integrals under L¹ convergence, dyadic grids, path measures, and the approximation of
continuous compensators. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section Terminal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A Euclidean continuous local martingale has continuous local martingale coordinates. -/
private theorem isContinuousLocalMartingale_euclidean_apply {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hM : IsContinuousLocalMartingale 𝓕 P M) (i : Fin d) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ M t ω i :=
  isContinuousLocalMartingale_comp_continuousLinearMap hM (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- A finite weighted sum of continuous local martingales is a continuous local martingale, and the
weighted sum of their covariations with a fixed continuous local martingale is a covariation of the
sum. -/
private lemma isCovariation_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    {M C : ι → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hM : ∀ i ∈ s, IsContinuousLocalMartingale 𝓕 P (M i))
    (hC : ∀ i ∈ s, IsCovariation 𝓕 P (M i) N (C i)) (h𝓕 : 𝓕.IsCompleteFor P) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (∑ i ∈ s, a i * M i t ω)) ∧
      IsCovariation 𝓕 P (fun t ω ↦ (∑ i ∈ s, a i * M i t ω)) N
        (fun t ω ↦ (∑ i ∈ s, a i * C i t ω)) := by
  classical
  revert hM hC
  refine Finset.induction_on s ?base ?step
  · intro hM hC
    obtain ⟨hzeroM, -, hzeroC⟩ :=
      isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ => (0 : ℝ)) measurable_const
    refine ⟨?_, ?_⟩
    · refine IsContinuousLocalMartingale.congr h𝓕 hzeroM (.of_forall fun t ω => ?_)
      simp
    · refine IsCovariation.congr h𝓕 (hzeroC N hN) (.of_forall fun t ω => ?_)
        (Indistinguishable.refl P N) (.of_forall fun t ω => ?_)
      · simp
      · simp
  · intro i s hi ih hM hC
    obtain ⟨hML, hCL⟩ := ih (fun j hj => hM j (Finset.mem_insert_of_mem hj))
      (fun j hj => hC j (Finset.mem_insert_of_mem hj))
    have hMi := hM i (Finset.mem_insert_self i s)
    have hCi := hC i (Finset.mem_insert_self i s)
    have hsumM : IsContinuousLocalMartingale 𝓕 P
        (fun t ω => 1 * (∑ j ∈ s, a j * M j t ω) + a i * M i t ω) :=
      IsContinuousLocalMartingale.add h𝓕 (IsContinuousLocalMartingale.const_mul hML 1)
        (IsContinuousLocalMartingale.const_mul hMi (a i))
    have hsumC : IsCovariation 𝓕 P
        (fun t ω => 1 * (∑ j ∈ s, a j * M j t ω) + a i * M i t ω) N
        (fun t ω => 1 * (∑ j ∈ s, a j * C j t ω) + a i * C i t ω) :=
      isCovariation_linear h𝓕 hML hMi hN hCL hCi 1 (a i)
    refine ⟨?_, ?_⟩
    · refine IsContinuousLocalMartingale.congr h𝓕 hsumM (.of_forall fun ω t => ?_)
      dsimp only
      rw [Finset.sum_insert hi]
      simp only [one_mul]
      ring
    · refine IsCovariation.congr h𝓕 hsumC (.of_forall fun ω t => ?_) (Indistinguishable.refl P N)
        (.of_forall fun ω t => ?_)
      · dsimp only
        rw [Finset.sum_insert hi]
        simp only [one_mul]
        ring
      · dsimp only
        rw [Finset.sum_insert hi]
        simp only [one_mul]
        ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- If a function of time is nondecreasing and converges to a real limit at infinity, its terminal
value is finite. -/
private lemma terminalValue_lt_top_of_monotone_tendsto {V : ℝ≥0 → Ω → ℝ} {l : ℝ} {ω : Ω}
    (hmono : Monotone fun u : ℝ≥0 ↦ V u ω) (hlim : Tendsto (fun u : ℝ≥0 ↦ V u ω) atTop (𝓝 l)) :
    terminalValue V ω < ⊤ := by
  have hle : ∀ u : ℝ≥0, V u ω ≤ l := fun u ↦
    ge_of_tendsto hlim (eventually_atTop.2 ⟨u, fun v hv ↦ hmono hv⟩)
  refine lt_of_le_of_lt (iSup_le fun u ↦ ENNReal.ofReal_le_ofReal (hle u)) ENNReal.ofReal_lt_top

/-- Given a family of integrands with a finite quadratic variation limit, the stochastic integrals
exist and their sum converges almost surely. -/
private theorem exists_isStochasticIntegral_sum_and_ae_tendsto_of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hM : IsContinuousLocalMartingale 𝓕 P M)
    {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    {U : Fin d → ℝ≥0 → Ω → ℝ}
    (hU : ∀ i, IsMartingaleIntegrand 𝓕 P (fun r ω ↦ M r ω i) (U i))
    {ρtt : Ω → ℝ}
    (hρ : ∀ᵐ ω ∂P, Tendsto
      (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω)
      atTop (𝓝 (ρtt ω))) :
    ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U i) (J i)) ∧
        ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun u ↦ ∑ i, J i u ω) atTop (𝓝 l) := by
  classical
  have hMi : ∀ i, IsContinuousLocalMartingale 𝓕 P (fun r ω ↦ M r ω i) :=
    isContinuousLocalMartingale_euclidean_apply hM
  choose J hJ using fun i ↦ exists_isStochasticIntegral h𝓕 (hMi i) (hU i)
  let N : ℝ≥0 → Ω → ℝ := fun u ω ↦ ∑ i, J i u ω
  have hJlm : ∀ i, IsContinuousLocalMartingale 𝓕 P (J i) := fun i ↦ (hJ i).1.isContinuousLocalMartingale
  have hNlm : IsContinuousLocalMartingale 𝓕 P N := by
    have hsum := (isCovariation_finset_sum Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
      (M := J) (C := fun _ ↦ fun _ _ ↦ (0 : ℝ)) (N := fun _ _ ↦ (0 : ℝ))
      (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
      (fun i _ ↦ hJlm i)
      (fun i _ ↦ by
        obtain ⟨-, -, hC0⟩ :=
          isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
        exact isCovariation_comm.1 (hC0 (J i) (hJlm i))) h𝓕).1
    refine IsContinuousLocalMartingale.congr h𝓕 hsum (.of_forall fun ω u ↦ ?_)
    simp [N]
  let W : ℝ≥0 → Ω → ℝ := fun u ω ↦
    ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω
  have hCov_ij : ∀ i j, IsCovariation 𝓕 P (J i) (J j)
      (fun u ω ↦ finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω) :=
    fun i j ↦ isCovariation_isStochasticIntegral h𝓕 (hJ i).1 (hJ j).1 (hQ i j)
  have hCov_i : ∀ j, IsCovariation 𝓕 P N (J j)
      (fun u ω ↦ ∑ i, finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω) := by
    intro j
    have hsum := (isCovariation_finset_sum Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
      (M := J) (C := fun i ↦ fun u ω ↦ finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω)
      (N := J j) (hJlm j) (fun i _ ↦ hJlm i) (fun i _ ↦ hCov_ij i j) h𝓕).2
    refine IsCovariation.congr h𝓕 hsum (.of_forall fun ω u ↦ ?_)
      (Indistinguishable.refl P (J j)) (.of_forall fun ω u ↦ ?_)
    · simp [N]
    · simp only [one_mul]
  have hCov_W : IsCovariation 𝓕 P N N W := by
    have hsum := (isCovariation_finset_sum Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
      (M := J) (C := fun j ↦ fun u ω ↦ ∑ i, finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω)
      (N := N) hNlm (fun j _ ↦ hJlm j) (fun j _ ↦ isCovariation_comm.1 (hCov_i j)) h𝓕).2
    have hsum' : IsCovariation 𝓕 P N N (fun u ω ↦ ∑ j, ∑ i,
        finiteVariationIntegral (fun r ω ↦ U i r ω * U j r ω) (Q i j) u ω) := by
      refine IsCovariation.congr h𝓕 hsum (.of_forall fun ω u ↦ ?_) (Indistinguishable.refl P N)
        (.of_forall fun ω u ↦ ?_)
      · simp [N]
      · simp only [one_mul]
    refine IsCovariation.congr h𝓕 hsum' (Indistinguishable.refl P N) (Indistinguishable.refl P N)
      (.of_forall fun ω u ↦ ?_)
    simp only [W]
    exact Finset.sum_comm
  have hmono : ∀ᵐ ω ∂P, Monotone fun u ↦ W u ω :=
    (isCovariation_self_monotone h𝓕 hNlm).1 W hCov_W
  have hterm_lt : ∀ᵐ ω ∂P, terminalValue W ω < ⊤ := by
    filter_upwards [hmono, hρ] with ω hmonoω hlimω
    exact terminalValue_lt_top_of_monotone_tendsto hmonoω hlimω
  have hconv : ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun u ↦ ∑ i, J i u ω) atTop (𝓝 l) := by
    filter_upwards [ae_tendsto_of_terminalValue_lt_top h𝓕 hNlm hCov_W, hterm_lt] with ω hω hlt
    exact hω hlt
  exact ⟨J, fun i ↦ (hJ i).1, hconv⟩

/-- [kallenberg2021], Proposition 19.14, the integrals: let `M` be a continuous local martingale in
`ℝ^d` with `Q i j = [M^i, M^j]`, and let `U t i` be in `L(M^i)`, for `t` in any set `T`. If the
integrals `∑_{i, j} ∫_0^u U_t^i U_t^j d[M^i, M^j]` have a finite limit as `u → ∞`, almost surely,
for each `t`, then the integrals `X_t = ∑_i ∫_0^∞ U_t^i dM^i` exist. -/
theorem exists_isTerminalIntegral_of_tendsto {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Q : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    {U : T → Fin d → ℝ≥0 → Ω → ℝ} {ρ : T → T → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hQ : ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) (Q i j))
    (hU : ∀ t i, IsMartingaleIntegrand 𝓕 P (fun r ω ↦ M r ω i) (U t i))
    (hρ : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun u ↦ ∑ i, ∑ j, finiteVariationIntegral (fun r ω ↦ U t i r ω * U t j r ω) (Q i j) u ω)
      atTop (𝓝 (ρ t t ω))) :
    ∃ X : T → Ω → ℝ, ∀ t, IsTerminalIntegral 𝓕 P (fun i r ω ↦ M r ω i) (U t) (X t) := by
  classical
  have hchoice : ∀ t : T, ∃ J : Fin d → ℝ≥0 → Ω → ℝ,
      (∀ i, IsStochasticIntegral 𝓕 P (fun r ω ↦ M r ω i) (U t i) (J i)) ∧
        ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun u ↦ ∑ i, J i u ω) atTop (𝓝 l) :=
    fun t ↦ exists_isStochasticIntegral_sum_and_ae_tendsto_of_tendsto h𝓕 hM hQ (hU t) (hρ t)
  choose J hJ using hchoice
  let X : T → Ω → ℝ := fun t ω ↦
    if h : ∃ l : ℝ, Tendsto (fun u ↦ ∑ i, J t i u ω) atTop (𝓝 l) then h.choose else 0
  refine ⟨X, fun t ↦ ?_⟩
  refine ⟨J t, (hJ t).1, ?_⟩
  filter_upwards [(hJ t).2] with ω hω
  have hex : ∃ l : ℝ, Tendsto (fun u ↦ ∑ i, J t i u ω) atTop (𝓝 l) := hω
  simp only [X, dite_eq_left hex]
  exact hex.choose_spec

end Terminal

section Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-! ### Dyadic grids and path measures -/

/-- The `k`-th point of the `n`-th dyadic grid, `k / 2^n`. -/
noncomputable def dyadicTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 ^ n : ℝ≥0)
/-- Under the stated hypotheses, proves `dyadicTime n 0 = 0`. -/
lemma dyadicTime_zero (n : ℕ) : dyadicTime n 0 = 0 := by
  simp [dyadicTime]
/-- Under the stated hypotheses, proves `StrictMono (dyadicTime n)`. -/
lemma dyadicTime_strictMono (n : ℕ) : StrictMono (dyadicTime n) := by
  intro a b hab
  unfold dyadicTime
  exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)
/-- Under the stated hypotheses, proves `Monotone (dyadicTime n)`. -/
lemma dyadicTime_mono (n : ℕ) : Monotone (dyadicTime n) :=
  (dyadicTime_strictMono n).monotone
/-- Under the stated hypotheses, proves `Tendsto (dyadicTime n) atTop atTop`. -/
lemma dyadicTime_tendsto_atTop (n : ℕ) : Tendsto (dyadicTime n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨k, hk⟩ := exists_nat_gt (b * (2 ^ n : ℝ≥0))
  refine ⟨k, fun j hj => ?_⟩
  have hk1 : b * (2 ^ n : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast hk
  have hj1 : (k : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hj
  unfold dyadicTime
  rw [le_div_iff₀ (by positivity)]
  exact (hk1.le).trans hj1

/-- The right dyadic clamp `2⁻ⁿ ⌈2ⁿ s⌉`. -/
noncomputable def rightDyadicClamp (n : ℕ) (s : ℝ≥0) : ℝ≥0 :=
  dyadicTime n (Nat.ceil ((2 ^ n : ℝ≥0) * s))
/-- Under the stated hypotheses, proves `s ≤ rightDyadicClamp n s`. -/
lemma rightDyadicClamp_ge (n : ℕ) (s : ℝ≥0) :
    s ≤ rightDyadicClamp n s := by
  have h : (2 ^ n : ℝ≥0) * s ≤ (Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) :=
    Nat.le_ceil ((2 ^ n : ℝ≥0) * s)
  unfold rightDyadicClamp dyadicTime
  rw [le_div_iff₀ (by positivity)]
  calc
    s * (2 ^ n : ℝ≥0) = (2 ^ n : ℝ≥0) * s := mul_comm _ _
    _ ≤ (Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) := h
/-- Under the stated hypotheses, proves `rightDyadicClamp n s < s + (2 ^ n : ℝ≥0)⁻¹`. -/
lemma rightDyadicClamp_lt_add (n : ℕ) (s : ℝ≥0) :
    rightDyadicClamp n s < s + (2 ^ n : ℝ≥0)⁻¹ := by
  have h : ((Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s + 1 :=
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * s)
  unfold rightDyadicClamp dyadicTime
  rw [div_lt_iff₀ (by positivity)]
  calc
    ((Nat.ceil ((2 ^ n : ℝ≥0) * s) : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s + 1 := h
    _ = (s + (2 ^ n : ℝ≥0)⁻¹) * (2 ^ n : ℝ≥0) := by field_simp
/-- Under the stated hypotheses, proves `Tendsto (fun n : ℕ => rightDyadicClamp n s) atTop (𝓝 s)`.
-/
lemma rightDyadicClamp_tendsto (s : ℝ≥0) :
    Tendsto (fun n : ℕ => rightDyadicClamp n s) atTop (𝓝 s) := by
  have hpow_top : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ≥0) < 2)
  have hinv : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow_top
  have hhigh : Tendsto (fun n : ℕ => s + (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).add hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhigh
    (fun n => rightDyadicClamp_ge n s) (fun n => (rightDyadicClamp_lt_add n s).le)
/-- Under the stated hypotheses, proves `rightDyadicClamp n s = dyadicTime n (k + 1)`. -/
lemma rightDyadicClamp_eq_of_mem_Ioc {n k : ℕ} {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))) :
    rightDyadicClamp n s = dyadicTime n (k + 1) := by
  have hs1' : (k : ℝ≥0) / (2 ^ n : ℝ≥0) < s := hs.1
  have hs2' : s ≤ ((k + 1 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) := hs.2
  have hk_lt : (k : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs1'
    rwa [mul_comm] at h
  have hxn_le : (2 ^ n : ℝ≥0) * s ≤ (k + 1 : ℕ) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ≥0) < (2 ^ n : ℝ≥0))).1 hs2'
    rwa [mul_comm] at h
  have hceil : Nat.ceil ((2 ^ n : ℝ≥0) * s) = k + 1 := by
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).2 ⟨?_, ?_⟩
    · simpa using hk_lt
    · simpa using hxn_le
  unfold rightDyadicClamp
  rw [hceil]
/-- Under the stated hypotheses, proves `Measurable (dyadicTime n)`. -/
lemma measurable_dyadicTime (n : ℕ) : Measurable (dyadicTime n) :=
  measurable_of_countable (dyadicTime n)
/-- Under the stated hypotheses, proves `Measurable (rightDyadicClamp n)`. -/
lemma measurable_rightDyadicClamp (n : ℕ) : Measurable (rightDyadicClamp n) := by
  have hceil : Measurable fun s : ℝ≥0 => Nat.ceil ((2 ^ n : ℝ≥0) * s) :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  exact (measurable_dyadicTime n).comp hceil
/-- Under the stated hypotheses, proves `pathMeasure a = ha_mono.stieltjesFunction.measure`. -/
lemma pathMeasure_eq_stieltjesFunction_measure {a : ℝ≥0 → ℝ} (ha_mono : Monotone a) :
    pathMeasure a = ha_mono.stieltjesFunction.measure := by
  simp [pathMeasure, ha_mono]
/-- Under the stated hypotheses, proves `(ha_mono.stieltjesFunction : ℝ≥0 → ℝ) = a`. -/
lemma stieltjesFunction_eq_of_rightContinuous {a : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a) :
    (ha_mono.stieltjesFunction : ℝ≥0 → ℝ) = a := by
  funext s
  rw [ha_mono.stieltjesFunction_eq s]
  exact (ha_mono.continuousWithinAt_Ioi_iff_rightLim_eq).mp (ha_rc s)
/-- Under the stated hypotheses, proves `pathMeasure a (Set.Ioc s t) = ENNReal.ofReal (a t - a s)`.
-/
lemma pathMeasure_Ioc {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    (ha_rc : IsRightContinuous a) (s t : ℝ≥0) :
    pathMeasure a (Set.Ioc s t) = ENNReal.ofReal (a t - a s) := by
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono, StieltjesFunction.measure_Ioc,
    stieltjesFunction_eq_of_rightContinuous ha_mono ha_rc]
/-- Under the stated hypotheses, proves `pathMeasure a {0} = 0`. -/
lemma pathMeasure_singleton_zero {a : ℝ≥0 → ℝ} (ha_mono : Monotone a) :
    pathMeasure a {0} = 0 := by
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono, StieltjesFunction.measure_singleton]
  have hbot : Function.leftLim (ha_mono.stieltjesFunction : ℝ≥0 → ℝ) 0 =
      ha_mono.stieltjesFunction 0 :=
    leftLim_eq_of_isBot (f := (ha_mono.stieltjesFunction : ℝ≥0 → ℝ)) (a := 0)
      (fun b => by positivity)
  rw [hbot, sub_self, ENNReal.ofReal_zero]
/-- Under the stated hypotheses, proves `IsFiniteMeasure (pathMeasure a)`. -/
lemma pathMeasure_isFiniteMeasure {a : ℝ≥0 → ℝ} (ha_mono : Monotone a)
    {M : ℝ} (ha_bdd : ∀ t, 0 ≤ a t ∧ a t ≤ M) :
    IsFiniteMeasure (pathMeasure a) := by
  have hM : 0 ≤ M := (ha_bdd 0).1.trans (ha_bdd 0).2
  rw [pathMeasure_eq_stieltjesFunction_measure ha_mono]
  refine ha_mono.stieltjesFunction.isFiniteMeasure_of_forall_abs_le (C := M) ?_
  intro x
  rw [ha_mono.stieltjesFunction_eq x]
  have hlow : 0 ≤ Function.rightLim a x := by
    have h := ha_mono.le_rightLim (x := x) (y := 0) (by positivity : (0 : ℝ≥0) ≤ x)
    exact (ha_bdd 0).1.trans h
  have hhigh : Function.rightLim a x ≤ M := by
    have h := ha_mono.rightLim_le (x := x + 1) (y := x) (lt_add_one x)
    exact h.trans (ha_bdd (x + 1)).2
  rw [abs_le]
  exact ⟨by linarith, hhigh⟩

/-! ### Terminal values of increasing processes -/

/-- Under the stated hypotheses, proves `Measurable (terminalValue A)`. -/
lemma measurable_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hmono : ∀ ω, Monotone fun t ↦ A t ω) (hmeas : ∀ t, Measurable (A t)) :
    Measurable (terminalValue A) := by
  have hEq : terminalValue A = fun ω => ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω) := by
    funext ω
    exact terminalValue_eq_iSup_nat_of_monotone hmono ω
  rw [hEq]
  exact Measurable.iSup fun n => (hmeas n).ennreal_ofReal
/-- Under the stated hypotheses, proves `0 ≤ (terminalValue A ω).toReal`. -/
lemma processLimit_nonneg {A : ℝ≥0 → Ω → ℝ} (ω : Ω) :
    0 ≤ (terminalValue A ω).toReal :=
  ENNReal.toReal_nonneg

omit [IsProbabilityMeasure P] in
private lemma le_terminalValue_toReal_ae {A : ℝ≥0 → Ω → ℝ}
    (hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, A t ω ≤ (terminalValue A ω).toReal := by
  filter_upwards [hfin] with ω hω
  have ht : ENNReal.ofReal (A t ω) ≤ terminalValue A ω :=
    le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
  exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 ht

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tendsto_nat_terminalValue_ae {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => A (n : ℝ≥0) ω) atTop
      (𝓝 (terminalValue A ω).toReal) := by
  filter_upwards [hfin] with ω hfinω
  have hmono : Monotone fun t : ℝ≥0 => A t ω := hA.mono ω
  have hnonneg : ∀ t, 0 ≤ A t ω := fun t => by
    have h : A 0 ω ≤ A t ω := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA.zero ω] at h
  have hEnnTend : Tendsto (fun n : ℕ => ENNReal.ofReal (A (n : ℝ≥0) ω)) atTop
      (𝓝 (terminalValue A ω)) := by
    rw [terminalValue_eq_iSup_nat_of_monotone hA.mono ω]
    exact tendsto_atTop_iSup (fun i j hij => ENNReal.ofReal_le_ofReal (hmono (Nat.cast_le.2 hij)))
  have hcont := (ENNReal.continuousAt_toReal hfinω.ne).tendsto.comp hEnnTend
  have hEq : (fun n : ℕ => (ENNReal.ofReal (A (n : ℝ≥0) ω)).toReal) =
      fun n : ℕ => A (n : ℝ≥0) ω := by
    funext n
    exact ENNReal.toReal_ofReal (hnonneg n)
  simpa [Function.comp_def, hEq] using hcont

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma integrable_terminalValue_toReal_of_hasIntegrableLimit
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) (hint : HasIntegrableLimit P A) :
    Integrable (fun ω => (terminalValue A ω).toReal) P := by
  have hmeas_tv : Measurable (terminalValue A) :=
    measurable_terminalValue hA.mono (fun t => (hA.adapted t).mono (𝓕.le t) le_rfl)
  have hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤ := ae_lt_top hmeas_tv hint.ne
  have hEq : (fun ω => ENNReal.ofReal ((terminalValue A ω).toReal)) =ᵐ[P] terminalValue A := by
    filter_upwards [hfin] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hne : (∫⁻ ω, ENNReal.ofReal ((terminalValue A ω).toReal) ∂P) ≠ ⊤ := by
    rw [lintegral_congr_ae hEq]
    exact hint.ne
  have hmeasL : Measurable fun ω => (terminalValue A ω).toReal := hmeas_tv.ennreal_toReal
  exact (lintegral_ofReal_ne_top_iff_integrable hmeasL.aestronglyMeasurable
    (Eventually.of_forall fun ω => processLimit_nonneg ω)).1 hne

omit [𝓕.IsRightContinuous] in
private lemma integral_mul_eq_sum_dyadic
    {Y R : ℝ≥0 → Ω → ℝ} {M : Ω → ℝ} (hY : Martingale Y 𝓕 P) (hR : IsIncreasingProcess 𝓕 R)
    {C : ℝ}
    (hYbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω ∧ Y t ω ≤ C)
    (hMint : Integrable M P)
    (hRbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ R t ω ∧ R t ω ≤ M ω)
    (n K : ℕ) :
    ∫ ω, Y (dyadicTime n (K + 1)) ω * R (dyadicTime n (K + 1)) ω ∂P =
      ∑ k ∈ Finset.range (K + 1),
        ∫ ω, Y (dyadicTime n (k + 1)) ω *
          (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) ∂P := by
  classical
  let t := dyadicTime n
  have hYint : ∀ k : ℕ, Integrable (Y (t k)) P := fun k => hY.integrable (t k)
  have hRint : ∀ k : ℕ, Integrable (R (t k)) P := by
    intro k
    have hmeas : AEStronglyMeasurable (R (t k)) P :=
      ((hR.adapted (t k)).mono (𝓕.le (t k)) le_rfl).aestronglyMeasurable
    refine hMint.mono' hmeas ?_
    filter_upwards [hRbd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hω (t k)).1]
    exact (hω (t k)).2
  have hYR_int : ∀ k : ℕ, Integrable (fun ω => Y (t k) ω * R (t k) ω) P := by
    intro k
    refine ((hRint k).mul_bdd (c := C) (g := fun ω => Y (t k) ω) ?_ ?_).congr
      (Eventually.of_forall fun ω => ?_)
    · exact ((hY.stronglyAdapted (t k)).mono (𝓕.le (t k))).aestronglyMeasurable
    · filter_upwards [hYbd] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hω (t k)).1]
      exact (hω (t k)).2
    · ring
  have hT2_int : ∀ k : ℕ, Integrable (fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω)) P := by
    intro k
    refine (hRint k).mul_bdd (c := 2 * C)
      (g := fun ω => Y (t (k + 1)) ω - Y (t k) ω) ?_ ?_
    · exact (((hY.stronglyAdapted (t (k + 1))).mono (𝓕.le (t (k + 1)))).sub
        ((hY.stronglyAdapted (t k)).mono (𝓕.le (t k)))).aestronglyMeasurable
    · filter_upwards [hYbd] with ω hω
      have h1 := hω (t (k + 1))
      have h2 := hω (t k)
      rw [Real.norm_eq_abs]
      calc
        |Y (t (k + 1)) ω - Y (t k) ω| ≤ |Y (t (k + 1)) ω| + |Y (t k) ω| := abs_sub _ _
        _ = Y (t (k + 1)) ω + Y (t k) ω := by rw [abs_of_nonneg h1.1, abs_of_nonneg h2.1]
        _ ≤ C + C := by linarith [h1.2, h2.2]
        _ = 2 * C := by ring
  have hT1_int : ∀ k : ℕ, Integrable (fun ω => Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω)) P := by
    intro k
    have hRdiff : Integrable (fun ω => R (t (k + 1)) ω - R (t k) ω) P :=
      (hRint (k + 1)).sub (hRint k)
    refine ((hRdiff.mul_bdd (c := C) (g := fun ω => Y (t (k + 1)) ω) ?_ ?_)).congr
      (Eventually.of_forall fun ω => ?_)
    · exact ((hY.stronglyAdapted (t (k + 1))).mono (𝓕.le (t (k + 1)))).aestronglyMeasurable
    · filter_upwards [hYbd] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hω (t (k + 1))).1]
      exact (hω (t (k + 1))).2
    · ring
  have hzero : ∀ k : ℕ, ∫ ω, R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) ∂P = 0 := by
    intro k
    have hdiff_int : Integrable (fun ω => Y (t (k + 1)) ω - Y (t k) ω) P :=
      (hYint (k + 1)).sub (hYint k)
    have hprod_int := hT2_int k
    have hcond_zero : P[Y (t (k + 1)) - Y (t k) | 𝓕 (t k)] =ᵐ[P] 0 := by
      filter_upwards [condExp_sub (hYint (k + 1)) (hYint k) (𝓕 (t k)),
        hY.condExp_ae_eq (dyadicTime_mono n (Nat.le_succ k)),
        hY.condExp_ae_eq (le_refl (t k))] with ω hsub hce1 hce2
      dsimp only [t] at hsub hce1 hce2 ⊢
      simp only [Nat.succ_eq_add_one] at hce1
      simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
      rw [hsub, hce1, hce2, sub_self]
    have hpull := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 (t k))
      (f := R (t k)) (g := fun ω => Y (t (k + 1)) ω - Y (t k) ω)
      (hR.adapted (t k)).stronglyMeasurable hprod_int hdiff_int
    have hcongr : P[fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) | 𝓕 (t k)] =ᵐ[P] 0 := by
      filter_upwards [hpull, hcond_zero] with ω hp hz
      have hp' : P[fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) | 𝓕 (t k)] ω = 0 := by
        have hfun : (fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω)) =
            R (t k) * (fun ω => Y (t (k + 1)) ω - Y (t k) ω) := rfl
        rw [hfun, hp]
        simp only [Pi.mul_apply]
        have hz' : P[fun ω => Y (t (k + 1)) ω - Y (t k) ω | 𝓕 (t k)] ω = 0 := hz
        rw [hz', mul_zero]
      rw [hp']
      rfl
    have hFin : IsFiniteMeasure P := inferInstance
    have hSFF : SigmaFiniteFiltration P 𝓕 := IsFiniteMeasure.sigmaFiniteFiltration P 𝓕
    have hSF : SigmaFinite (P.trim (𝓕.le (t k))) := hSFF.SigmaFinite (t k)
    calc
      ∫ ω, R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) ∂P
          = ∫ ω, P[fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) | 𝓕 (t k)] ω ∂P :=
              (integral_condExp (μ := P) (m := 𝓕 (t k)) (m₀ := m)
                (f := fun ω => R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω)) (𝓕.le (t k))).symm
      _ = 0 := by
        rw [integral_congr_ae hcongr]
        simp
  have hstep : ∀ k : ℕ, (∫ ω, Y (t (k + 1)) ω * R (t (k + 1)) ω ∂P) -
      (∫ ω, Y (t k) ω * R (t k) ω ∂P) =
      ∫ ω, Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω) ∂P := by
    intro k
    have hT1 := hT1_int k
    have hT2 := hT2_int k
    calc
      (∫ ω, Y (t (k + 1)) ω * R (t (k + 1)) ω ∂P) -
          (∫ ω, Y (t k) ω * R (t k) ω ∂P)
          = ∫ ω, (Y (t (k + 1)) ω * R (t (k + 1)) ω - Y (t k) ω * R (t k) ω) ∂P :=
              (integral_sub (hYR_int (k + 1)) (hYR_int k)).symm
      _ = ∫ ω, (Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω) +
            R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω)) ∂P :=
              integral_congr_ae (.of_forall fun ω => by ring)
      _ = ∫ ω, Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω) ∂P +
            ∫ ω, R (t k) ω * (Y (t (k + 1)) ω - Y (t k) ω) ∂P := integral_add hT1 hT2
      _ = ∫ ω, Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω) ∂P := by
            rw [hzero k, add_zero]
  have h0 : (∫ ω, Y (t 0) ω * R (t 0) ω ∂P) = 0 := by
    have hfun : (fun ω => Y (t 0) ω * R (t 0) ω) = fun _ => (0 : ℝ) := by
      funext ω
      dsimp [t]
      rw [dyadicTime_zero, hR.zero ω, mul_zero]
    rw [hfun]
    simp
  calc
    ∫ ω, Y (t (K + 1)) ω * R (t (K + 1)) ω ∂P
        = (∫ ω, Y (t (K + 1)) ω * R (t (K + 1)) ω ∂P) -
            (∫ ω, Y (t 0) ω * R (t 0) ω ∂P) := by rw [h0, sub_zero]
    _ = ∑ k ∈ Finset.range (K + 1),
          ((∫ ω, Y (t (k + 1)) ω * R (t (k + 1)) ω ∂P) -
            (∫ ω, Y (t k) ω * R (t k) ω ∂P)) := by
          rw [Finset.sum_range_sub (fun k => ∫ ω, Y (t k) ω * R (t k) ω ∂P) (K + 1)]
    _ = ∑ k ∈ Finset.range (K + 1),
          ∫ ω, Y (t (k + 1)) ω * (R (t (k + 1)) ω - R (t k) ω) ∂P :=
          Finset.sum_congr rfl (fun k _ => hstep k)
private lemma tsum_dyadic_mul_eq_pathIntegral {a b : ℝ≥0 → ℝ}
    (ha_mono : Monotone a) (ha_rc : IsRightContinuous a)
    (ha_nn : ∀ t, 0 ≤ a t) {M : ℝ} (ha_bdd : ∀ t, a t ≤ M)
    (hb_meas : Measurable b) {C : ℝ} (hb_bdd : ∀ t, |b t| ≤ C)
    (n : ℕ) :
    (∑' k : ℕ, b (dyadicTime n (k + 1)) * (a (dyadicTime n (k + 1)) - a (dyadicTime n k))) =
      ∫ s, b (rightDyadicClamp n s) ∂pathMeasure a := by
  classical
  let I : ℕ → Set ℝ≥0 := fun k => Set.Ioc (dyadicTime n k) (dyadicTime n (k + 1))
  let f : ℝ≥0 → ℝ := fun s => b (rightDyadicClamp n s)
  have : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono (fun t => ⟨ha_nn t, ha_bdd t⟩)
  have hf_meas : Measurable f := hb_meas.comp (measurable_rightDyadicClamp n)
  have hf_bdd : ∀ᵐ s ∂pathMeasure a, ‖f s‖ ≤ C := by
    filter_upwards with s
    rw [Real.norm_eq_abs]
    exact hb_bdd _
  have hf_int : Integrable f (pathMeasure a) := Integrable.of_bound hf_meas.aestronglyMeasurable C hf_bdd
  have hI_disj : Pairwise fun i j => Disjoint (I i) (I j) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro s hsi hsj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : dyadicTime n (i + 1) ≤ dyadicTime n j := dyadicTime_mono n (Nat.succ_le_of_lt hlt)
      exact not_lt_of_ge (le_trans hsi.2 hle) hsj.1
    · have hle : dyadicTime n (j + 1) ≤ dyadicTime n i := dyadicTime_mono n (Nat.succ_le_of_lt hgt)
      exact not_lt_of_ge (le_trans hsj.2 hle) hsi.1
  have hI_union : (⋃ k, I k) = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioi, I]
    constructor
    · rintro ⟨k, hs, _⟩
      exact lt_of_le_of_lt (by positivity : (0 : ℝ≥0) ≤ dyadicTime n k) hs
    · intro hs
      let k : ℕ := Nat.ceil ((2 ^ n : ℝ≥0) * s)
      have hxpos : 0 < (2 ^ n : ℝ≥0) * s := mul_pos (by positivity) hs
      have hkpos : 0 < k := Nat.ceil_pos.2 hxpos
      have hk_succ : k - 1 + 1 = k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ≥0) + 1 = (k : ℝ≥0) := by
        have h := congrArg (fun m : ℕ => (m : ℝ≥0)) hk_succ
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hle : s ≤ dyadicTime n k := by
        unfold dyadicTime
        rw [le_div_iff₀ (by positivity)]
        have h := Nat.le_ceil ((2 ^ n : ℝ≥0) * s)
        rw [mul_comm]
        dsimp only [k]
        exact_mod_cast h
      have hlt : dyadicTime n (k - 1) < s := by
        unfold dyadicTime
        rw [div_lt_iff₀ (by positivity)]
        have hceil_lt : (k : ℝ≥0) < (2 ^ n : ℝ≥0) * s + 1 :=
          Nat.ceil_lt_add_one (by positivity : (0 : ℝ≥0) ≤ (2 ^ n : ℝ≥0) * s)
        have hk_lt : ((k - 1 : ℕ) : ℝ≥0) < (2 ^ n : ℝ≥0) * s := by
          rw [← hcast] at hceil_lt
          exact (add_lt_add_iff_right (1 : ℝ≥0)).mp hceil_lt
        simpa [mul_comm] using hk_lt
      refine ⟨k - 1, ?_, ?_⟩
      · exact hlt
      · rwa [hk_succ]
  have hzero_ae : (fun s => (Set.Ioi 0).indicator f s) =ᵐ[pathMeasure a] f := by
    have hν0 : pathMeasure a {0} = 0 := pathMeasure_singleton_zero ha_mono
    filter_upwards [(ae_iff (μ := pathMeasure a) (p := fun s => s ≠ 0)).2 (by simpa using hν0)] with s hs
    rw [Set.indicator_of_mem]
    rcases eq_zero_or_pos (a := s) with h | h
    · exact absurd h hs
    · exact h
  have hIoi : ∫ s, f s ∂pathMeasure a = ∫ s in Set.Ioi 0, f s ∂pathMeasure a := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae hzero_ae.symm
  have hUnion : ∫ s in Set.Ioi 0, f s ∂pathMeasure a =
      ∑' k, ∫ s in I k, f s ∂pathMeasure a := by
    rw [← hI_union]
    exact integral_iUnion (fun k => measurableSet_Ioc) hI_disj hf_int.integrableOn
  have hterm : ∀ k : ℕ, ∫ s in I k, f s ∂pathMeasure a =
      b (dyadicTime n (k + 1)) * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)) := by
    intro k
    have hconst : ∀ s ∈ I k, f s = b (dyadicTime n (k + 1)) := fun s hs =>
      congrArg b (rightDyadicClamp_eq_of_mem_Ioc hs)
    rw [setIntegral_congr_fun measurableSet_Ioc hconst, setIntegral_const, smul_eq_mul,
      measureReal_def, pathMeasure_Ioc ha_mono ha_rc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (ha_mono (dyadicTime_mono n (Nat.le_succ k))))]
    ring
  calc
    (∑' k : ℕ, b (dyadicTime n (k + 1)) * (a (dyadicTime n (k + 1)) - a (dyadicTime n k)))
        = ∑' k, ∫ s in I k, f s ∂pathMeasure a := by simp_rw [hterm]
    _ = ∫ s in Set.Ioi 0, f s ∂pathMeasure a := hUnion.symm
    _ = ∫ s, f s ∂pathMeasure a := hIoi.symm

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Under the stated hypotheses, proves `pathMeasure (fun t => A t ω) Set.univ = terminalValue A ω`.
-/
lemma pathMeasure_univ_eq_terminalValue {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (ω : Ω) :
    pathMeasure (fun t => A t ω) Set.univ = terminalValue A ω := by
  have hmono : Monotone fun t : ℝ≥0 => A t ω := hA.mono ω
  have h0 : pathMeasure (fun t => A t ω) {0} = 0 := pathMeasure_singleton_zero hmono
  have hIoi : pathMeasure (fun t => A t ω) (Set.Ioi (0 : ℝ≥0)) =
      pathMeasure (fun t => A t ω) Set.univ := by
    have huniv : (Set.univ : Set ℝ≥0) = Set.Ioi 0 ∪ {0} := by
      ext s
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, true_iff]
      rcases eq_zero_or_pos (a := s) with h | h
      · exact Or.inr h
      · exact Or.inl h
    have hdisj : Disjoint (Set.Ioi (0 : ℝ≥0)) ({0} : Set ℝ≥0) :=
      Set.disjoint_left.mpr fun s hs h0' => by
        have hs0 : s = 0 := Set.mem_singleton_iff.mp h0'
        subst hs0
        exact lt_irrefl 0 hs
    rw [huniv, measure_union' hdisj measurableSet_Ioi, h0, add_zero]
  have hunion : (⋃ t : ℝ≥0, Set.Ioc 0 t) = Set.Ioi (0 : ℝ≥0) := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨t, h1, _⟩
      exact h1
    · intro h
      exact ⟨s, h, le_rfl⟩
  have hmonoSet : Monotone fun t : ℝ≥0 => Set.Ioc 0 t :=
    fun _ _ hst => Set.Ioc_subset_Ioc_right hst
  rw [← hIoi, ← hunion, hmonoSet.measure_iUnion]
  unfold terminalValue
  refine iSup_congr fun t => ?_
  rw [pathMeasure_Ioc hmono (hA.isRightContinuous ω), hA.zero ω, sub_zero]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tendsto_terminalValue_toReal_ae {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hfin : ∀ᵐ ω ∂P, terminalValue A ω < ⊤) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => A t ω) atTop (𝓝 ((terminalValue A ω).toReal)) := by
  filter_upwards [hfin, tendsto_nat_terminalValue_ae hA hfin] with ω hfinω hnat
  have hmono : Monotone fun t : ℝ≥0 => A t ω := hA.mono ω
  have hnonneg : ∀ t, 0 ≤ A t ω := fun t => by
    have h : A 0 ω ≤ A t ω := hA.mono ω (by positivity : (0 : ℝ≥0) ≤ t)
    rwa [hA.zero ω] at h
  have hbound : BddAbove (Set.range fun t : ℝ≥0 => A t ω) := by
    refine ⟨(terminalValue A ω).toReal, ?_⟩
    rintro y ⟨t, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hfinω.ne).1
      (le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t)
  have hlim_sSup : Tendsto (fun t : ℝ≥0 => A t ω) atTop
      (𝓝 (sSup (Set.range fun t : ℝ≥0 => A t ω))) :=
    tendsto_atTop_ciSup hmono hbound
  have hlim_nat_sSup : Tendsto (fun n : ℕ => A (n : ℝ≥0) ω) atTop
      (𝓝 (sSup (Set.range fun t : ℝ≥0 => A t ω))) :=
    hlim_sSup.comp tendsto_natCast_atTop_atTop
  have hsup_eq : sSup (Set.range fun t : ℝ≥0 => A t ω) = (terminalValue A ω).toReal :=
    tendsto_nhds_unique hlim_nat_sSup hnat
  simpa [hsup_eq] using hlim_sSup

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma integrable_of_isIncreasingProcess_le {A : ℝ≥0 → Ω → ℝ} {M : Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hMint : Integrable M P)
    (hbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ A t ω ∧ A t ω ≤ M ω) (t : ℝ≥0) :
    Integrable (A t) P := by
  have hmeas : AEStronglyMeasurable (A t) P :=
    ((hA.adapted t).mono (𝓕.le t) le_rfl).aestronglyMeasurable
  refine hMint.mono' hmeas ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hω t).1]
  exact (hω t).2
private lemma tendsto_pathIntegral_rightDyadicClamp {a b : ℝ≥0 → ℝ} {M C : ℝ}
    (ha_mono : Monotone a)
    (ha_nn : ∀ t, 0 ≤ a t) (ha_bdd : ∀ t, a t ≤ M)
    (hb_cont : Continuous b) (hb_nn : ∀ t, 0 ≤ b t) (hb_bdd : ∀ t, b t ≤ C) :
    Tendsto (fun n : ℕ => ∫ s, b (rightDyadicClamp n s) ∂pathMeasure a) atTop
      (𝓝 (∫ s, b s ∂pathMeasure a)) := by
  have : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono (fun t => ⟨ha_nn t, ha_bdd t⟩)
  refine tendsto_integral_of_dominated_convergence (F := fun n s => b (rightDyadicClamp n s))
    (f := b) (bound := fun _ => C) ?_ (integrable_const C) ?_ ?_
  · intro n
    exact (hb_cont.measurable.comp (measurable_rightDyadicClamp n)).aestronglyMeasurable
  · intro n
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn _)]
    exact hb_bdd _
  · filter_upwards with s
    exact hb_cont.tendsto s |>.comp (rightDyadicClamp_tendsto s)
private lemma norm_pathIntegral_le_mul {a b : ℝ≥0 → ℝ} {M C : ℝ}
    (ha_mono : Monotone a) (ha_nn : ∀ t, 0 ≤ a t) (ha_bdd : ∀ t, a t ≤ M)
    (hb_meas : Measurable b) (hb_nn : ∀ t, 0 ≤ b t) (hb_bdd : ∀ t, b t ≤ C)
    (hM : 0 ≤ M) (hpath : pathMeasure a Set.univ = ENNReal.ofReal M) :
    ‖∫ s, b s ∂pathMeasure a‖ ≤ C * M := by
  have : IsFiniteMeasure (pathMeasure a) :=
    pathMeasure_isFiniteMeasure ha_mono (fun t => ⟨ha_nn t, ha_bdd t⟩)
  have hb_meas : AEStronglyMeasurable b (pathMeasure a) := hb_meas.aestronglyMeasurable
  have hb_bdd' : ∀ᵐ s ∂pathMeasure a, ‖b s‖ ≤ C := by
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn s)]
    exact hb_bdd s
  have hb_int : Integrable b (pathMeasure a) := Integrable.of_bound hb_meas C hb_bdd'
  calc
    ‖∫ s, b s ∂pathMeasure a‖ ≤ ∫ s, ‖b s‖ ∂pathMeasure a := norm_integral_le_integral_norm b
    _ ≤ ∫ _ : ℝ≥0, C ∂pathMeasure a := by
          refine integral_mono_ae hb_int.norm (integrable_const C) ?_
          filter_upwards with s
          rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn s)]
          exact hb_bdd s
    _ = C * M := by
          rw [integral_const, smul_eq_mul, Measure.real, hpath, ENNReal.toReal_ofReal hM]
          ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tendsto_sum_dyadic_integral
    {Y R : ℝ≥0 → Ω → ℝ} {M : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hY : Martingale Y 𝓕 P) (hYbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω ∧ Y t ω ≤ C)
    (hR : IsIncreasingProcess 𝓕 R)
    (hMint : Integrable M P) (hRbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ R t ω ∧ R t ω ≤ M ω)
    (hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (n : ℕ) :
    Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
        ∫ ω, Y (dyadicTime n (k + 1)) ω *
          (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) ∂P) atTop
      (𝓝 (∫ ω, (∫ s, Y (rightDyadicClamp n s) ω ∂pathMeasure fun t => R t ω) ∂P)) := by
  classical
  let F : ℕ → Ω → ℝ := fun k ω =>
    Y (dyadicTime n (k + 1)) ω * (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω)
  have hRint : ∀ k : ℕ, Integrable (R (dyadicTime n k)) P := fun k =>
    integrable_of_isIncreasingProcess_le hR hMint hRbd _
  have hF_int : ∀ k : ℕ, Integrable (F k) P := by
    intro k
    have hRdiff : Integrable (fun ω => R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) P :=
      (hRint (k + 1)).sub (hRint k)
    refine ((hRdiff.mul_bdd (c := C) (g := fun ω => Y (dyadicTime n (k + 1)) ω) ?_ ?_)).congr
      (Eventually.of_forall fun ω => ?_)
    · exact ((hY.stronglyAdapted (dyadicTime n (k + 1))).mono (𝓕.le _)).aestronglyMeasurable
    · filter_upwards [hYbd] with ω hω
      rw [Real.norm_eq_abs, abs_of_nonneg (hω _).1]
      exact (hω _).2
    · ring
  have hMnn : ∀ᵐ ω ∂P, 0 ≤ M ω := by
    filter_upwards [hRbd] with ω hω
    have h0 := (hω 0).2
    rwa [hR.zero ω] at h0
  have hF_norm_summable : Summable fun k : ℕ => ∫ ω, ‖F k ω‖ ∂P := by
    let u : ℕ → ℝ := fun k => ∫ ω, R (dyadicTime n k) ω ∂P
    have hu_mono : Monotone u := fun i j hij =>
      integral_mono (hRint i) (hRint j) (fun ω => hR.mono ω (dyadicTime_mono n hij))
    have hu_bdd : ∀ k, u k ≤ ∫ ω, M ω ∂P := by
      intro k
      refine integral_mono_ae (hRint k) hMint ?_
      filter_upwards [hRbd] with ω hω
      exact (hω (dyadicTime n k)).2
    have hle : ∀ k : ℕ, ∫ ω, ‖F k ω‖ ∂P ≤ C * (u (k + 1) - u k) := by
      intro k
      have hpoint : ∀ᵐ ω ∂P, ‖F k ω‖ ≤ C * (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) := by
        filter_upwards [hYbd, hRbd] with ω hYω hRω
        have hYle : |Y (dyadicTime n (k + 1)) ω| ≤ C := by
          rw [abs_of_nonneg (hYω _).1]; exact (hYω _).2
        have hRdiff_nn : 0 ≤ R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω :=
          sub_nonneg.mpr (hR.mono ω (dyadicTime_mono n (Nat.le_succ k)))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hRdiff_nn]
        exact mul_le_mul hYle le_rfl hRdiff_nn hC
      have hCdiff_int : Integrable (fun ω => C * (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω)) P :=
        ((hRint (k + 1)).sub (hRint k)).const_mul C
      have hstep := integral_mono_ae (hF_int k).norm hCdiff_int hpoint
      rw [integral_const_mul, integral_sub (hRint (k + 1)) (hRint k)] at hstep
      simpa [u] using hstep
    refine summable_of_sum_range_le (fun k => integral_nonneg fun ω => norm_nonneg _)
      (c := C * ∫ ω, M ω ∂P) ?_
    intro K
    calc
      ∑ k ∈ Finset.range K, ∫ ω, ‖F k ω‖ ∂P
          ≤ ∑ k ∈ Finset.range K, C * (u (k + 1) - u k) :=
            Finset.sum_le_sum fun k _ => hle k
      _ = C * (u K - u 0) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => u k) K]
      _ = C * u K := by
            have h0 : u 0 = 0 := by
              simp [u, dyadicTime_zero, hR.zero]
            rw [h0, sub_zero]
      _ ≤ C * ∫ ω, M ω ∂P := mul_le_mul_of_nonneg_left (hu_bdd K) hC
  have hsum_int : HasSum (fun k : ℕ => ∫ ω, F k ω ∂P) (∫ ω, ∑' k : ℕ, F k ω ∂P) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_norm_summable
  have hcongr : (fun ω => ∑' k : ℕ, F k ω) =ᵐ[P]
      fun ω => ∫ s, Y (rightDyadicClamp n s) ω ∂pathMeasure fun t => R t ω := by
    filter_upwards [hYcont, hYbd, hRbd] with ω hYc hYω hRω
    exact tsum_dyadic_mul_eq_pathIntegral (hR.mono ω) (hR.isRightContinuous ω)
      (fun t => (hRω t).1) (fun t => (hRω t).2) hYc.measurable
      (fun t => by rw [abs_of_nonneg (hYω t).1]; exact (hYω t).2) n
  have hsum_final : HasSum (fun k : ℕ => ∫ ω, F k ω ∂P)
      (∫ ω, (∫ s, Y (rightDyadicClamp n s) ω ∂pathMeasure fun t => R t ω) ∂P) := by
    rw [← integral_congr_ae hcongr]
    exact hsum_int
  have hlim := hsum_final.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  simpa [F, Function.comp_def] using hlim

omit [𝓕.IsRightContinuous] in
/-- Under the stated hypotheses, proves
`∫⁻ ω, ENNReal.ofReal (Yinf ω) * terminalValue R ω ∂P = ∫⁻ ω, stieltjesLIntegral (fun s ω ↦ ENNReal.ofReal (Y s ω)) R ω ∂P`.
-/
lemma lintegral_mul_terminalValue_eq_stieltjesLIntegral
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y 𝓕 P)
    {C : ℝ} (hC : 0 ≤ C)
    (hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    (hYbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω ∧ Y t ω ≤ C)
    {Yinf : Ω → ℝ} (hYlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 (Yinf ω)))
    {R : ℝ≥0 → Ω → ℝ} (hR : IsIncreasingProcess 𝓕 R) (hRint : HasIntegrableLimit P R) :
    ∫⁻ ω, ENNReal.ofReal (Yinf ω) * terminalValue R ω ∂P =
      ∫⁻ ω, stieltjesLIntegral (fun s ω ↦ ENNReal.ofReal (Y s ω)) R ω ∂P := by
  classical
  let M : Ω → ℝ := fun ω => (terminalValue R ω).toReal
  have htv_meas : Measurable (terminalValue R) :=
    measurable_terminalValue hR.mono (fun t => (hR.adapted t).mono (𝓕.le t) le_rfl)
  have hRfin : ∀ᵐ ω ∂P, terminalValue R ω < ⊤ := ae_lt_top htv_meas hRint.ne
  have hMint : Integrable M P := integrable_terminalValue_toReal_of_hasIntegrableLimit hR hRint
  have hRbdM : ∀ᵐ ω ∂P, ∀ t, 0 ≤ R t ω ∧ R t ω ≤ M ω := by
    have hRle_nat : ∀ᵐ ω ∂P, ∀ n : ℕ, R (n : ℝ≥0) ω ≤ M ω :=
      ae_all_iff.mpr fun n => le_terminalValue_toReal_ae hRfin (n : ℝ≥0)
    filter_upwards [hRle_nat] with ω hle t
    refine ⟨?_, ?_⟩
    · have h := hR.mono ω (zero_le (a := t))
      simpa [hR.zero ω] using h
    · obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (hR.mono ω hn).trans (hle n)
  have hMnn : ∀ᵐ ω ∂P, 0 ≤ M ω := by
    filter_upwards [hRbdM] with ω hω
    have h0 := (hω 0).2
    rwa [hR.zero ω] at h0
  have hRlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => R t ω) atTop (𝓝 (M ω)) :=
    tendsto_terminalValue_toReal_ae hR hRfin
  have hYinfbd : ∀ᵐ ω ∂P, 0 ≤ Yinf ω ∧ Yinf ω ≤ C := by
    filter_upwards [hYbd, hYlim] with ω hbd hlim
    exact ⟨ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t _ => (hbd t).1⟩),
      le_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t _ => (hbd t).2⟩)⟩
  have hYinf_meas : AEMeasurable Yinf P := by
    have hlim_nat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Y (n : ℝ≥0) ω) atTop (𝓝 (Yinf ω)) := by
      filter_upwards [hYlim] with ω hlim
      exact hlim.comp tendsto_natCast_atTop_atTop
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((hY.stronglyAdapted n).mono (𝓕.le n)).measurable.aemeasurable) hlim_nat)
  have hYinf_int : Integrable Yinf P := by
    refine Integrable.of_bound hYinf_meas.aestronglyMeasurable C ?_
    filter_upwards [hYinfbd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  have hCM_int : Integrable (fun ω => C * M ω) P := hMint.const_mul C
  have hYM_int : Integrable (fun ω => Yinf ω * M ω) P := by
    refine (hMint.mul_bdd (c := C) (g := Yinf) hYinf_meas.aestronglyMeasurable ?_).congr
      (Eventually.of_forall fun ω => by ring)
    filter_upwards [hYinfbd] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2

  let inner : ℕ → Ω → ℝ := fun n ω =>
    ∫ s, Y (rightDyadicClamp n s) ω ∂pathMeasure fun t => R t ω
  let innerLim : Ω → ℝ := fun ω => ∫ s, Y s ω ∂pathMeasure fun t => R t ω

  have hreal_n : ∀ n : ℕ, ∫ ω, Yinf ω * M ω ∂P = ∫ ω, inner n ω ∂P := by
    intro n
    let L : ℕ → Ω → ℝ := fun K ω =>
      Y (dyadicTime n (K + 1)) ω * R (dyadicTime n (K + 1)) ω
    have hL_meas : ∀ K, AEStronglyMeasurable (L K) P := fun K =>
      (((hY.stronglyAdapted _).mono (𝓕.le _)).mul
        (((hR.adapted _).mono (𝓕.le _) le_rfl).stronglyMeasurable)).aestronglyMeasurable
    have hL_bound : ∀ K, ∀ᵐ ω ∂P, ‖L K ω‖ ≤ C * M ω := by
      intro K
      filter_upwards [hYbd, hRbdM] with ω hYω hRω
      have hYabs : |Y (dyadicTime n (K + 1)) ω| ≤ C := by
        rw [abs_of_nonneg (hYω _).1]; exact (hYω _).2
      have hRabs : |R (dyadicTime n (K + 1)) ω| ≤ M ω := by
        rw [abs_of_nonneg (hRω _).1]; exact (hRω _).2
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hYabs hRabs (abs_nonneg _) hC
    have hL_lim : Tendsto (fun K : ℕ => ∫ ω, L K ω ∂P) atTop
        (𝓝 (∫ ω, Yinf ω * M ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (F := L)
        (f := fun ω => Yinf ω * M ω) (bound := fun ω => C * M ω)
        hL_meas hCM_int hL_bound ?_
      have hdy : Tendsto (fun K : ℕ => dyadicTime n (K + 1)) atTop atTop :=
        (dyadicTime_tendsto_atTop n).comp (tendsto_add_atTop_nat 1)
      filter_upwards [hYlim, hRlim] with ω hYω hRω
      exact (hYω.comp hdy).mul (hRω.comp hdy)
    have hK_eq : ∀ K : ℕ, ∫ ω, L K ω ∂P =
        ∑ k ∈ Finset.range (K + 1),
          ∫ ω, Y (dyadicTime n (k + 1)) ω *
            (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) ∂P := fun K =>
      integral_mul_eq_sum_dyadic hY hR hYbd hMint hRbdM n K
    have hsum_lim : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
          ∫ ω, Y (dyadicTime n (k + 1)) ω *
            (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) ∂P) atTop
        (𝓝 (∫ ω, inner n ω ∂P)) :=
      tendsto_sum_dyadic_integral hC hY hYbd hR hMint hRbdM hYcont n
    have hlimL' : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1),
          ∫ ω, Y (dyadicTime n (k + 1)) ω *
            (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) ∂P) atTop
        (𝓝 (∫ ω, Yinf ω * M ω ∂P)) :=
      hL_lim.congr (fun K => hK_eq K)
    exact tendsto_nhds_unique hlimL' hsum_lim

  have hinner_eq_tsum : ∀ n : ℕ, inner n =ᵐ[P] fun ω => ∑' k : ℕ,
      Y (dyadicTime n (k + 1)) ω * (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω) := by
    intro n
    filter_upwards [hYcont, hYbd, hRbdM] with ω hYc hYω hRω
    exact (tsum_dyadic_mul_eq_pathIntegral (hR.mono ω) (hR.isRightContinuous ω)
      (fun t => (hRω t).1) (fun t => (hRω t).2) hYc.measurable
      (fun t => by rw [abs_of_nonneg (hYω t).1]; exact (hYω t).2) n).symm
  have hinner_meas : ∀ n : ℕ, AEStronglyMeasurable (inner n) P := by
    intro n
    have hF_ae : ∀ k : ℕ, AEMeasurable (fun ω => Y (dyadicTime n (k + 1)) ω *
        (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω)) P := fun k =>
      (((hY.stronglyAdapted _).mono (𝓕.le _)).measurable.aemeasurable).mul
        ((((hR.adapted _).mono (𝓕.le _) le_rfl).aemeasurable).sub
          (((hR.adapted _).mono (𝓕.le _) le_rfl).aemeasurable))
    have htsum_ae : AEMeasurable (fun ω => ∑' k : ℕ,
        Y (dyadicTime n (k + 1)) ω * (R (dyadicTime n (k + 1)) ω - R (dyadicTime n k) ω)) P :=
      AEMeasurable.tsum hF_ae
    exact (htsum_ae.congr (hinner_eq_tsum n).symm).aestronglyMeasurable
  have hinner_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖inner n ω‖ ≤ C * M ω := by
    intro n
    filter_upwards [hYcont, hYbd, hRbdM, hRfin] with ω hYc hYω hRω hfin
    have hpath : pathMeasure (fun t => R t ω) Set.univ = ENNReal.ofReal (M ω) := by
      rw [pathMeasure_univ_eq_terminalValue hR ω]
      exact (ENNReal.ofReal_toReal hfin.ne).symm
    have hMω : 0 ≤ M ω := by
      have h := (hRω 0).2
      rwa [hR.zero ω] at h
    exact norm_pathIntegral_le_mul (hR.mono ω) (fun t => (hRω t).1) (fun t => (hRω t).2)
      (hYc.measurable.comp (measurable_rightDyadicClamp n))
      (fun t => (hYω (rightDyadicClamp n t)).1)
      (fun t => (hYω (rightDyadicClamp n t)).2) hMω hpath
  have hinner_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => inner n ω) atTop (𝓝 (innerLim ω)) := by
    filter_upwards [hYcont, hYbd, hRbdM, hRfin] with ω hYc hYω hRω hfin
    exact tendsto_pathIntegral_rightDyadicClamp (hR.mono ω)
      (fun t => (hRω t).1) (fun t => (hRω t).2) hYc (fun t => (hYω t).1)
      (fun t => (hYω t).2)
  have hinnerLim_meas : AEMeasurable innerLim P :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hinner_meas n).aemeasurable) hinner_lim
  have hinnerLim_bound : ∀ᵐ ω ∂P, ‖innerLim ω‖ ≤ C * M ω := by
    filter_upwards [hYcont, hYbd, hRbdM, hRfin] with ω hYc hYω hRω hfin
    have hpath : pathMeasure (fun t => R t ω) Set.univ = ENNReal.ofReal (M ω) := by
      rw [pathMeasure_univ_eq_terminalValue hR ω]
      exact (ENNReal.ofReal_toReal hfin.ne).symm
    have hMω : 0 ≤ M ω := by
      have h := (hRω 0).2
      rwa [hR.zero ω] at h
    exact norm_pathIntegral_le_mul (hR.mono ω) (fun t => (hRω t).1) (fun t => (hRω t).2)
      hYc.measurable (fun t => (hYω t).1) (fun t => (hYω t).2) hMω hpath
  have hinnerLim_int : Integrable innerLim P := by
    refine hCM_int.mono' hinnerLim_meas.aestronglyMeasurable ?_
    filter_upwards [hinnerLim_bound] with ω hω
    exact hω
  have hinnerLim_nn : ∀ᵐ ω ∂P, 0 ≤ innerLim ω := by
    filter_upwards [hYcont, hYbd, hRbdM, hRfin] with ω hYc hYω hRω hfin
    exact integral_nonneg fun s => (hYω s).1
  have hinner_conv : Tendsto (fun n : ℕ => ∫ ω, inner n ω ∂P) atTop
      (𝓝 (∫ ω, innerLim ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (F := inner) (f := innerLim)
      (bound := fun ω => C * M ω) hinner_meas hCM_int hinner_bound hinner_lim
  have hreal : ∫ ω, Yinf ω * M ω ∂P = ∫ ω, innerLim ω ∂P := by
    have hconst : Tendsto (fun n : ℕ => ∫ ω, inner n ω ∂P) atTop
        (𝓝 (∫ ω, Yinf ω * M ω ∂P)) :=
      tendsto_const_nhds.congr (fun n => hreal_n n)
    exact tendsto_nhds_unique hconst hinner_conv
  have hLHS_lin : ∫⁻ ω, ENNReal.ofReal (Yinf ω) * terminalValue R ω ∂P =
      ENNReal.ofReal (∫ ω, Yinf ω * M ω ∂P) := by
    have hpoint : (fun ω => ENNReal.ofReal (Yinf ω) * terminalValue R ω) =ᵐ[P]
        fun ω => ENNReal.ofReal (Yinf ω * M ω) := by
      filter_upwards [hRfin, hYinfbd] with ω hfin hYinf
      rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_mul hYinf.1]
    rw [lintegral_congr_ae hpoint]
    have hnn : ∀ᵐ ω ∂P, 0 ≤ Yinf ω * M ω := by
      filter_upwards [hYinfbd, hMnn] with ω h1 h2
      exact mul_nonneg h1.1 h2
    exact (ofReal_integral_eq_lintegral_ofReal hYM_int hnn).symm
  have hRHS_path : ∀ᵐ ω ∂P, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω)) R ω =
      ENNReal.ofReal (innerLim ω) := by
    filter_upwards [hYcont, hYbd, hRbdM, hRfin] with ω hYc hYω hRω hfin
    have hFinμ : IsFiniteMeasure (pathMeasure fun t => R t ω) :=
      pathMeasure_isFiniteMeasure (hR.mono ω) (fun t => ⟨(hRω t).1, (hRω t).2⟩)
    have hYint : Integrable (fun s => Y s ω) (pathMeasure fun t => R t ω) := by
      refine Integrable.of_bound hYc.measurable.aestronglyMeasurable C ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (hYω s).1]
      exact (hYω s).2
    unfold stieltjesLIntegral
    exact (ofReal_integral_eq_lintegral_ofReal hYint
      (Eventually.of_forall fun s => (hYω s).1)).symm
  have hRHS_lin : ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω)) R ω ∂P =
      ENNReal.ofReal (∫ ω, innerLim ω ∂P) := by
    rw [lintegral_congr_ae hRHS_path]
    exact (ofReal_integral_eq_lintegral_ofReal hinnerLim_int hinnerLim_nn).symm
  rw [hLHS_lin, hRHS_lin, hreal]
/-- Under the stated hypotheses, proves
`(∫⁻ s, ENNReal.ofReal (f s) ∂pathMeasure A) = ⨆ t : ℝ≥0, ENNReal.ofReal (pathIntegral f A t)`. -/
lemma stieltjesLIntegral_path_eq_iSup_pathIntegral
    {A f : ℝ≥0 → ℝ} (hA_mono : Monotone A) (hA_rc : IsRightContinuous A)
    (hf_nn : ∀ s, 0 ≤ f s) (hf_meas : Measurable f)
    (hfin : ∀ t : ℝ≥0, IntegrableOn f (Set.Ioc 0 t) (pathMeasure A)) :
    (∫⁻ s, ENNReal.ofReal (f s) ∂pathMeasure A) =
      ⨆ t : ℝ≥0, ENNReal.ofReal (pathIntegral f A t) := by
  have hAvar : LocallyBoundedVariationOn A Set.univ :=
    locallyBoundedVariationOn_of_monotone hA_mono
  have hspec := pathIntegral_spec hAvar hA_rc
  have hpathEq : pathVariationMeasure A = pathMeasure A := (hspec.2.2.2 hA_mono).1
  have hint_eq (t : ℝ≥0) : pathIntegral f A t = ∫ s in Set.Ioc 0 t, f s ∂pathMeasure A :=
    (hspec.2.2.2 hA_mono).2 f t
  have h0 : pathMeasure A {0} = 0 := pathMeasure_singleton_zero hA_mono
  have hIoi : (∫⁻ s, ENNReal.ofReal (f s) ∂pathMeasure A) =
      ∫⁻ s in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (f s) ∂pathMeasure A := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ s ∂pathMeasure A, s ≠ 0 := by
      rw [ae_iff]; simpa using h0
    filter_upwards [hne] with s hs
    have hpos : (0 : ℝ≥0) < s := by
      rcases eq_zero_or_pos (a := s) with h | h
      · exact absurd h hs
      · exact h
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
  let F : ℕ → ℝ≥0 → ℝ≥0∞ := fun n s =>
    (Set.Ioc 0 (n : ℝ≥0)).indicator (fun s => ENNReal.ofReal (f s)) s
  have hF_mono : Monotone F := by
    intro m n hmn s
    by_cases h : s ∈ Set.Ioc 0 (m : ℝ≥0)
    · have h' : s ∈ Set.Ioc 0 (n : ℝ≥0) := ⟨h.1, h.2.trans (by exact_mod_cast hmn)⟩
      simp [F, Set.indicator_of_mem h, Set.indicator_of_mem h']
    · by_cases h' : s ∈ Set.Ioc 0 (n : ℝ≥0)
      · simp [F, Set.indicator_of_notMem h, Set.indicator_of_mem h']
      · simp [F, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have hF_meas : ∀ n, Measurable (F n) := fun n =>
    (ENNReal.measurable_ofReal.comp hf_meas).indicator measurableSet_Ioc
  have hsup : (fun s => ⨆ n : ℕ, F n s) =
      (Set.Ioi (0 : ℝ≥0)).indicator (fun s => ENNReal.ofReal (f s)) := by
    funext s
    by_cases hs : s ∈ Set.Ioi (0 : ℝ≥0)
    · obtain ⟨n0, hn0⟩ := exists_nat_ge s
      have hmem0 : s ∈ Set.Ioc 0 (n0 : ℝ≥0) := ⟨hs, hn0⟩
      rw [Set.indicator_of_mem hs]
      apply le_antisymm
      · refine iSup_le fun n => ?_
        by_cases h : s ∈ Set.Ioc 0 (n : ℝ≥0)
        · simp [F, Set.indicator_of_mem h]
        · simp [F, Set.indicator_of_notMem h]
      · refine le_iSup_of_le n0 ?_
        simp [F, Set.indicator_of_mem hmem0]
    · rw [Set.indicator_of_notMem hs]
      apply le_antisymm
      · refine iSup_le fun n => ?_
        have hnotmem : s ∉ Set.Ioc 0 (n : ℝ≥0) := fun h => hs h.1
        simp [F, Set.indicator_of_notMem hnotmem]
      · exact zero_le
  have hIoi_eq : (∫⁻ s in Set.Ioi (0 : ℝ≥0), ENNReal.ofReal (f s) ∂pathMeasure A) =
      ⨆ n : ℕ, ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ENNReal.ofReal (f s) ∂pathMeasure A := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hsup]
    rw [lintegral_iSup hF_meas hF_mono]
    refine iSup_congr fun n => ?_
    exact lintegral_indicator measurableSet_Ioc (fun s => ENNReal.ofReal (f s))
  have hterm (n : ℕ) : (∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ENNReal.ofReal (f s) ∂pathMeasure A) =
      ENNReal.ofReal (pathIntegral f A (n : ℝ≥0)) := by
    rw [hint_eq]
    exact (ofReal_integral_eq_lintegral_ofReal (hfin (n : ℝ≥0))
      (ae_restrict_of_ae (Eventually.of_forall hf_nn))).symm
  have hnat_sup : (⨆ n : ℕ, ENNReal.ofReal (pathIntegral f A (n : ℝ≥0))) =
      ⨆ t : ℝ≥0, ENNReal.ofReal (pathIntegral f A t) := by
    apply le_antisymm
    · exact iSup_le fun n => le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (pathIntegral f A t)) (n : ℝ≥0)
    · refine iSup_le fun t => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge t
      have hmono : pathIntegral f A t ≤ pathIntegral f A (n : ℝ≥0) := by
        rw [hint_eq t, hint_eq (n : ℝ≥0)]
        refine setIntegral_mono_set (hfin (n : ℝ≥0))
          (ae_restrict_of_ae (Eventually.of_forall hf_nn)) ?_
        exact Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hn⟩
      exact (ENNReal.ofReal_le_ofReal hmono).trans
        (le_iSup (fun n : ℕ => ENNReal.ofReal (pathIntegral f A (n : ℝ≥0))) n)
  rw [hIoi, hIoi_eq]
  simp_rw [hterm]
  exact hnat_sup
/-- Under the stated hypotheses, the integral of `y` for the measure of the path `t ↦ ∫_0^t v dA` is
the integral of `y v` for the measure `pathMeasure A`. -/
lemma stieltjesLIntegral_toReal_eq_mul {A v y : ℝ≥0 → ℝ}
    (hA_mono : Monotone A) (hA_rc : IsRightContinuous A)
    (hv_nn : ∀ s, 0 ≤ v s) (hy_nn : ∀ s, 0 ≤ y s)
    (hv_meas : Measurable v) (hy_meas : Measurable y)
    {N C : ℝ} (hv_bdd : ∀ s, v s ≤ N) (hy_bdd : ∀ s, y s ≤ C) :
    (∫⁻ s, ENNReal.ofReal (y s) ∂pathMeasure
        fun t => (∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (v u) ∂pathMeasure A).toReal)
      = ∫⁻ s, ENNReal.ofReal (y s * v s) ∂pathMeasure A := by
  have hAvar : LocallyBoundedVariationOn A Set.univ :=
    locallyBoundedVariationOn_of_monotone hA_mono
  have hspecA := pathIntegral_spec hAvar hA_rc
  have hpathA : pathVariationMeasure A = pathMeasure A := (hspecA.2.2.2 hA_mono).1
  have hv_int_var : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure A) := by
    intro t
    refine IntegrableOn.of_bound (pathVariationMeasure_Ioc_lt_top hAvar hA_rc t)
      hv_meas.aestronglyMeasurable N ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn s)]
    exact hv_bdd s
  have hyv_int_var : ∀ t : ℝ≥0, IntegrableOn (fun s => y s * v s) (Set.Ioc 0 t)
      (pathVariationMeasure A) := by
    intro t
    have hmeas : AEStronglyMeasurable (fun s : ℝ≥0 => y s * v s)
        ((pathVariationMeasure A).restrict (Set.Ioc 0 t)) :=
      (hy_meas.mul hv_meas).aestronglyMeasurable
    have hC' : 0 ≤ C := (hy_nn 0).trans (hy_bdd 0)
    refine IntegrableOn.of_bound (pathVariationMeasure_Ioc_lt_top hAvar hA_rc t)
      hmeas (C * N) ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hy_nn s) (hv_nn s))]
    exact mul_le_mul (hy_bdd s) (hv_bdd s) (hv_nn s) hC'
  let R : ℝ≥0 → ℝ := fun t =>
    (∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (v u) ∂pathMeasure A).toReal
  have hv_int_path : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t) (pathMeasure A) := by
    intro t
    have h := hv_int_var t
    rw [hpathA] at h
    exact h
  have hR_eq (t : ℝ≥0) : R t = pathIntegral v A t := by
    have hpath_eq := (hspecA.2.2.2 hA_mono).2 v t
    have hlin : (∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (v u) ∂pathMeasure A) =
        ENNReal.ofReal (pathIntegral v A t) := by
      rw [hpath_eq]
      exact (ofReal_integral_eq_lintegral_ofReal (hv_int_path t)
        (ae_restrict_of_ae (Eventually.of_forall hv_nn))).symm
    have hnn : 0 ≤ pathIntegral v A t := by
      rw [hpath_eq]
      exact integral_nonneg fun u => hv_nn u
    show (∫⁻ u in Set.Ioc 0 t, ENNReal.ofReal (v u) ∂pathMeasure A).toReal = pathIntegral v A t
    rw [hlin, ENNReal.toReal_ofReal hnn]
  have hR_mono : Monotone R := by
    intro s t hst
    rw [hR_eq s, hR_eq t]
    have hspec_eq := fun u => (hspecA.2.2.2 hA_mono).2 v u
    rw [hspec_eq s, hspec_eq t]
    refine setIntegral_mono_set (hv_int_path t)
      (ae_restrict_of_ae (Eventually.of_forall hv_nn)) ?_
    exact Eventually.of_forall fun x hx => ⟨hx.1, hx.2.trans hst⟩
  have hR_rc : IsRightContinuous R := by
    have hEq : R = fun t => pathIntegral v A t := funext hR_eq
    rw [hEq]
    exact isRightContinuous_pathIntegral hAvar hA_rc hv_int_var
  have hRvar : LocallyBoundedVariationOn R Set.univ := by
    have hEq : R = fun t => pathIntegral v A t := funext hR_eq
    rw [hEq]
    exact locallyBoundedVariationOn_pathIntegral hAvar hA_rc hv_int_var
  have hRspec := pathIntegral_spec hRvar hR_rc
  have hRpath_eq (t : ℝ≥0) : pathIntegral y R t = ∫ s in Set.Ioc 0 t, y s ∂pathMeasure R :=
    (hRspec.2.2.2 hR_mono).2 y t
  have hy_int_R : ∀ t : ℝ≥0, IntegrableOn y (Set.Ioc 0 t) (pathMeasure R) := by
    intro t
    have hRpathVar : pathVariationMeasure R = pathMeasure R := (hRspec.2.2.2 hR_mono).1
    have hfin : (pathMeasure R) (Set.Ioc 0 t) < ∞ := by
      rw [← hRpathVar]
      exact pathVariationMeasure_Ioc_lt_top hRvar hR_rc t
    refine IntegrableOn.of_bound hfin hy_meas.aestronglyMeasurable C ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg (hy_nn s)]
    exact hy_bdd s
  have hyv_int_path : ∀ t : ℝ≥0, IntegrableOn (fun s => y s * v s) (Set.Ioc 0 t)
      (pathMeasure A) := fun t => by
    have h := hyv_int_var t
    rw [hpathA] at h
    exact h
  rw [stieltjesLIntegral_path_eq_iSup_pathIntegral hR_mono hR_rc hy_nn hy_meas hy_int_R,
    stieltjesLIntegral_path_eq_iSup_pathIntegral hA_mono hA_rc
      (fun s => mul_nonneg (hy_nn s) (hv_nn s)) (hy_meas.mul hv_meas) hyv_int_path]
  refine iSup_congr fun t => ?_
  rw [show R = fun t => pathIntegral v A t from funext hR_eq]
  exact congrArg ENNReal.ofReal (pathIntegral_pathIntegral hAvar hA_rc hv_int_var (hyv_int_var t))
/-- Under the stated hypotheses, proves
`𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω))`. -/
lemma predictable_le_product {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  rw [Kallenberg.predictable_eq_generateFrom_prod]
  refine MeasurableSpace.generateFrom_le ?_
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact MeasurableSet.univ.prod ((𝓕.le 0) A hA)
  · exact measurableSet_Ioi.prod ((𝓕.le t) A hA)
/-- Under the stated hypotheses, proves
`MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2}`. -/
lemma measurableSet_predictable_le_time {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  have hlt : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} := by
    rw [Kallenberg.predictable_eq_generateFrom_Ioi_time 𝓕]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨τ, hτ, rfl⟩)
  have hEq : {p : ℝ≥0 × Ω | (p.1 : WithTop ℝ≥0) ≤ τ p.2} =
      {p : ℝ≥0 × Ω | τ p.2 < p.1}ᶜ := by
    ext p
    exact (not_lt (a := τ p.2) (b := (p.1 : WithTop ℝ≥0))).symm
  rw [hEq]
  exact hlt.compl
/-- Under the stated hypotheses, proves
`Tendsto (fun t : ℝ≥0 => μ (Set.Ioc 0 t)) (𝓝[>] t0) (𝓝 (μ (Set.Ioc 0 t0)))`. -/
lemma tendsto_measure_Ioc_nhdsGT {μ : Measure ℝ≥0} {t0 : ℝ≥0}
    (hfin : μ (Set.Ioc 0 (t0 + 1)) ≠ ⊤) :
    Tendsto (fun t : ℝ≥0 => μ (Set.Ioc 0 t)) (𝓝[>] t0) (𝓝 (μ (Set.Ioc 0 t0))) := by
  rw [← tendsto_comp_coe_Ioi_atBot (a := t0) (Order.IsPredPrelimit.of_dense t0)]
  have hinter : (⋂ x : Set.Ioi t0, Set.Ioc 0 (x : ℝ≥0)) = Set.Ioc 0 t0 := by
    ext p
    constructor
    · intro hp
      have hmem : ∀ x : Set.Ioi t0, p ∈ Set.Ioc 0 (x : ℝ≥0) := Set.mem_iInter.mp hp
      have hp0 : 0 < p.1 := (hmem ⟨t0 + 1, lt_add_one t0⟩).1
      have hp1 : p.1 ≤ t0 := by
        by_contra h
        have hlt : t0 < p.1 := lt_of_not_ge h
        obtain ⟨q, hqt, hqp⟩ : ∃ q : ℝ≥0, t0 < q ∧ q < p.1 := exists_between hlt
        exact not_le_of_gt hqp (hmem ⟨q, hqt⟩).2
      exact ⟨hp0, hp1⟩
    · intro hp
      apply Set.mem_iInter.mpr
      intro x
      exact ⟨hp.1, hp.2.trans (le_of_lt x.2)⟩
  have hmono : Monotone fun x : Set.Ioi t0 => Set.Ioc 0 (x : ℝ≥0) :=
    fun x y hxy => Set.Ioc_subset_Ioc_right hxy
  have hfin' : ∃ x : Set.Ioi t0, μ (Set.Ioc 0 (x : ℝ≥0)) ≠ ⊤ :=
    ⟨⟨t0 + 1, lt_add_one t0⟩, hfin⟩
  have h := tendsto_measure_iInter_atBot
    (μ := μ) (s := fun x : Set.Ioi t0 => Set.Ioc 0 (x : ℝ≥0))
    (fun _ => measurableSet_Ioc.nullMeasurableSet) hmono hfin'
  simpa [Function.comp_def, hinter] using h

end Compensator

end Kallenberg.Internal.BrownianCalculus
