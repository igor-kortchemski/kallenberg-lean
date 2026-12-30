/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.ProjectiveCompactness
public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
public import Mathlib.Topology.PreorderRestrict

/-! # Auxiliary results: The principle for projective limits

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.ContractionPrinciples`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

section ProjectiveLimits

variable {S : ℕ → Type*} [∀ n, TopologicalSpace (S n)] [∀ n, T2Space (S n)]

/-- The supremum of good rate functions pulled back along the finite projections is a good rate
function. -/
private theorem isGoodRateFunction_iSup_frestrictLe {I : ∀ n : ℕ, (∀ i : Finset.Iic n, S i) → ℝ≥0∞}
    (hI : ∀ n, IsGoodRateFunction (I n)) :
    IsGoodRateFunction fun x : ∀ n, S n ↦ ⨆ n, I n (Preorder.frestrictLe (π := S) n x) := by
  intro r
  let K : ∀ n, Set (∀ i : Finset.Iic n, S i) := fun n ↦ {z | I n z ≤ (r : ℝ≥0∞)}
  have hKcompact : ∀ n, IsCompact (K n) := fun n ↦ hI n r
  let e : ∀ n, (∀ i : Finset.Iic n, S i) → S n := fun n z ↦
    z ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hCcompact : ∀ n, IsCompact (e n '' K n) := fun n ↦
    (hKcompact n).image (continuous_apply _)
  let L : Set (∀ n, S n) := ⋂ n, Preorder.frestrictLe (π := S) n ⁻¹' K n
  have hLclosed : IsClosed L :=
    isClosed_iInter fun n ↦
      (hKcompact n).isClosed.preimage (Preorder.continuous_frestrictLe (X := S) n)
  have hLsub : L ⊆ Set.univ.pi (fun n ↦ e n '' K n) := by
    intro x hx i _
    rw [Set.mem_iInter] at hx
    exact ⟨Preorder.frestrictLe (π := S) i x, hx i, rfl⟩
  have hLcompact : IsCompact L :=
    (isCompact_univ_pi hCcompact).of_isClosed_subset hLclosed hLsub
  have hset : {x : ∀ n, S n | (⨆ n, I n (Preorder.frestrictLe (π := S) n x)) ≤ (r : ℝ≥0∞)} = L := by
    ext x
    simp only [Set.mem_ofPred_eq, L, Set.mem_iInter, Set.mem_preimage, K, iSup_le_iff]
  rwa [hset]

section MeasurableProjectiveLimits

variable [MeasurableSpace (∀ n, S n)] [BorelSpace (∀ n, S n)]
variable [∀ n : ℕ, MeasurableSpace (∀ i : Finset.Iic n, S i)]
variable [∀ n : ℕ, BorelSpace (∀ i : Finset.Iic n, S i)]

omit [∀ n, T2Space (S n)] in
/-- The finite projections are measurable for the Borel σ-fields of the finite and infinite
products. -/
private lemma measurable_frestrictLe (n : ℕ) :
    Measurable (Preorder.frestrictLe (π := S) n) :=
  (Preorder.continuous_frestrictLe (X := S) n).measurable

omit [∀ n, T2Space (S n)] [MeasurableSpace (∀ n, S n)] [BorelSpace (∀ n, S n)] in
/-- The projections between finite products are measurable for the Borel σ-fields. -/
private lemma measurable_frestrictLe₂ {m n : ℕ} (hmn : m ≤ n) :
    Measurable (Preorder.frestrictLe₂ (π := S) hmn) :=
  (Preorder.continuous_frestrictLe₂ (X := S) hmn).measurable

omit [∀ n, T2Space (S n)] in
/-- A finite projection followed by a projection between finite products is the smaller finite
projection. -/
private lemma map_frestrictLe_preimage_frestrictLe₂
    (μ : Measure (∀ n, S n)) {m n : ℕ} (hmn : m ≤ n)
    {V : Set (∀ i : Finset.Iic m, S i)} (hV : MeasurableSet V) :
    (μ.map (Preorder.frestrictLe (π := S) n))
        (Preorder.frestrictLe₂ (π := S) hmn ⁻¹' V) =
      (μ.map (Preorder.frestrictLe (π := S) m)) V := by
  rw [Measure.map_apply (measurable_frestrictLe n) ((measurable_frestrictLe₂ hmn) hV),
    Measure.map_apply (measurable_frestrictLe m) hV]
  rfl

/-- Under a family of finite-dimensional large deviation principles with good rates, the finite
rates are consistent along the projections. -/
private theorem rate_mono_frestrictLe {ι : Type*} {μ : ι → Measure (∀ n, S n)} {ε : ι → ℝ}
    {l : Filter ι} [l.NeBot] {I : ∀ n : ℕ, (∀ i : Finset.Iic n, S i) → ℝ≥0∞}
    (h : ∀ n, HasLargeDeviationPrinciple (fun i ↦ (μ i).map (Preorder.frestrictLe (π := S) n)) ε l (I n))
    (hI : ∀ n, IsGoodRateFunction (I n)) {m n : ℕ} (hmn : m ≤ n)
    (z : ∀ i : Finset.Iic n, S i) :
    I m (Preorder.frestrictLe₂ (π := S) hmn z) ≤ I n z := by
  by_contra hle
  have hlt : I n z < I m (Preorder.frestrictLe₂ (π := S) hmn z) := lt_of_not_ge hle
  obtain ⟨c, hc0, hltc, hlt_tc⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  let R : ℝ≥0 := ⟨c, hc0⟩
  have hR : (R : ℝ≥0∞) = ENNReal.ofReal c := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hc0]
    rfl
  let Q : Set (∀ i : Finset.Iic m, S i) := {w | I m w ≤ (R : ℝ≥0∞)}
  have hQcompact : IsCompact Q := hI m R
  let w : ∀ i : Finset.Iic m, S i := Preorder.frestrictLe₂ (π := S) hmn z
  have hwQ : w ∉ Q := by
    intro hw
    rw [Set.mem_ofPred_eq, hR] at hw
    exact (not_lt_of_ge hw) hlt_tc
  have hdisj : Disjoint ({w} : Set (∀ i : Finset.Iic m, S i)) Q := by
    rw [Set.disjoint_singleton_left]
    exact hwQ
  obtain ⟨U, V, hUopen, hVopen, hwU, hQV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (isCompact_singleton (x := w)) hQcompact hdisj
  have hwU' : w ∈ U := hwU (Set.mem_singleton w)
  let W : Set (∀ i : Finset.Iic n, S i) := Preorder.frestrictLe₂ (π := S) hmn ⁻¹' U
  have hWopen : IsOpen W := hUopen.preimage (Preorder.continuous_frestrictLe₂ (X := S) hmn)
  have hzW : z ∈ W := by
    simpa [W, w] using hwU'
  have hinf_le : (⨅ y ∈ W, I n y) ≤ I n z := iInf₂_le_of_le z hzW le_rfl
  have hinf_leE : ((⨅ y ∈ W, I n y : ℝ≥0∞) : EReal) ≤ ((I n z : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_le
  have hlower : -((I n z : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) n) W)) l :=
    (EReal.neg_le_neg_iff.2 hinf_leE).trans ((h n).le_liminf_of_isOpen W hWopen)
  have hfun : ∀ i, (μ i).map (Preorder.frestrictLe (π := S) n) W =
      (μ i).map (Preorder.frestrictLe (π := S) m) U := fun i ↦
    map_frestrictLe_preimage_frestrictLe₂ (μ i) hmn hUopen.measurableSet
  have hliminf_eq :
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) n) W)) l =
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l :=
    liminf_congr (Filter.Eventually.of_forall fun i ↦ by rw [hfun i])
  have hlower' : -((I n z : ℝ≥0∞) : EReal) ≤
      liminf (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l := by
    rw [← hliminf_eq]
    exact hlower
  have hUVsub : U ⊆ Vᶜ := by
    intro y hyU hyV
    exact (Set.disjoint_left.mp hUV) hyU hyV
  have hupper0 : limsup (fun i ↦ (ε i : EReal) * ENNReal.log
      ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l ≤
      -((⨅ y ∈ Vᶜ, I m y : ℝ≥0∞) : EReal) :=
    (limsup_mul_log_measure_mono (h 0).tendsto_speed hUVsub).trans
      ((h m).limsup_le_of_isClosed Vᶜ hVopen.isClosed_compl)
  have hinf_ge : (R : ℝ≥0∞) ≤ ⨅ y ∈ Vᶜ, I m y := by
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    have hnot : ¬ I m y ≤ (R : ℝ≥0∞) := by
      intro hle'
      exact hy (hQV (by simpa [Q] using hle'))
    exact (lt_of_not_ge hnot).le
  have hinf_geE : ((R : ℝ≥0∞) : EReal) ≤ ((⨅ y ∈ Vᶜ, I m y : ℝ≥0∞) : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 hinf_ge
  have hRE : ((R : ℝ≥0∞) : EReal) = (c : EReal) := by
    rw [hR, EReal.coe_ennreal_ofReal, max_eq_left hc0]
  have hneg_inf : -((⨅ y ∈ Vᶜ, I m y : ℝ≥0∞) : EReal) ≤ -(c : EReal) := by
    have htmp := EReal.neg_le_neg_iff.2 hinf_geE
    rwa [hRE] at htmp
  have hupper : limsup (fun i ↦ (ε i : EReal) * ENNReal.log
      ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l ≤ -(c : EReal) :=
    hupper0.trans hneg_inf
  have hliminf_le : liminf (fun i ↦ (ε i : EReal) * ENNReal.log
      ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l ≤
      limsup (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) m) U)) l :=
    Filter.liminf_le_limsup
  have hle_neg : -((I n z : ℝ≥0∞) : EReal) ≤ -(c : EReal) :=
    hlower'.trans (hliminf_le.trans hupper)
  have hltE : ((I n z : ℝ≥0∞) : EReal) < (c : EReal) := by
    have h' : ((I n z : ℝ≥0∞) : EReal) < ((ENNReal.ofReal c : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.2 hltc
    simpa [EReal.coe_ennreal_ofReal, max_eq_left hc0] using h'
  have hneg_lt : -(c : EReal) < -((I n z : ℝ≥0∞) : EReal) :=
    EReal.neg_lt_neg_iff.2 hltE
  exact (not_lt_of_ge hle_neg) hneg_lt

/-- For a closed set, if a finite level `r` lies strictly below the infimum of the projective
rate, then the upper large deviation bound holds with `-r`. -/
private theorem limsup_le_neg_of_lt_iInf {ι : Type*} {μ : ι → Measure (∀ n, S n)} {ε : ι → ℝ}
    {l : Filter ι} {I : ∀ n : ℕ, (∀ i : Finset.Iic n, S i) → ℝ≥0∞}
    (h : ∀ n, HasLargeDeviationPrinciple (fun i ↦ (μ i).map (Preorder.frestrictLe (π := S) n)) ε l (I n))
    (hI : ∀ n, IsGoodRateFunction (I n))
    (hcons : ∀ {m n : ℕ} (hmn : m ≤ n) (z : ∀ i : Finset.Iic n, S i),
      I m (Preorder.frestrictLe₂ (π := S) hmn z) ≤ I n z)
    {F : Set (∀ n, S n)} (hF : IsClosed F) {r : ℝ} (hrpos : 0 < r)
    (hrlt : ENNReal.ofReal r < ⨅ x ∈ F, (⨆ n, I n (Preorder.frestrictLe (π := S) n x))) :
    limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤ -(r : EReal) := by
  classical
  by_contra hnotle
  have hltlim : -(r : EReal) < limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l :=
    lt_of_not_ge hnotle
  let R : ℝ≥0 := ⟨r, hrpos.le⟩
  have hR : (R : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hrpos.le]
    rfl
  let A : ∀ n, Set (∀ i : Finset.Iic n, S i) := fun n ↦
    closure (Preorder.frestrictLe (π := S) n '' F)
  let K : ∀ n, Set (∀ i : Finset.Iic n, S i) := fun n ↦
    A n ∩ {z | I n z ≤ (R : ℝ≥0∞)}
  have hε : Tendsto ε l (𝓝[>] 0) := (h 0).tendsto_speed
  have hAclosed : ∀ n, IsClosed (A n) := fun n ↦ isClosed_closure
  have hKcompact : ∀ n, IsCompact (K n) := fun n ↦
    (hI n R).of_isClosed_subset ((hAclosed n).inter (hI n R).isClosed) Set.inter_subset_right
  have hKne : ∀ n, (K n).Nonempty := by
    intro n
    have hFsub : F ⊆ Preorder.frestrictLe (π := S) n ⁻¹' A n := by
      intro x hx
      exact subset_closure ⟨x, hx, rfl⟩
    have hmono_pre : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log
          (μ i (Preorder.frestrictLe (π := S) n ⁻¹' A n))) l :=
      limsup_mul_log_measure_mono hε hFsub
    have hmap_eq : ∀ i, (μ i).map (Preorder.frestrictLe (π := S) n) (A n) =
        μ i (Preorder.frestrictLe (π := S) n ⁻¹' A n) := fun i ↦
      Measure.map_apply (measurable_frestrictLe n) (hAclosed n).measurableSet
    have hlim_eq :
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log
          ((μ i).map (Preorder.frestrictLe (π := S) n) (A n))) l =
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log
          (μ i (Preorder.frestrictLe (π := S) n ⁻¹' A n))) l :=
      limsup_congr (Filter.Eventually.of_forall fun i ↦ by rw [hmap_eq i])
    have hmono : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤
        limsup (fun i ↦ (ε i : EReal) * ENNReal.log
          ((μ i).map (Preorder.frestrictLe (π := S) n) (A n))) l := by
      rw [hlim_eq]
      exact hmono_pre
    have hclosed_bound : limsup (fun i ↦ (ε i : EReal) * ENNReal.log
        ((μ i).map (Preorder.frestrictLe (π := S) n) (A n))) l ≤
        -((⨅ z ∈ A n, I n z : ℝ≥0∞) : EReal) :=
      (h n).limsup_le_of_isClosed (A n) (hAclosed n)
    have hlt_inf : -(r : EReal) < -((⨅ z ∈ A n, I n z : ℝ≥0∞) : EReal) :=
      lt_of_lt_of_le hltlim (hmono.trans hclosed_bound)
    have hinfltE : ((⨅ z ∈ A n, I n z : ℝ≥0∞) : EReal) < (r : EReal) :=
      EReal.neg_lt_neg_iff.mp hlt_inf
    have hinflt : (⨅ z ∈ A n, I n z) < (R : ℝ≥0∞) := by
      rw [hR]
      have h' : ((⨅ z ∈ A n, I n z : ℝ≥0∞) : EReal) <
          ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hrpos.le]
        exact hinfltE
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp h'
    obtain ⟨z, hzlt⟩ := iInf_lt_iff.mp hinflt
    obtain ⟨hzA, hzlt⟩ := iInf_lt_iff.mp hzlt
    exact ⟨z, hzA, hzlt.le⟩
  have hKproj : ∀ (m n : ℕ) (hmn : m ≤ n),
      Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn) (K n) (K m) := by
    intro m n hmn z hz
    refine ⟨?_, ?_⟩
    · have hmaps_raw : Set.MapsTo (Preorder.frestrictLe₂ (π := S) hmn)
          (Preorder.frestrictLe (π := S) n '' F) (Preorder.frestrictLe (π := S) m '' F) := by
        intro y hy
        obtain ⟨x, hxF, rfl⟩ := hy
        exact ⟨x, hxF, congrFun (Preorder.frestrictLe₂_comp_frestrictLe (π := S) hmn) x⟩
      exact hmaps_raw.closure (Preorder.continuous_frestrictLe₂ (X := S) hmn) hz.1
    · exact (hcons hmn z).trans hz.2
  have hKA : ∀ n, K n ⊆ closure (Preorder.frestrictLe (π := S) n '' F) :=
    fun n ↦ Set.inter_subset_left
  obtain ⟨x, hxproj, hxF⟩ :=
    nonempty_iInter_preimage_frestrictLe_inter_of_isClosed hF hKcompact hKne hKproj hKA
  have hIbar_le : (⨆ n, I n (Preorder.frestrictLe (π := S) n x)) ≤ (R : ℝ≥0∞) := by
    refine iSup_le fun n ↦ ?_
    have hxKn : Preorder.frestrictLe (π := S) n x ∈ K n := by
      have hx := Set.mem_iInter.mp hxproj n
      simpa [Set.mem_preimage] using hx
    exact hxKn.2
  have hleR : (⨅ y ∈ F, (⨆ n, I n (Preorder.frestrictLe (π := S) n y))) ≤ (R : ℝ≥0∞) :=
    (iInf₂_le_of_le x hxF le_rfl).trans hIbar_le
  have hRlt : (R : ℝ≥0∞) <
      (⨅ y ∈ F, (⨆ n, I n (Preorder.frestrictLe (π := S) n y))) := by
    rwa [hR]
  exact (not_lt_of_ge hleR) hRlt

/-- [kallenberg2021], Theorem 24.12 (Dawson, Gärtner): let `μ i` be laws on the product of the
spaces `S 0, S 1, …`. Suppose that for each `n` the laws of the first `n + 1` coordinates satisfy a
large deviation principle with a good rate `I n`. Then the laws `μ i` satisfy it with the good rate
`I(x) = sup_n I n (x 0, …, x n)`. The spaces need not be separable: the finite and infinite products
carry their Borel σ-fields, which are the product σ-fields when the spaces are second countable. -/
theorem hasLargeDeviationPrinciple_iSup_frestrictLe {ι : Type*}
    {μ : ι → Measure (∀ n, S n)} {ε : ι → ℝ} {l : Filter ι}
    {I : ∀ n : ℕ, (∀ i : Finset.Iic n, S i) → ℝ≥0∞}
    (h : ∀ n, HasLargeDeviationPrinciple
      (fun i ↦ (μ i).map (Preorder.frestrictLe (π := S) n)) ε l (I n))
    (hI : ∀ n, IsGoodRateFunction (I n)) :
    HasLargeDeviationPrinciple μ ε l
        (fun x ↦ ⨆ n, I n (Preorder.frestrictLe (π := S) n x)) ∧
      IsGoodRateFunction fun x : ∀ n, S n ↦
        ⨆ n, I n (Preorder.frestrictLe (π := S) n x) := by
  let Ibar : (∀ n, S n) → ℝ≥0∞ := fun x ↦
    ⨆ n, I n (Preorder.frestrictLe (π := S) n x)
  have hgood : IsGoodRateFunction Ibar := isGoodRateFunction_iSup_frestrictLe hI
  have hε : Tendsto ε l (𝓝[>] 0) := (h 0).tendsto_speed
  refine ⟨?_, hgood⟩
  change HasLargeDeviationPrinciple μ ε l Ibar
  by_cases hl : l.NeBot
  · have hcons : ∀ {m n : ℕ} (hmn : m ≤ n) (z : ∀ i : Finset.Iic n, S i),
        I m (Preorder.frestrictLe₂ (π := S) hmn z) ≤ I n z :=
      fun hmn z ↦ rate_mono_frestrictLe h hI hmn z
    refine ⟨hε, ?_, ?_⟩
    · intro G hG
      refine (EReal.ge_of_forall_gt_iff_ge).mp ?_
      intro z hz
      have hnonneg : (0 : EReal) ≤ ((⨅ x ∈ G, Ibar x : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_nonneg _
      have hlt_neg : ((⨅ x ∈ G, Ibar x : ℝ≥0∞) : EReal) < ((-z : ℝ) : EReal) := by
        have hz' : -((-z : ℝ) : EReal) < -((⨅ x ∈ G, Ibar x : ℝ≥0∞) : EReal) := by
          simpa [EReal.coe_neg] using hz
        exact EReal.neg_lt_neg_iff.mp hz'
      have hrpos0 : (0 : EReal) < ((-z : ℝ) : EReal) := hnonneg.trans_lt hlt_neg
      have hrpos : 0 < -z := EReal.coe_lt_coe_iff.mp (by simpa using hrpos0)
      have hinflt : (⨅ x ∈ G, Ibar x : ℝ≥0∞) < ENNReal.ofReal (-z) := by
        have h' : ((⨅ x ∈ G, Ibar x : ℝ≥0∞) : EReal) <
            ((ENNReal.ofReal (-z) : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hrpos.le]
          exact hlt_neg
        exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp h'
      obtain ⟨x, hxlt⟩ := iInf_lt_iff.mp hinflt
      obtain ⟨hxG, hxlt⟩ := iInf_lt_iff.mp hxlt
      have hxbound : -((Ibar x : ℝ≥0∞) : EReal) ≤
          liminf (fun i ↦ (ε i : EReal) * ENNReal.log (μ i G)) l := by
        obtain ⟨n, V, hVopen, hxV, hVG⟩ :=
          exists_isOpen_frestrictLe_preimage_subset hG hxG
        let νn : ι → Measure (∀ i : Finset.Iic n, S i) :=
          fun i ↦ (μ i).map (Preorder.frestrictLe (π := S) n)
        have hVmeas : MeasurableSet V := hVopen.measurableSet
        have hinfV : (⨅ y ∈ V, I n y) ≤ I n (Preorder.frestrictLe (π := S) n x) :=
          iInf₂_le_of_le _ hxV le_rfl
        have hinfVE : ((⨅ y ∈ V, I n y : ℝ≥0∞) : EReal) ≤
            ((I n (Preorder.frestrictLe (π := S) n x) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 hinfV
        have hVlower : -((I n (Preorder.frestrictLe (π := S) n x) : ℝ≥0∞) : EReal) ≤
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log (νn i V)) l :=
          (EReal.neg_le_neg_iff.2 hinfVE).trans ((h n).le_liminf_of_isOpen V hVopen)
        have hν_eq : ∀ i, νn i V = μ i (Preorder.frestrictLe (π := S) n ⁻¹' V) := fun i ↦
          Measure.map_apply (measurable_frestrictLe n) hVmeas
        have hlim_eq :
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log (νn i V)) l =
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log
              (μ i (Preorder.frestrictLe (π := S) n ⁻¹' V))) l :=
          liminf_congr (Filter.Eventually.of_forall fun i ↦ by rw [hν_eq i])
        have hVlower' : -((I n (Preorder.frestrictLe (π := S) n x) : ℝ≥0∞) : EReal) ≤
            liminf (fun i ↦ (ε i : EReal) * ENNReal.log
              (μ i (Preorder.frestrictLe (π := S) n ⁻¹' V))) l := by
          rw [← hlim_eq]
          exact hVlower
        have hmono := liminf_mul_log_measure_mono (μ := μ) hε hVG
        have hsup : I n (Preorder.frestrictLe (π := S) n x) ≤ Ibar x :=
          le_iSup (fun k ↦ I k (Preorder.frestrictLe (π := S) k x)) n
        have hsupE : ((I n (Preorder.frestrictLe (π := S) n x) : ℝ≥0∞) : EReal) ≤
            ((Ibar x : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 hsup
        have hneg : -((Ibar x : ℝ≥0∞) : EReal) ≤
            -((I n (Preorder.frestrictLe (π := S) n x) : ℝ≥0∞) : EReal) :=
          EReal.neg_le_neg_iff.2 hsupE
        exact hneg.trans (hVlower'.trans hmono)
      have hxltE : ((Ibar x : ℝ≥0∞) : EReal) < ((-z : ℝ) : EReal) := by
        have h' : ((Ibar x : ℝ≥0∞) : EReal) <
            ((ENNReal.ofReal (-z) : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_lt_coe_ennreal_iff.2 hxlt
        rw [EReal.coe_ennreal_ofReal, max_eq_left hrpos.le] at h'
        exact h'
      have hzlt : (z : EReal) < -((Ibar x : ℝ≥0∞) : EReal) := by
        have h' := EReal.neg_lt_neg_iff.2 hxltE
        simpa [EReal.coe_neg] using h'
      exact hzlt.le.trans hxbound
    · intro F hF
      refine (EReal.le_of_forall_lt_iff_le).mp ?_
      intro z hz
      by_cases hz0 : 0 ≤ z
      · have hlimsup_nonpos :
            limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤ 0 := by
          have hmono : limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i F)) l ≤
              limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Set.univ)) l :=
            limsup_mul_log_measure_mono (μ := μ) hε (Set.subset_univ F)
          have hmap_univ : ∀ i, (μ i).map (Preorder.frestrictLe (π := S) 0) Set.univ =
              μ i Set.univ := fun i ↦ by
            rw [Measure.map_apply (measurable_frestrictLe 0) MeasurableSet.univ]
            simp
          have hlim_eq :
              limsup (fun i ↦ (ε i : EReal) * ENNReal.log
                ((μ i).map (Preorder.frestrictLe (π := S) 0) Set.univ)) l =
              limsup (fun i ↦ (ε i : EReal) * ENNReal.log (μ i Set.univ)) l :=
            limsup_congr (Filter.Eventually.of_forall fun i ↦ by rw [hmap_univ i])
          have h0 := (h 0).limsup_le_of_isClosed
            (Set.univ : Set (∀ i : Finset.Iic 0, S i)) isClosed_univ
          have hneg_nonpos : -((⨅ y ∈ Set.univ, I 0 y : ℝ≥0∞) : EReal) ≤ 0 := by
            have hzero : (0 : EReal) ≤ ((⨅ y ∈ Set.univ, I 0 y : ℝ≥0∞) : EReal) :=
              EReal.coe_ennreal_nonneg _
            have h' := EReal.neg_le_neg_iff.2 hzero
            simpa using h'
          refine hmono.trans ?_
          rw [← hlim_eq]
          exact h0.trans hneg_nonpos
        exact hlimsup_nonpos.trans (EReal.coe_nonneg.2 hz0)
      · have hzneg : z < 0 := lt_of_not_ge hz0
        let r : ℝ := -z
        have hrpos : 0 < r := by
          simp [r]
          linarith
        have hz_eq : (z : EReal) = -(r : EReal) := by
          simp [r]
        have hrlt : ENNReal.ofReal r < (⨅ x ∈ F, Ibar x) := by
          have hr_lt_infE : (r : EReal) < ((⨅ x ∈ F, Ibar x : ℝ≥0∞) : EReal) := by
            have hz' : -((⨅ x ∈ F, Ibar x : ℝ≥0∞) : EReal) < -((r : ℝ) : EReal) := by
              simpa [r, EReal.coe_neg] using hz
            simpa [r] using EReal.neg_lt_neg_iff.mp hz'
          have h' : ((ENNReal.ofReal r : ℝ≥0∞) : EReal) <
              ((⨅ x ∈ F, Ibar x : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hrpos.le]
            exact hr_lt_infE
          exact EReal.coe_ennreal_lt_coe_ennreal_iff.mp h'
        have hbound := limsup_le_neg_of_lt_iInf h hI hcons hF hrpos hrlt
        rw [hz_eq]
        exact hbound
  · have hlbot : l = ⊥ := Filter.not_neBot.mp hl
    refine ⟨?_, ?_, ?_⟩
    · simp [hlbot]
    · intro G _hG
      simp [hlbot]
    · intro F _hF
      simp [hlbot]

end MeasurableProjectiveLimits

end ProjectiveLimits

end Kallenberg.Internal.LargeDeviations
