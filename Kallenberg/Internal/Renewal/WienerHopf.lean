/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.Internal.Renewal.LadderLaws
public import Kallenberg.Internal.RandomWalk.Returns
public import Kallenberg.RandomWalk.LadderTimes

/-! # Auxiliary results ([kallenberg2021], 12.16)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WienerHopf`. -/

set_option linter.style.longFile 0

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Measures on `ℕ × ℝ` are determined by their values on `{n} ×ˢ B` -/

/-- Two measures on `ℕ × S` that agree on all rectangles `{n} ×ˢ B` with `B` measurable are equal.
-/
private lemma measure_eq_of_singleton_prod {S : Type*} [MeasurableSpace S] {μ ν : Measure (ℕ × S)}
    (h : ∀ n : ℕ, ∀ B : Set S, MeasurableSet B → μ ({n} ×ˢ B) = ν ({n} ×ˢ B)) : μ = ν := by
  ext A hA
  let An : ℕ → Set S := fun n => {x : S | (n, x) ∈ A}
  have hAn : ∀ n, MeasurableSet (An n) := fun n =>
    measurable_prodMk_left hA
  have hdisj : Pairwise (fun i j : ℕ => Disjoint ({i} ×ˢ An i : Set (ℕ × S)) ({j} ×ˢ An j)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun p hi hj => hij ?_
    rw [Set.mem_prod] at hi hj
    exact (Set.mem_singleton_iff.1 hi.1).symm.trans (Set.mem_singleton_iff.1 hj.1)
  have hunion : A = ⋃ n, ({n} ×ˢ An n) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, An]
    constructor
    · intro hp
      exact ⟨p.1, rfl, hp⟩
    · rintro ⟨n, h1, h2⟩
      rw [← h1] at h2
      simpa using h2
  rw [hunion, measure_iUnion hdisj (fun n => (measurableSet_singleton n).prod (hAn n)),
    measure_iUnion hdisj (fun n => (measurableSet_singleton n).prod (hAn n))]
  refine tsum_congr fun n => h n (An n) (hAn n)

/-! ### Building measures on `ℕ × ℝ` from their time slices -/

/-- The measure on `ℕ × ℝ` whose time slice at `n` is `ν n`. -/
private noncomputable def fromSlices (ν : ℕ → Measure ℝ) : Measure (ℕ × ℝ) :=
  Measure.sum fun n => (ν n).map (fun x : ℝ => (n, x))

/-- The mass of `{n} ×ˢ B` under `fromSlices ν` is the mass of `B` under `ν n`. -/
private lemma fromSlices_apply_singleton_prod (ν : ℕ → Measure ℝ) (n : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) : fromSlices ν ({n} ×ˢ B) = ν n B := by
  unfold fromSlices
  rw [Measure.sum_apply _ ((measurableSet_singleton n).prod hB), tsum_eq_single n]
  · have hf : Measurable fun x : ℝ => (n, x) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hf ((measurableSet_singleton n).prod hB)]
    congr 1
    ext x
    simp
  · intro m hm
    have hf : Measurable fun x : ℝ => (m, x) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hf ((measurableSet_singleton n).prod hB)]
    have hpre : (fun x : ℝ => (m, x)) ⁻¹' ({n} ×ˢ B) = ∅ := by
      ext x
      simp [hm]
    rw [hpre, measure_empty]

/-- `fromSlices` is additive in the slices. -/
private lemma fromSlices_add (ν η : ℕ → Measure ℝ) :
    fromSlices (fun n => ν n + η n) = fromSlices ν + fromSlices η := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have h1 := fromSlices_apply_singleton_prod (fun n => ν n + η n) n hB
  have h2 := fromSlices_apply_singleton_prod ν n hB
  have h3 := fromSlices_apply_singleton_prod η n hB
  calc
    (fromSlices fun n => ν n + η n) ({n} ×ˢ B) = (ν n + η n) B := h1
    _ = ν n B + η n B := by rw [Measure.add_apply]
    _ = (fromSlices ν) ({n} ×ˢ B) + (fromSlices η) ({n} ×ˢ B) := by rw [h2, h3]
    _ = (fromSlices ν + fromSlices η) ({n} ×ˢ B) := by rw [Measure.add_apply]

/-! ### Laws on events and convolution -/

/-- The law of `Y` under `P` restricted to the event `E`. -/
private noncomputable def lawOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (E : Set Ω)
    (Y : Ω → ℝ) : Measure ℝ :=
  (P.restrict E).map Y

/-- The mass of `B` under `lawOn P E Y`. -/
private lemma lawOn_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {B : Set ℝ} (hB : MeasurableSet B) :
    lawOn P E Y B = P (E ∩ Y ⁻¹' B) := by
  unfold lawOn
  rw [Measure.map_apply_of_aemeasurable hY.restrict hB,
    Measure.restrict_apply₀ (hY.restrict.nullMeasurableSet_preimage hB), Set.inter_comm]

/-- `lawOn` is additive over disjoint events. -/
private lemma lawOn_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E F : Set Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hF : NullMeasurableSet F P) (hd : Disjoint E F) :
    lawOn P (E ∪ F) Y = lawOn P E Y + lawOn P F Y := by
  unfold lawOn
  rw [Measure.restrict_union₀ hd.aedisjoint hF, AEMeasurable.map_add₀ hY.restrict hY.restrict]

/-- `lawOn` over a preimage under an ae measurable map is a pushforward of a restricted pushforward.
-/
private lemma lawOn_comp_eq_map_restrict {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {PAST : Ω → α} (hPAST : AEMeasurable PAST P) {SF : Set α}
    (hSF : MeasurableSet SF) {a : α → ℝ} (ha : Measurable a) :
    lawOn P (PAST ⁻¹' SF) (a ∘ PAST) = ((P.map PAST).restrict SF).map a := by
  calc
    lawOn P (PAST ⁻¹' SF) (a ∘ PAST) = ((P.restrict (PAST ⁻¹' SF)).map PAST).map a :=
      (AEMeasurable.map_map_of_aemeasurable ha.aemeasurable hPAST.restrict).symm
    _ = ((P.map PAST).restrict SF).map a := by
      rw [← Measure.restrict_map_of_aemeasurable hPAST hSF]

/-- Under independence of two ae measurable maps, the convolution of the laws on preimage events is
the law of the sum on the intersection. -/
private lemma lawOn_conv {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {PAST : Ω → α} {FUT : Ω → β}
    (hPAST : AEMeasurable PAST P) (hFUT : AEMeasurable FUT P) (hind : IndepFun PAST FUT P)
    {SF : Set α} (hSF : MeasurableSet SF) {SG : Set β} (hSG : MeasurableSet SG)
    {a : α → ℝ} (ha : Measurable a) {b : β → ℝ} (hb : Measurable b) :
    lawOn P (PAST ⁻¹' SF) (a ∘ PAST) ∗ lawOn P (FUT ⁻¹' SG) (b ∘ FUT) =
      lawOn P ((PAST ⁻¹' SF) ∩ (FUT ⁻¹' SG)) (fun ω => a (PAST ω) + b (FUT ω)) := by
  let F : Set Ω := PAST ⁻¹' SF
  let G : Set Ω := FUT ⁻¹' SG
  let pair : Ω → α × β := fun ω => (PAST ω, FUT ω)
  let addab : α × β → ℝ := fun p => a p.1 + b p.2
  have hpair : AEMeasurable pair P := hPAST.prodMk hFUT
  have haddab : Measurable addab := (ha.comp measurable_fst).add (hb.comp measurable_snd)
  have hprod : Measurable (Prod.map a b) := ha.prodMap hb
  have hm1 : lawOn P F (a ∘ PAST) = ((P.map PAST).restrict SF).map a :=
    lawOn_comp_eq_map_restrict hPAST hSF ha
  have hm2 : lawOn P G (b ∘ FUT) = ((P.map FUT).restrict SG).map b :=
    lawOn_comp_eq_map_restrict hFUT hSG hb
  rw [hm1, hm2, Measure.conv]
  let addR : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  have haddR : Measurable addR := measurable_fst.add measurable_snd
  have hstep1 : ((((P.map PAST).restrict SF).map a).prod (((P.map FUT).restrict SG).map b)) =
      (((P.map PAST).restrict SF).prod ((P.map FUT).restrict SG)).map (Prod.map a b) :=
    Measure.map_prod_map _ _ ha hb
  calc
    Measure.map addR ((((P.map PAST).restrict SF).map a).prod (((P.map FUT).restrict SG).map b))
        = Measure.map addR ((((P.map PAST).restrict SF).prod ((P.map FUT).restrict SG)).map
            (Prod.map a b)) := by rw [hstep1]
    _ = (((P.map PAST).restrict SF).prod ((P.map FUT).restrict SG)).map addab := by
          rw [Measure.map_map haddR hprod]
          rfl
    _ = (((P.map PAST).prod (P.map FUT)).restrict (SF ×ˢ SG)).map addab := by
          rw [Measure.prod_restrict]
    _ = ((P.map pair).restrict (SF ×ˢ SG)).map addab := by
          rw [hind.map_prod_eq_prod_map_map hPAST hFUT]
    _ = (P.restrict (pair ⁻¹' (SF ×ˢ SG))).map (addab ∘ pair) := by
          rw [Measure.restrict_map_of_aemeasurable hpair (hSF.prod hSG),
            AEMeasurable.map_map_of_aemeasurable haddab.aemeasurable hpair.restrict]
    _ = lawOn P (F ∩ G) (fun ω => a (PAST ω) + b (FUT ω)) := by
          have hpre : pair ⁻¹' (SF ×ˢ SG) = F ∩ G := by
            ext ω
            simp only [pair, F, G, Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]
          rw [hpre]
          rfl

/-! ### Reversal of the excursion at the first zero -/

/-- [kallenberg2021], before Theorem 12.16: the probability that a walk stays positive up to `n - 1`
and is zero at `n` equals the probability that it stays negative up to `n - 1` and is zero at `n`.
-/
private lemma measure_pos_event_eq_neg_event {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {n : ℕ} (hn : 0 < n) :
    P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} =
      P {ω | (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
  let lastFin : Fin n := ⟨n - 1, by omega⟩
  let D : Set (Fin n → ℝ) :=
    (⋂ i : {i : Fin n // i.val + 1 < n},
        (fun y : Fin n → ℝ => y i.1) ⁻¹' Set.Ioi (0 : ℝ)) ∩
      (fun y : Fin n → ℝ => y lastFin) ⁻¹' {0}
  have hD : MeasurableSet D := by
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun i : {i : Fin n // i.val + 1 < n} =>
        (measurable_pi_apply (X := fun _ : Fin n => ℝ) i.1)
          (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)
    · exact (measurable_pi_apply (X := fun _ : Fin n => ℝ) lastFin) (measurableSet_singleton 0)
  have hDm (y : Fin n → ℝ) : y ∈ D ↔
      (∀ i : Fin n, i.val + 1 < n → 0 < y i) ∧ y lastFin = 0 := by
    simp [D]
  have hleft : P ((fun ω (i : Fin n) => X (i.val + 1) ω) ⁻¹' D) =
      P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} := by
    congr 1
    ext ω
    rw [Set.mem_preimage, hDm]
    constructor
    · rintro ⟨h, hlast⟩
      refine ⟨fun k hk hkn => ?_, ?_⟩
      · have hval : (⟨k - 1, by omega⟩ : Fin n).val = k - 1 := rfl
        have hlt : (⟨k - 1, by omega⟩ : Fin n).val + 1 < n := by
          rw [hval]
          omega
        have h' := h ⟨k - 1, by omega⟩ hlt
        rw [hval] at h'
        have hk' : k - 1 + 1 = k := by omega
        rwa [hk'] at h'
      · have hlast' : X n ω = 0 := by
          have h' := hlast
          simp only [lastFin] at h'
          rwa [show n - 1 + 1 = n by omega] at h'
        exact hlast'
    · rintro ⟨h, hlast⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · exact h (i.val + 1) (by omega) hi
      · have hlast' : X (lastFin.val + 1) ω = 0 := by
          simp only [lastFin]
          rwa [show n - 1 + 1 = n by omega]
        exact hlast'
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hrev := (Kallenberg.Internal.RandomWalk.identDistrib_reversed hX n).measure_mem_eq hD
  rw [← hleft, hrev]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hX.zero_ae] with ω h0
  rw [Set.mem_preimage, hDm]
  constructor
  · rintro ⟨h, hlast⟩
    have hlast' : X n ω - X (n - 1 - lastFin.val) ω = 0 := hlast
    have hsub : n - 1 - lastFin.val = 0 := by simp [lastFin]
    rw [hsub, h0, sub_zero] at hlast'
    refine ⟨fun k hk hkn => ?_, hlast'⟩
    have hval : (⟨n - 1 - k, by omega⟩ : Fin n).val = n - 1 - k := rfl
    have hlt : (⟨n - 1 - k, by omega⟩ : Fin n).val + 1 < n := by
      rw [hval]
      omega
    have h' := h ⟨n - 1 - k, by omega⟩ hlt
    rw [hval] at h'
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    rw [hidx, hlast', zero_sub, neg_pos] at h'
    exact h'
  · rintro ⟨hneg, hn0⟩
    refine ⟨fun i hi => ?_, ?_⟩
    · have hk1 : 0 < n - 1 - i.val := by omega
      have hk2 : n - 1 - i.val < n := by omega
      have h' := hneg (n - 1 - i.val) hk1 hk2
      rw [hn0, zero_sub, neg_pos]
      exact h'
    · have hsub : n - 1 - lastFin.val = 0 := by simp [lastFin]
      rw [hsub, h0, hn0, sub_zero]

/-- [kallenberg2021], before Theorem 12.16: the two expressions of `χ⁰`. For `n ≥ 1`, the
probability that `X_1, …, X_{n-1}` are positive and `X_n = 0` is the probability that they are
negative and `X_n = 0`. For `n = 1` both are `P(X_1 = 0)`. -/
theorem firstZeroAfterPosLaw_singleton_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {n : ℕ} (hn : 0 < n) :
    firstZeroAfterPosLaw X P {n} = P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} ∧
      firstZeroAfterPosLaw X P {n} = P {ω | (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
  have hzero := firstZeroAfterPosLaw_singleton X P n
  constructor
  · rw [hzero]
    congr 1
    ext ω
    simp [hn]
  · rw [hzero]
    have hpos : P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} =
        P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} := by
      congr 1
      ext ω
      simp [hn]
    rw [hpos, measure_pos_event_eq_neg_event hX hn]

/-- The intersection of a rectangle `{n} ×ˢ B` with the height-zero hyperplane. -/
private lemma singleton_prod_inter_height_zero (n : ℕ) (B : Set ℝ) :
    (({n} ×ˢ B : Set (ℕ × ℝ)) ∩ {p | p.2 = 0}) = {n} ×ˢ (B ∩ {0}) := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp1, hp2⟩, hp0⟩
    exact ⟨hp1, hp2, hp0⟩
  · rintro ⟨hp1, hp2, hp0⟩
    exact ⟨⟨hp1, hp2⟩, hp0⟩

/-- The event that the first weak ascending ladder time is `n`, at height zero, agrees almost surely
with the event that the walk stays strictly negative before `n` and is zero at `n`. -/
private lemma weakAsc_event_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    {ω | weakAscTime X 1 ω = n ∧ X n ω = 0} =ᵐ[P]
      {ω | 0 < n ∧ (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
  filter_upwards [hX.zero_ae] with ω h0
  apply propext
  constructor
  · rintro ⟨ht, hn0⟩
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff] at ht
    refine ⟨ht.1, fun k hk hkn => ?_, hn0⟩
    have := ht.2.2 k hk hkn
    rw [h0] at this
    exact not_le.1 this
  · rintro ⟨hn, hneg, hn0⟩
    refine ⟨(Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun k => X k ω) n).2 ?_, hn0⟩
    refine ⟨hn, ?_, fun k hk hkn => ?_⟩
    · rw [h0, hn0]
    · rw [h0]
      exact not_le.2 (hneg k hk hkn)

/-- The event that the first weak descending ladder time is `n`, at height zero, agrees almost
surely with the event that the walk stays strictly positive before `n` and is zero at `n`. -/
private lemma weakDesc_event_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    {ω | weakDescTime X 1 ω = n ∧ X n ω = 0} =ᵐ[P]
      {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} := by
  filter_upwards [hX.zero_ae] with ω h0
  apply propext
  constructor
  · rintro ⟨ht, hn0⟩
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff] at ht
    refine ⟨ht.1, fun k hk hkn => ?_, hn0⟩
    have := ht.2.2 k hk hkn
    rw [h0] at this
    exact not_le.1 this
  · rintro ⟨hn, hpos, hn0⟩
    refine ⟨(Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) n).2 ?_, hn0⟩
    refine ⟨hn, ?_, fun k hk hkn => ?_⟩
    · rw [h0, hn0]
    · rw [h0]
      exact not_le.2 (hpos k hk hkn)

/-- [kallenberg2021], proof of Theorem 12.16 (ii): the parts of `ψ⁺` and of `ψ⁻` at height `0` are
both equal to `χ⁰`, seen on `ℕ × {0}`. -/
theorem weakLaw_restrict_height_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    (weakAscLaw X P).restrict {p | p.2 = 0} = (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) ∧
      (weakDescLaw X P).restrict {p | p.2 = 0} = (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) := by
  have hXm : ∀ n, AEMeasurable (X n) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  have hdesc : MeasurableSet {p : ℝ × ℝ | (· ≥ ·) p.1 p.2} :=
    measurableSet_le (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst
  constructor
  · refine measure_eq_of_singleton_prod fun n B hB => ?_
    rw [Measure.restrict_apply ((measurableSet_singleton n).prod hB),
      singleton_prod_inter_height_zero n B,
      ladderLaw_singleton_prod measurableSet_le' hXm n (hB.inter (measurableSet_singleton 0)),
      Measure.prod_prod, Measure.dirac_apply' (0 : ℝ) hB]
    by_cases h0 : (0 : ℝ) ∈ B
    · have hB0 : B ∩ {0} = {0} := by ext x; simp [h0]
      rw [hB0]
      simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
      by_cases hn : 0 < n
      · have hset : {ω | ladderTime (· ≤ ·) (fun k => X k ω) 1 = ↑n ∧ X n ω ∈ ({0} : Set ℝ)} =
            {ω | weakAscTime X 1 ω = n ∧ X n ω = 0} := by
          ext ω
          simp [weakAscTime]
        rw [hset, measure_congr (weakAsc_event_eq_zero hX n), (firstZeroAfterPosLaw_singleton_eq hX hn).2]
        congr 1
        ext ω
        simp [hn]
      · have hn0 : n = 0 := by omega
        subst hn0
        have hempty : {ω | weakAscTime X 1 ω = (0 : ℕ∞) ∧ X 0 ω ∈ ({0} : Set ℝ)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h0' : ladderTime (· ≤ ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by simpa using h.1
          rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun k => X k ω) 0] at h0'
          omega
        change P {ω | weakAscTime X 1 ω = (0 : ℕ∞) ∧ X 0 ω ∈ ({0} : Set ℝ)} = firstZeroAfterPosLaw X P {0}
        rw [hempty, measure_empty, firstZeroAfterPosLaw_singleton X P 0]
        have hze : {ω | 0 < 0 ∧ (∀ k, 0 < k → k < 0 → 0 < X k ω) ∧ X 0 ω = 0} = ∅ := by
          ext ω
          simp
        rw [hze, measure_empty]
    · simp only [Set.indicator_of_notMem h0, mul_zero]
      have hBempty : B ∩ {0} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hx0
        exact h0 (hx0 ▸ hx)
      rw [hBempty]
      have hempty : {ω | ladderTime (· ≤ ·) (fun k => X k ω) 1 = ↑n ∧ X n ω ∈ (∅ : Set ℝ)} = ∅ := by
        ext ω
        simp
      rw [hempty, measure_empty]
  · refine measure_eq_of_singleton_prod fun n B hB => ?_
    rw [Measure.restrict_apply ((measurableSet_singleton n).prod hB),
      singleton_prod_inter_height_zero n B,
      ladderLaw_singleton_prod hdesc hXm n (hB.inter (measurableSet_singleton 0)),
      Measure.prod_prod, Measure.dirac_apply' (0 : ℝ) hB]
    by_cases h0 : (0 : ℝ) ∈ B
    · have hB0 : B ∩ {0} = {0} := by ext x; simp [h0]
      rw [hB0]
      simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
      by_cases hn : 0 < n
      · have hset : {ω | ladderTime (· ≥ ·) (fun k => X k ω) 1 = ↑n ∧ X n ω ∈ ({0} : Set ℝ)} =
            {ω | weakDescTime X 1 ω = n ∧ X n ω = 0} := by
          ext ω
          simp [weakDescTime]
        rw [hset, measure_congr (weakDesc_event_eq_zero hX n), (firstZeroAfterPosLaw_singleton_eq hX hn).1]
        congr 1
        ext ω
        simp [hn]
      · have hn0 : n = 0 := by omega
        subst hn0
        have hempty : {ω | weakDescTime X 1 ω = (0 : ℕ∞) ∧ X 0 ω ∈ ({0} : Set ℝ)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have h0' : ladderTime (· ≥ ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by simpa using h.1
          rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) 0] at h0'
          omega
        change P {ω | weakDescTime X 1 ω = (0 : ℕ∞) ∧ X 0 ω ∈ ({0} : Set ℝ)} = firstZeroAfterPosLaw X P {0}
        rw [hempty, measure_empty, firstZeroAfterPosLaw_singleton X P 0]
        have hze : {ω | 0 < 0 ∧ (∀ k, 0 < k → k < 0 → 0 < X k ω) ∧ X 0 ω = 0} = ∅ := by
          ext ω
          simp
        rw [hze, measure_empty]
    · simp only [Set.indicator_of_notMem h0, mul_zero]
      have hBempty : B ∩ {0} = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hx0
        exact h0 (hx0 ▸ hx)
      rw [hBempty]
      have hempty : {ω | ladderTime (· ≥ ·) (fun k => X k ω) 1 = ↑n ∧ X n ω ∈ (∅ : Set ℝ)} = ∅ := by
        ext ω
        simp
      rw [hempty, measure_empty]

/-- The convolution of two one-step pushforwards along time coordinates, applied to a rectangle. -/
private lemma map_prod_push_apply (ν η : Measure ℝ) [SFinite ν] [SFinite η] (k l n : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (((ν.map (fun x : ℝ => (k, x))).prod (η.map (fun y : ℝ => (l, y))))
        ((fun p : (ℕ × ℝ) × (ℕ × ℝ) => p.1 + p.2) ⁻¹' ({n} ×ˢ B))) =
      if k + l = n then (ν ∗ η) B else 0 := by
  let f : ℝ → ℕ × ℝ := fun x => (k, x)
  let g : ℝ → ℕ × ℝ := fun y => (l, y)
  let h : ℝ × ℝ → ℕ × ℝ := fun p => ((k + l : ℕ), p.1 + p.2)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have hpm : Measurable (Prod.map f g) := hf.prodMap hg
  have hfm : (ν.map f).prod (η.map g) = (ν.prod η).map (Prod.map f g) :=
    Measure.map_prod_map ν η hf hg
  have hS : MeasurableSet ((fun p : (ℕ × ℝ) × (ℕ × ℝ) => p.1 + p.2) ⁻¹' ({n} ×ˢ B)) :=
    measurable_add ((measurableSet_singleton n).prod hB)
  rw [hfm, Measure.map_apply hpm hS]
  have hpre0 : (Prod.map f g) ⁻¹' ((fun p : (ℕ × ℝ) × (ℕ × ℝ) => p.1 + p.2) ⁻¹' ({n} ×ˢ B)) =
      h ⁻¹' ({n} ×ˢ B) := by
    ext p
    rfl
  rw [hpre0]
  by_cases hkl : k + l = n
  · rw [ite_eq_left hkl]
    have hpre : h ⁻¹' ({n} ×ˢ B) = (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' B := by
      ext p
      simp [h, hkl]
    rw [hpre, Measure.conv, Measure.map_apply measurable_add hB]
  · rw [ite_eq_right hkl]
    have hpre : h ⁻¹' ({n} ×ˢ B) = ∅ := by
      ext p
      simp [h, hkl]
    rw [hpre, measure_empty]

/-- The mass of `{n} ×ˢ B` under `(fromSlices ν) ∗ (fromSlices η)` is the finite sum over the
decompositions of `n`. -/
private lemma conv_fromSlices_apply (ν η : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)]
    [∀ n, IsFiniteMeasure (η n)]
    (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    (fromSlices ν ∗ fromSlices η) ({n} ×ˢ B) =
      ∑ k ∈ Finset.range (n + 1), (ν k ∗ η (n - k)) B := by
  classical
  let m : ℕ → Measure (ℕ × ℝ) := fun k => (ν k).map (fun x : ℝ => (k, x))
  let m' : ℕ → Measure (ℕ × ℝ) := fun l => (η l).map (fun x : ℝ => (l, x))
  have hS : ∀ l, SFinite (m' l) := fun l => inferInstance
  change ((Measure.sum m) ∗ (Measure.sum m')) ({n} ×ˢ B) = _
  rw [Measure.conv, Measure.map_apply measurable_add ((measurableSet_singleton n).prod hB),
    Measure.prod_sum, Measure.sum_apply _ (measurable_add ((measurableSet_singleton n).prod hB))]
  have hterm : ∀ p : ℕ × ℕ,
      ((m p.1).prod (m' p.2)) ((fun p : (ℕ × ℝ) × (ℕ × ℝ) => p.1 + p.2) ⁻¹' ({n} ×ˢ B)) =
        if p.1 + p.2 = n then (ν p.1 ∗ η p.2) B else 0 := by
    rintro ⟨k, l⟩
    exact map_prod_push_apply (ν k) (η l) k l n hB
  simp_rw [hterm]
  rw [ENNReal.tsum_prod']
  have hinner : ∀ k : ℕ,
      (∑' l : ℕ, if k + l = n then (ν k ∗ η l) B else 0) =
        if k ≤ n then (ν k ∗ η (n - k)) B else 0 := by
    intro k
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk]
      rw [tsum_eq_single (n - k)]
      · rw [ite_eq_left (by omega)]
      · intro l hl
        rw [ite_eq_right]
        omega
    · rw [ite_eq_right hk]
      have hzero : ∀ l, (if k + l = n then (ν k ∗ η l) B else 0) = 0 := by
        intro l
        rw [ite_eq_right]
        omega
      simp_rw [hzero]
      exact tsum_zero
  simp_rw [hinner]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
  · intro k hk
    rw [ite_eq_right]
    rw [Finset.mem_range, not_lt] at hk
    omega

/-- `fromSlices` commutes with convolution: the time slices of the convolution are finite
convolutions of the slices. -/
private lemma fromSlices_conv (ν η : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)]
    [∀ n, IsFiniteMeasure (η n)] :
    fromSlices ν ∗ fromSlices η =
      fromSlices (fun n => ∑ k ∈ Finset.range (n + 1), ν k ∗ η (n - k)) := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have h1 := conv_fromSlices_apply ν η n hB
  have h2 := fromSlices_apply_singleton_prod
    (fun n => ∑ k ∈ Finset.range (n + 1), ν k ∗ η (n - k)) n hB
  rw [h1, h2, Measure.finsetSum_apply]

/-! ### Time slices of the ladder laws -/

/-- The time slice at `n` of `χ⁺`. -/
private noncomputable def strictAscSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  lawOn P {ω | strictAscTime X 1 ω = n} (X n)

/-- The time slice at `n` of `ψ⁺`. -/
private noncomputable def weakAscSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  lawOn P {ω | weakAscTime X 1 ω = n} (X n)

/-- The time slice at `n` of `χ⁻`. -/
private noncomputable def strictDescSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  lawOn P {ω | strictDescTime X 1 ω = n} (X n)

/-- The time slice at `n` of `ψ⁻`. -/
private noncomputable def weakDescSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  lawOn P {ω | weakDescTime X 1 ω = n} (X n)

/-- The time slice at `n` of `χ⁰`, seen at height `0`. -/
private noncomputable def firstZeroSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  firstZeroAfterPosLaw X P {n} • Measure.dirac (0 : ℝ)

/-- The time slice at `n` of `δ_1 ⊗ μ`, the step law at time `1`. -/
private noncomputable def stepSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  if n = 1 then P.map (X 1) else 0

/-- The time slice at `n` of `δ_0`, the unit mass at `(0, 0)`. -/
private noncomputable def deltaSlice (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac (0 : ℝ) else 0

/-- The time slice at `n` of `ρ`, the law at time `n` of a path strictly positive up to `n`. -/
private noncomputable def posSlice {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (n : ℕ) : Measure ℝ :=
  if n = 0 then Measure.dirac (0 : ℝ) else
    lawOn P {ω | (∀ k, 0 < k → k < n → 0 < X k ω) ∧ 0 < X n ω} (X n)

/-- The measure `χ⁺` is the `fromSlices` measure of its time slices. -/
private lemma strictAscLaw_eq_fromSlices {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictAscLaw X P = fromSlices (strictAscSlice X P) := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (strictAscSlice X P) n hB
  have hlad := ladderLaw_singleton_prod measurableSet_lt'
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX) n hB
  rw [hlad, hfrom]
  unfold strictAscSlice
  rw [lawOn_apply (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n) hB]
  try rfl

/-- The measure `ψ⁺` is the `fromSlices` measure of its time slices. -/
private lemma weakAscLaw_eq_fromSlices {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakAscLaw X P = fromSlices (weakAscSlice X P) := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (weakAscSlice X P) n hB
  have hlad := ladderLaw_singleton_prod measurableSet_le'
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX) n hB
  rw [hlad, hfrom]
  unfold weakAscSlice
  rw [lawOn_apply (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n) hB]
  try rfl

/-- The measure `χ⁻` is the `fromSlices` measure of its time slices. -/
private lemma strictDescLaw_eq_fromSlices {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictDescLaw X P = fromSlices (strictDescSlice X P) := by
  have hgt : MeasurableSet {p : ℝ × ℝ | (· > ·) p.1 p.2} :=
    measurableSet_lt measurable_snd measurable_fst
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (strictDescSlice X P) n hB
  have hlad := ladderLaw_singleton_prod hgt
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX) n hB
  rw [hlad, hfrom]
  unfold strictDescSlice
  rw [lawOn_apply (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n) hB]
  try rfl

/-- The measure `ψ⁻` is the `fromSlices` measure of its time slices. -/
private lemma weakDescLaw_eq_fromSlices {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakDescLaw X P = fromSlices (weakDescSlice X P) := by
  have hge : MeasurableSet {p : ℝ × ℝ | (· ≥ ·) p.1 p.2} :=
    measurableSet_le (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (weakDescSlice X P) n hB
  have hlad := ladderLaw_singleton_prod hge
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX) n hB
  rw [hlad, hfrom]
  unfold weakDescSlice
  rw [lawOn_apply (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n) hB]
  try rfl

/-- The measure `χ⁰` on `ℕ × {0}` is the `fromSlices` measure of its time slices. -/
private lemma firstZeroProd_eq_fromSlices {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) :
    (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) = fromSlices (firstZeroSlice X P) := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (firstZeroSlice X P) n hB
  rw [Measure.prod_prod, hfrom]
  unfold firstZeroSlice
  simp [Measure.smul_apply]

/-- The measure `δ_1 ⊗ μ` is the `fromSlices` measure of its time slices. -/
private lemma stepProd_eq_fromSlices {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) [SFinite (P.map (X 1))] :
    (Measure.dirac (1 : ℕ)).prod (P.map (X 1)) = fromSlices (stepSlice X P) := by
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hfrom := fromSlices_apply_singleton_prod (stepSlice X P) n hB
  rw [Measure.prod_prod, Measure.dirac_apply' (1 : ℕ) (measurableSet_singleton n), hfrom]
  unfold stepSlice
  by_cases hn : n = 1
  · subst hn
    simp
  · have hne : n ≠ 1 := hn
    simp [hne]

/-- Two families with equal slices give equal `fromSlices` measures. -/
private lemma fromSlices_eq_of_slice_eq {ν η : ℕ → Measure ℝ} (h : ∀ n, ν n = η n) :
    fromSlices ν = fromSlices η := by
  simp [fromSlices, h]

/-! ### Past and future vectors of a walk -/

/-- The walk shifted at time `k`. -/
private noncomputable def shiftedWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) : ℕ → Ω → ℝ :=
  fun j ω => X (k + j) ω - X k ω

/-- The vector `(X_0, …, X_k)`. -/
private noncomputable def pastVec {Ω : Type*} (X : ℕ → Ω → ℝ) (k : ℕ) : Ω → (Fin (k + 1) → ℝ) :=
  fun ω i => X i.val ω

/-- The vector `(X_k - X_k, X_{k+1} - X_k, …, X_{k+m} - X_k)`. -/
private noncomputable def futureVec {Ω : Type*} (X : ℕ → Ω → ℝ) (k m : ℕ) :
    Ω → (Fin (m + 1) → ℝ) :=
  fun ω i => X (k + i.val) ω - X k ω

/-- The finite prefix of a walk is ae measurable. -/
private lemma aemeasurable_pastVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k : ℕ) :
    AEMeasurable (pastVec X k) P := by
  rw [aemeasurable_pi_iff]
  exact fun i => Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX i.val

/-- The finite shifted prefix of a walk is ae measurable. -/
private lemma aemeasurable_futureVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k m : ℕ) :
    AEMeasurable (futureVec X k m) P := by
  rw [aemeasurable_pi_iff]
  exact fun i => (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX (k + i.val)).sub
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX k)

/-- The past and future vectors at time `k` are independent. -/
private lemma indepFun_pastVec_futureVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k m : ℕ) :
    IndepFun (pastVec X k) (futureVec X k m) P :=
  Kallenberg.Internal.RandomWalk.indepFun_past_future hX k m

/-- The future vector has the same law as the past vector of the same length. -/
private lemma identDistrib_futureVec_pastVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k m : ℕ) :
    IdentDistrib (futureVec X k m) (pastVec X m) P P := by
  have hφ : Measurable fun (f : ℕ → ℝ) (i : Fin (m + 1)) => f i.val :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (X := fun _ : ℕ => ℝ) i.val
  have h := (Kallenberg.Internal.RandomWalk.identDistrib_shift hX k).comp hφ
  have h1 : (fun (f : ℕ → ℝ) (i : Fin (m + 1)) => f i.val) ∘
      (fun ω (j : ℕ) => X (k + j) ω - X k ω) = futureVec X k m := by
    funext ω i
    rfl
  have h2 : (fun (f : ℕ → ℝ) (i : Fin (m + 1)) => f i.val) ∘
      (fun ω (j : ℕ) => X j ω) = pastVec X m := by
    funext ω i
    rfl
  rwa [h1, h2] at h

/-- The set of finite vectors that are strictly positive after time `0`. -/
private def posSet (N : ℕ) : Set (Fin N → ℝ) :=
  ⋂ i : {i : Fin N // 0 < i.val}, (fun y : Fin N → ℝ => y i.1) ⁻¹' Set.Ioi (0 : ℝ)

/-- Membership in `posSet`. -/
private lemma mem_posSet {N : ℕ} {y : Fin N → ℝ} :
    y ∈ posSet N ↔ ∀ i : Fin N, 0 < i.val → 0 < y i := by
  constructor
  · intro h i hi
    have h' : ∀ i : {i : Fin N // 0 < i.val}, 0 < y i.1 := by simpa [posSet] using h
    exact h' ⟨i, hi⟩
  · intro h
    rw [posSet]
    exact Set.mem_iInter.2 fun i => h i.1 i.2

/-- `posSet` is measurable. -/
private lemma measurableSet_posSet (N : ℕ) : MeasurableSet (posSet N) := by
  unfold posSet
  exact MeasurableSet.iInter fun i : {i : Fin N // 0 < i.val} =>
    (measurable_pi_apply (X := fun _ : Fin N => ℝ) i.1)
      (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)

/-- The finite vectors whose first strict ladder time is `k`. -/
private def strictAscSet (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {y | 0 < k ∧ y 0 < y (Fin.last k) ∧
    ∀ i : {i : Fin (k + 1) // 0 < i.val ∧ i.val < k}, y i.1 ≤ y 0}

/-- Membership in `strictAscSet`. -/
private lemma mem_strictAscSet {k : ℕ} {y : Fin (k + 1) → ℝ} :
    y ∈ strictAscSet k ↔ 0 < k ∧ y 0 < y (Fin.last k) ∧
      ∀ i : Fin (k + 1), 0 < i.val → i.val < k → y i ≤ y 0 := by
  constructor
  · rintro ⟨h, hlt, hrest⟩
    exact ⟨h, hlt, fun i hi1 hi2 => hrest ⟨i, hi1, hi2⟩⟩
  · rintro ⟨h, hlt, hrest⟩
    exact ⟨h, hlt, fun i => hrest i.1 i.2.1 i.2.2⟩

/-- `strictAscSet` is measurable. -/
private lemma measurableSet_strictAscSet (k : ℕ) : MeasurableSet (strictAscSet k) := by
  by_cases hk : 0 < k
  · have hEq : strictAscSet k =
        {y : Fin (k + 1) → ℝ | y 0 < y (Fin.last k)} ∩
          ⋂ i : {i : Fin (k + 1) // 0 < i.val ∧ i.val < k}, {y | y i.1 ≤ y 0} := by
      ext y
      simp [strictAscSet, hk]
    rw [hEq]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) 0)
        (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) (Fin.last k))
    · exact measurableSet_le (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) i.1)
        (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) 0)
  · have hEq : strictAscSet k = ∅ := by
      ext y
      simp [strictAscSet, hk]
    rw [hEq]
    exact MeasurableSet.empty

/-- The finite vectors whose first weak ascending ladder time is `k`. -/
private def weakAscSet (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {y | 0 < k ∧ y 0 ≤ y (Fin.last k) ∧
    ∀ i : {i : Fin (k + 1) // 0 < i.val ∧ i.val < k}, y i.1 < y 0}

/-- Membership in `weakAscSet`. -/
private lemma mem_weakAscSet {k : ℕ} {y : Fin (k + 1) → ℝ} :
    y ∈ weakAscSet k ↔ 0 < k ∧ y 0 ≤ y (Fin.last k) ∧
      ∀ i : Fin (k + 1), 0 < i.val → i.val < k → y i < y 0 := by
  constructor
  · rintro ⟨h, hlt, hrest⟩
    exact ⟨h, hlt, fun i hi1 hi2 => hrest ⟨i, hi1, hi2⟩⟩
  · rintro ⟨h, hlt, hrest⟩
    exact ⟨h, hlt, fun i => hrest i.1 i.2.1 i.2.2⟩

/-- `weakAscSet` is measurable. -/
private lemma measurableSet_weakAscSet (k : ℕ) : MeasurableSet (weakAscSet k) := by
  by_cases hk : 0 < k
  · have hEq : weakAscSet k =
        {y : Fin (k + 1) → ℝ | y 0 ≤ y (Fin.last k)} ∩
          ⋂ i : {i : Fin (k + 1) // 0 < i.val ∧ i.val < k}, {y | y i.1 < y 0} := by
      ext y
      simp [weakAscSet, hk]
    rw [hEq]
    refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_le (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) 0)
        (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) (Fin.last k))
    · exact measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) i.1)
        (measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) 0)
  · have hEq : weakAscSet k = ∅ := by
      ext y
      simp [weakAscSet, hk]
    rw [hEq]
    exact MeasurableSet.empty

/-- The first strict ascending ladder time of a walk in terms of `strictAscSet`. -/
private lemma pastVec_mem_strictAscSet_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    pastVec X k ω ∈ strictAscSet k ↔ strictAscTime X 1 ω = k := by
  rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun j => X j ω) k, mem_strictAscSet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [pastVec, Fin.last] using h2, fun i hi1 hi2 => ?_⟩
    simpa [pastVec] using not_lt.2 (h3 ⟨i, by omega⟩ (by simpa using hi1) (by simpa using hi2))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [pastVec, Fin.last] using h2, fun i hi1 hi2 => ?_⟩
    simpa [pastVec] using not_lt.1 (h3 i.val hi1 hi2)

/-- The first weak ascending ladder time of a walk in terms of `weakAscSet`. -/
private lemma pastVec_mem_weakAscSet_iff {Ω : Type*} {X : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    pastVec X k ω ∈ weakAscSet k ↔ weakAscTime X 1 ω = k := by
  rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun j => X j ω) k, mem_weakAscSet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [pastVec, Fin.last] using h2, fun i hi1 hi2 => ?_⟩
    simpa [pastVec] using not_le.2 (h3 ⟨i, by omega⟩ (by simpa using hi1) (by simpa using hi2))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, by simpa [pastVec, Fin.last] using h2, fun i hi1 hi2 => ?_⟩
    simpa [pastVec] using not_le.1 (h3 i.val hi1 hi2)

/-- Two identically distributed maps give the same law when restricted to their preimages. -/
private lemma lawOn_eq_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {f g : Ω → α} (h : IdentDistrib f g P P) {S : Set α} (hS : MeasurableSet S)
    {a : α → ℝ} (ha : Measurable a) :
    lawOn P (f ⁻¹' S) (a ∘ f) = lawOn P (g ⁻¹' S) (a ∘ g) := by
  rw [lawOn_comp_eq_map_restrict h.aemeasurable_fst hS ha,
    lawOn_comp_eq_map_restrict h.aemeasurable_snd hS ha, h.map_eq]

/-- The value of a random walk at time `0` is a unit mass at `0`. -/
private lemma map_X_zero_eq_dirac {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    P.map (X 0) = Measure.dirac (0 : ℝ) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  calc
    P.map (X 0) = P.map (fun _ : Ω => (0 : ℝ)) := by
      apply Measure.map_congr
      filter_upwards [hX.zero_ae] with ω hω
      exact hω
    _ = Measure.dirac (0 : ℝ) := by
      ext B hB
      rw [Measure.map_apply measurable_const hB]
      by_cases h0 : (0 : ℝ) ∈ B <;> simp [h0]

/-- `strictAscSlice` is the law of the past vector on `strictAscSet`. -/
private lemma strictAscSlice_eq_lawOn_pastVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) :
    strictAscSlice X P n = lawOn P (pastVec X n ⁻¹' strictAscSet n) (fun ω => X n ω) := by
  unfold strictAscSlice
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_preimage, pastVec_mem_strictAscSet_iff]

/-- `weakAscSlice` is the law of the past vector on `weakAscSet`. -/
private lemma weakAscSlice_eq_lawOn_pastVec {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (n : ℕ) :
    weakAscSlice X P n = lawOn P (pastVec X n ⁻¹' weakAscSet n) (fun ω => X n ω) := by
  unfold weakAscSlice
  congr 1
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_preimage, pastVec_mem_weakAscSet_iff]

/-- `posSlice` is the law of the past vector on `posSet`. -/
private lemma posSlice_eq_lawOn_posSet {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    posSlice X P n = lawOn P (pastVec X n ⁻¹' posSet (n + 1)) (fun ω => X n ω) := by
  cases n with
  | zero =>
      have hpre : pastVec X 0 ⁻¹' posSet 1 = Set.univ := by
        ext ω
        simp [pastVec, posSet]
      simp only [posSlice, ↓reduceIte]
      rw [hpre, lawOn, Measure.restrict_univ, map_X_zero_eq_dirac hX]
  | succ n =>
      simp only [posSlice, Nat.succ_ne_zero, ↓reduceIte]
      congr 1
      ext ω
      rw [Set.mem_preimage, mem_posSet]
      constructor
      · rintro ⟨h, hlast⟩ i hi
        by_cases hlt : i.val < n + 1
        · exact h i.val hi hlt
        · have heq : i.val = n + 1 := by
            have := i.isLt
            omega
          simpa [pastVec, heq] using hlast
      · rintro h
        refine ⟨fun k hk hkn => ?_, ?_⟩
        · exact h ⟨k, by omega⟩ (by simpa using hk)
        · exact h ⟨n + 1, by omega⟩ (by simp)

/-- The last-coordinate map composed with a future vector is the shifted walk. -/
private lemma lastCoord_comp_futureVec {Ω : Type*} {X : ℕ → Ω → ℝ} (k n : ℕ) :
    (fun y : Fin (n + 1) → ℝ => y (Fin.last n)) ∘ futureVec X k n =
      fun ω => shiftedWalk X k n ω := by
  funext ω
  simp [futureVec, shiftedWalk]

/-- The last-coordinate map composed with a past vector is the walk at time `n`. -/
private lemma lastCoord_comp_pastVec {Ω : Type*} {X : ℕ → Ω → ℝ} (n : ℕ) :
    (fun y : Fin (n + 1) → ℝ => y (Fin.last n)) ∘ pastVec X n = fun ω => X n ω := by
  funext ω
  simp [pastVec]

/-- The strict ascending ladder law of the shifted walk is the strict ascending slice of the
original walk. -/
private lemma lawOn_futureStrictAsc_eq_strictAscSlice {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k n : ℕ) :
    lawOn P (futureVec X k n ⁻¹' strictAscSet n) (fun ω => shiftedWalk X k n ω) =
      strictAscSlice X P n := by
  rw [strictAscSlice_eq_lawOn_pastVec]
  have h := lawOn_eq_of_identDistrib (identDistrib_futureVec_pastVec hX k n)
    (measurableSet_strictAscSet n)
    (a := fun y : Fin (n + 1) → ℝ => y (Fin.last n))
    (measurable_pi_apply (X := fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  rwa [lastCoord_comp_futureVec k n, lastCoord_comp_pastVec n] at h

/-- The finite vectors whose last coordinate is a strict maximum. -/
private def strictMaxSet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {y | ∀ i : {i : Fin (m + 1) // i.val < m}, y i.1 < y (Fin.last m)}

/-- Membership in `strictMaxSet`. -/
private lemma mem_strictMaxSet {m : ℕ} {y : Fin (m + 1) → ℝ} :
    y ∈ strictMaxSet m ↔ ∀ i : Fin (m + 1), i.val < m → y i < y (Fin.last m) := by
  constructor
  · rintro h i hi
    exact h ⟨i, hi⟩
  · rintro h i
    exact h i.1 i.2

/-- `strictMaxSet` is measurable. -/
private lemma measurableSet_strictMaxSet (m : ℕ) : MeasurableSet (strictMaxSet m) := by
  have hEq : strictMaxSet m =
      ⋂ i : {i : Fin (m + 1) // i.val < m},
        {y : Fin (m + 1) → ℝ | y i.1 < y (Fin.last m)} := by
    ext y
    simp [strictMaxSet]
  rw [hEq]
  exact MeasurableSet.iInter fun i : {i : Fin (m + 1) // i.val < m} =>
    measurableSet_lt (measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) i.1)
      (measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) (Fin.last m))

/-- The event that a ladder time of order `j` equals `m` is null measurable for any measurable
relation. -/
private lemma nullMeasurableSet_ladderTime_eq_of_isRandomWalk {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) (j m : ℕ) :
    NullMeasurableSet {ω | ladderTime r (fun k => X k ω) j = (m : ℕ∞)} P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  let Y : ℕ → Ω → ℝ := fun n => (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).mk (X n)
  have hYm : ∀ n, Measurable (Y n) := fun n =>
    (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).measurable_mk
  have hYX : ∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω :=
    ae_all_iff.mpr fun n => (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n).ae_eq_mk
  let 𝓕 : Filtration ℕ mΩ := ⟨fun _ => mΩ, monotone_const, fun _ => le_rfl⟩
  have hAdapted : Adapted 𝓕 Y := fun n => hYm n
  have hST := Kallenberg.isStoppingTime_ladderTime (𝓕 := 𝓕) (Y := Y) hAdapted hr j
  have hmeas : MeasurableSet {ω | ladderTime r (fun k => Y k ω) j = (m : ℕ∞)} :=
    hST.measurableSet_eq_of_countable m
  have hae : {ω | ladderTime r (fun k => X k ω) j = (m : ℕ∞)} =ᵐ[P]
      {ω | ladderTime r (fun k => Y k ω) j = (m : ℕ∞)} := by
    filter_upwards [hYX] with ω hω
    have hfun : (fun k => X k ω) = fun k => Y k ω := funext hω
    rw [hfun]
  exact hmeas.nullMeasurableSet.congr hae.symm

/-- The event that the `j`-th strict ascending ladder time is `m` is null measurable. -/
private lemma nullMeasurableSet_strictAscTime_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (j m : ℕ) :
    NullMeasurableSet {ω | strictAscTime X j ω = (m : ℕ∞)} P :=
  nullMeasurableSet_ladderTime_eq_of_isRandomWalk hX measurableSet_lt' j m

/-- The probability that the last term of a finite prefix is a strict maximum is the positivity
slice law. -/
private lemma lawOn_past_strictMax_eq_posSlice {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (m : ℕ) :
    lawOn P (pastVec X m ⁻¹' strictMaxSet m) (fun ω => X m ω) = posSlice X P m := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hXm : AEMeasurable (X m) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX m
  rw [posSlice_eq_lawOn_posSet hX m]
  ext B hB
  rw [lawOn_apply hXm hB, lawOn_apply hXm hB]
  let E : ℕ → Set Ω := fun j => {ω | strictAscTime X j ω = (m : ℕ∞)} ∩ X m ⁻¹' B
  have hEmeas : ∀ j, NullMeasurableSet (E j) P := fun j =>
    (nullMeasurableSet_strictAscTime_eq hX j m).inter (hXm.nullMeasurableSet_preimage hB)
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    exact Kallenberg.Internal.RandomWalk.eq_of_ladderTime_eq_coe (· < ·) (fun k => X k ω) hi.1 hj.1
  have hEaedisj : Pairwise (Function.onFun (AEDisjoint P) E) := fun i j hij => (hEdisj hij).aedisjoint
  have hunion : pastVec X m ⁻¹' strictMaxSet m ∩ X m ⁻¹' B = ⋃ j : ℕ, E j := by
    ext ω
    rw [Set.mem_inter_iff, Set.mem_preimage, mem_strictMaxSet, Set.mem_iUnion]
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hmax, hBω⟩
      have hmax' : ∀ j < m, X j ω < X m ω := by
        intro j hj
        simpa [pastVec] using hmax ⟨j, by omega⟩ hj
      obtain ⟨j, hj⟩ := (Kallenberg.exists_ladderTime_eq_iff (fun k => X k ω) m).1.mpr hmax'
      exact ⟨j, hj, hBω⟩
    · rintro ⟨j, hj⟩
      have hmax : ∀ k < m, X k ω < X m ω :=
        (Kallenberg.exists_ladderTime_eq_iff (fun k => X k ω) m).1.mp ⟨j, hj.1⟩
      refine ⟨?_, hj.2⟩
      intro i hi
      simpa [pastVec] using hmax i.val hi
  have hlt : P {ω | m < weakDescTime X 1 ω ∧ X m ω ∈ B} =
      P (pastVec X m ⁻¹' posSet (m + 1) ∩ X m ⁻¹' B) := by
    refine measure_congr ?_
    filter_upwards [hX.zero_ae] with ω h0
    apply propext
    rw [Set.mem_inter_iff, Set.mem_preimage, mem_posSet]
    constructor
    · rintro ⟨hdesc, hBω⟩
      refine ⟨fun i hi => ?_, hBω⟩
      have hle : i.val ≤ m := Nat.lt_succ_iff.1 i.isLt
      have h' := (Kallenberg.Internal.RandomWalk.lt_ladderTime_one_iff (· ≥ ·) (fun k => X k ω) m).1
        hdesc i.val hi hle
      rw [h0] at h'
      simpa [pastVec] using not_le.1 h'
    · rintro ⟨hpos, hBω⟩
      refine ⟨?_, hBω⟩
      rw [Kallenberg.Internal.RandomWalk.lt_ladderTime_one_iff (· ≥ ·) (fun k => X k ω) m]
      intro k hk hkm
      rw [h0]
      exact not_le.2 (by
        simpa [pastVec] using hpos ⟨k, by omega⟩ (by simpa using hk))
  rw [hunion, measure_iUnion₀ (μ := P) hEaedisj hEmeas]
  calc
    (∑' j, P (E j)) = ∑' j, P {ω | strictAscTime X j ω = (m : ℕ∞) ∧ X m ω ∈ B} := by
      refine tsum_congr fun j => ?_
      congr 1
    _ = P {ω | m < weakDescTime X 1 ω ∧ X m ω ∈ B} :=
      (Kallenberg.tsum_measure_ladderTime_eq hX m hB).1
    _ = P (pastVec X m ⁻¹' posSet (m + 1) ∩ X m ⁻¹' B) := hlt

/-- The strict maximum positivity slice for the shifted walk. -/
private lemma lawOn_futureStrictMax_eq_posSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k n : ℕ) :
    lawOn P (futureVec X k n ⁻¹' strictMaxSet n) (fun ω => shiftedWalk X k n ω) =
      posSlice X P n := by
  rw [← lawOn_past_strictMax_eq_posSlice hX n]
  have h := lawOn_eq_of_identDistrib (identDistrib_futureVec_pastVec hX k n)
    (measurableSet_strictMaxSet n)
    (a := fun y : Fin (n + 1) → ℝ => y (Fin.last n))
    (measurable_pi_apply (X := fun _ : Fin (n + 1) => ℝ) (Fin.last n))
  rwa [lastCoord_comp_futureVec k n, lastCoord_comp_pastVec n] at h

/-- The strict ascending slice at time `0` vanishes. -/
private lemma strictAscSlice_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) : strictAscSlice X P 0 = 0 := by
  have hE : {ω | strictAscTime X 1 ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : ladderTime (· < ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by
      simpa [strictAscTime] using h
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun k => X k ω) 0] at h'
    omega
  unfold strictAscSlice
  rw [hE]
  simp [lawOn]

/-! ### Elementary measure and sum helpers -/

/-- `lawOn` only depends on the event up to null sets. -/
private lemma lawOn_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E F : Set Ω}
    (h : E =ᵐ[P] F) (Y : Ω → ℝ) : lawOn P E Y = lawOn P F Y := by
  unfold lawOn
  rw [Measure.restrict_congr_set h]

/-- The first weak descending ladder time is `n` iff the walk stays positive before `n` and is
nonpositive at `n`. -/
private lemma weakDesc_event_eq_nonpos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    {ω | weakDescTime X 1 ω = n} =ᵐ[P]
      {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω ≤ 0} := by
  filter_upwards [hX.zero_ae] with ω h0
  apply propext
  constructor
  · intro ht
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) n] at ht
    refine ⟨ht.1, fun k hk hkn => ?_, by simpa [h0] using ht.2.1⟩
    have := ht.2.2 k hk hkn
    rw [h0] at this
    exact not_le.1 this
  · rintro ⟨hn, hpos, hnle⟩
    refine (Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) n).2 ?_
    refine ⟨hn, by simpa [h0] using hnle, fun k hk hkn => ?_⟩
    rw [h0]
    exact not_le.2 (hpos k hk hkn)

/-- The weak descending slice at time `0` vanishes. -/
private lemma weakDescSlice_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    weakDescSlice X P 0 = 0 := by
  have hE : {ω | weakDescTime X 1 ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : ladderTime (· ≥ ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by
      simpa [weakDescTime] using h
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≥ ·) (fun k => X k ω) 0] at h'
    omega
  unfold weakDescSlice
  rw [hE]
  simp [lawOn]

/-- A finite sum over `range (n + 1)` is the sum of the two endpoints and the open interior for
`n ≥ 1`. -/
private lemma sum_range_eq_add_Ioo {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 0 < n) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + (∑ k ∈ Finset.Ioo 0 n, f k) + f n := by
  have h1 : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have h2 : Finset.range (n + 1) = insert n (Finset.range n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [h2, Finset.sum_insert (by simp), h1, Finset.sum_insert (by simp)]
  ac_rfl

/-- A finite sum of s-finite measures is s-finite. -/
private lemma sFinite_finset_sum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    [∀ i, SFinite (μ i)] : SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inferInstance : SFinite (0 : Measure ℝ))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    infer_instance

/-- Convolution of measures is additive in the left argument, including finite sums. -/
private lemma measure_finset_sum_conv_left {ι : Type*} (s : Finset ι)
    (μ : ι → Measure ℝ) (ν : Measure ℝ) [∀ i, SFinite (μ i)] [SFinite ν] :
    (∑ i ∈ s, μ i) ∗ ν = ∑ i ∈ s, μ i ∗ ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : SFinite (∑ i ∈ s, μ i) := sFinite_finset_sum s μ
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_conv, ih]

/-- `lawOn` of a finite measure is finite. -/
private lemma isFiniteMeasure_lawOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (E : Set Ω) (Y : Ω → ℝ) : IsFiniteMeasure (lawOn P E Y) := by
  unfold lawOn
  infer_instance

/-- Splitting an event by a second one in `lawOn`. -/
private lemma lawOn_inter_add_compl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {E F : Set Ω} (hE : NullMeasurableSet E P)
    (hF : NullMeasurableSet F P) :
    lawOn P E Y = lawOn P (E ∩ F) Y + lawOn P (E ∩ Fᶜ) Y := by
  have hun : E = (E ∩ F) ∪ (E ∩ Fᶜ) := by
    ext ω
    simp
  calc
    lawOn P E Y = lawOn P ((E ∩ F) ∪ (E ∩ Fᶜ)) Y :=
      congrArg (fun S : Set Ω => lawOn P S Y) hun
    _ = lawOn P (E ∩ F) Y + lawOn P (E ∩ Fᶜ) Y :=
      lawOn_union hY (hE.inter hF.compl)
        (Set.disjoint_left.2 fun ω h₁ h₂ => h₂.2 h₁.2)

/-- The law `χ⁰` is finite. -/
private lemma isFiniteMeasure_firstZeroAfterPosLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) : IsFiniteMeasure (firstZeroAfterPosLaw X P) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  let A : ℕ → Set Ω := fun n =>
    {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0}
  have hX' : AEMeasurable (fun ω (k : ℕ) => X k ω) P :=
    AEMeasurable.of_eval fun k => Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX k
  have hS (n : ℕ) : MeasurableSet {x : ℕ → ℝ | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < x k) ∧ x n = 0} := by
    by_cases hn : 0 < n
    · have h1 : MeasurableSet {x : ℕ → ℝ | ∀ k : {k : ℕ // 0 < k ∧ k < n}, 0 < x k.1} := by
        have hEq1 : {x : ℕ → ℝ | ∀ k : {k : ℕ // 0 < k ∧ k < n}, 0 < x k.1} =
            ⋂ k : {k : ℕ // 0 < k ∧ k < n},
              (fun x : ℕ → ℝ => x k.1) ⁻¹' Set.Ioi (0 : ℝ) := by
          ext x
          simp
        rw [hEq1]
        exact MeasurableSet.iInter fun k : {k : ℕ // 0 < k ∧ k < n} =>
          (measurable_pi_apply (X := fun _ : ℕ => ℝ) k.1)
            (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)
      have h2 : MeasurableSet {x : ℕ → ℝ | x n = 0} :=
        (measurable_pi_apply (X := fun _ : ℕ => ℝ) n) (measurableSet_singleton 0)
      have hEq : {x : ℕ → ℝ | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < x k) ∧ x n = 0} =
          {x : ℕ → ℝ | ∀ k : {k : ℕ // 0 < k ∧ k < n}, 0 < x k.1} ∩ {x : ℕ → ℝ | x n = 0} := by
        ext x
        simp [hn]
      rw [hEq]
      exact h1.inter h2
    · have hEq : {x : ℕ → ℝ | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < x k) ∧ x n = 0} = ∅ := by
        ext x
        simp [hn]
      rw [hEq]
      exact MeasurableSet.empty
  have hAmeas : ∀ n, NullMeasurableSet (A n) P := fun n =>
    hX'.nullMeasurableSet_preimage (hS n)
  have hAdisj : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpos := hj.2.1 i hi.1 hlt
      rw [hi.2.2] at hpos
      exact lt_irrefl 0 hpos
    · have hpos := hi.2.1 j hj.1 hgt
      rw [hj.2.2] at hpos
      exact lt_irrefl 0 hpos
  have hAaedisj : Pairwise (Function.onFun (AEDisjoint P) A) :=
    fun i j hij => (hAdisj hij).aedisjoint
  refine ⟨?_⟩
  have htot : firstZeroAfterPosLaw X P Set.univ = ∑' n, P (A n) := by
    unfold firstZeroAfterPosLaw
    rw [Measure.sum_apply _ MeasurableSet.univ]
    refine tsum_congr fun n => ?_
    rw [Measure.smul_apply]
    have hdirac : (Measure.dirac (n : ℕ)) (Set.univ : Set ℕ) = 1 := by
      rw [Measure.dirac_apply' n MeasurableSet.univ]
      simp
    rw [hdirac, smul_eq_mul, mul_one]
  rw [htot, ← measure_iUnion₀ hAaedisj hAmeas]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp [measure_univ])

/-- At any positive time, the positivity slice plus the weak descending slice is the last positivity
slice convolved with the step law. -/
private lemma posSlice_add_weakDescSlice_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) (hn : 0 < n) :
    posSlice X P n + weakDescSlice X P n = posSlice X P (n - 1) ∗ P.map (X 1) := by
  cases n with
  | zero => omega
  | succ m =>
    have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
    have hXm : ∀ k, AEMeasurable (X k) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
    let A : Set Ω := pastVec X m ⁻¹' posSet (m + 1)
    let B : Set Ω := {ω | 0 < X (m + 1) ω}
    have hA : NullMeasurableSet A P :=
      (aemeasurable_pastVec hX m).nullMeasurableSet_preimage (measurableSet_posSet (m + 1))
    have hB : NullMeasurableSet B P :=
      (hXm (m + 1)).nullMeasurableSet_preimage
        (show MeasurableSet (Set.Ioi (0 : ℝ)) from measurableSet_Ioi)
    have hpos : posSlice X P (m + 1) = lawOn P (A ∩ B) (fun ω => X (m + 1) ω) := by
      rw [posSlice_eq_lawOn_posSet hX (m + 1)]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, mem_posSet, B, A, pastVec]
      constructor
      · intro h
        refine ⟨fun i hi => h ⟨i.val, by omega⟩ (by simpa using hi), ?_⟩
        exact h ⟨m + 1, by omega⟩ (by omega)
      · rintro ⟨hAω, hBω⟩ i hi
        by_cases hlt : i.val < m + 1
        · exact hAω ⟨i.val, by omega⟩ (by simpa using hi)
        · have heq : i.val = m + 1 := by
            have := i.isLt
            omega
          simpa [heq] using hBω
    have hwc : weakDescSlice X P (m + 1) = lawOn P (A ∩ Bᶜ) (fun ω => X (m + 1) ω) := by
      unfold weakDescSlice
      have hset : {ω | 0 < m + 1 ∧ (∀ k, 0 < k → k < m + 1 → 0 < X k ω) ∧
          X (m + 1) ω ≤ 0} = A ∩ Bᶜ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_preimage, B, A, pastVec, mem_posSet]
        constructor
        · rintro ⟨-, hpos, hle⟩
          refine ⟨fun i hi => hpos i.val hi (by have := i.isLt; omega), ?_⟩
          simpa using hle
        · rintro ⟨hAω, hnot⟩
          refine ⟨by omega, fun k hk hkm => hAω ⟨k, by omega⟩ (by simpa using hk), ?_⟩
          simpa using le_of_not_gt hnot
      rw [lawOn_congr (weakDesc_event_eq_nonpos hX (m + 1)) (fun ω => X (m + 1) ω), hset]
    have hsum : posSlice X P (m + 1) + weakDescSlice X P (m + 1) =
        lawOn P A (fun ω => X (m + 1) ω) := by
      rw [hpos, hwc, ← lawOn_inter_add_compl (hXm (m + 1)) hA hB]
    have hconv := lawOn_conv (P := P) (PAST := pastVec X m) (FUT := futureVec X m 1)
      (hPAST := aemeasurable_pastVec hX m) (hFUT := aemeasurable_futureVec hX m 1)
      (hind := indepFun_pastVec_futureVec hX m 1)
      (SF := posSet (m + 1)) (measurableSet_posSet (m + 1))
      (SG := Set.univ) MeasurableSet.univ
      (a := fun y : Fin (m + 1) → ℝ => y (Fin.last m))
      (ha := measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) (Fin.last m))
      (b := fun z : Fin (1 + 1) → ℝ => z (Fin.last 1))
      (hb := measurable_pi_apply (X := fun _ : Fin (1 + 1) => ℝ) (Fin.last 1))
    have hpast : lawOn P (pastVec X m ⁻¹' posSet (m + 1))
        ((fun y : Fin (m + 1) → ℝ => y (Fin.last m)) ∘ pastVec X m) = posSlice X P m := by
      have hcomp : (fun y : Fin (m + 1) → ℝ => y (Fin.last m)) ∘ pastVec X m =
          fun ω => X m ω := by
        funext ω
        simp [pastVec]
      rw [hcomp, ← posSlice_eq_lawOn_posSet hX m]
    have hfuture : lawOn P (futureVec X m 1 ⁻¹' Set.univ)
        ((fun z : Fin (1 + 1) → ℝ => z (Fin.last 1)) ∘ futureVec X m 1) = P.map (X 1) := by
      have hcomp : (fun z : Fin (1 + 1) → ℝ => z (Fin.last 1)) ∘ futureVec X m 1 =
          fun ω => X (m + 1) ω - X m ω := by
        funext ω
        simp [futureVec]
      rw [hcomp, Set.preimage_univ, lawOn, Measure.restrict_univ]
      exact (Kallenberg.Internal.RandomWalk.identDistrib_step_one hX m).map_eq
    have hrhs : lawOn P (pastVec X m ⁻¹' posSet (m + 1) ∩ futureVec X m 1 ⁻¹' Set.univ)
        (fun ω => (fun y : Fin (m + 1) → ℝ => y (Fin.last m)) (pastVec X m ω) +
          (fun z : Fin (1 + 1) → ℝ => z (Fin.last 1)) (futureVec X m 1 ω)) =
        lawOn P A (fun ω => X (m + 1) ω) := by
      have hset : pastVec X m ⁻¹' posSet (m + 1) ∩ futureVec X m 1 ⁻¹' Set.univ = A := by
        ext ω
        simp [A]
      have hfun : (fun ω => (fun y : Fin (m + 1) → ℝ => y (Fin.last m)) (pastVec X m ω) +
          (fun z : Fin (1 + 1) → ℝ => z (Fin.last 1)) (futureVec X m 1 ω)) =
          fun ω => X (m + 1) ω := by
        funext ω
        simp [pastVec, futureVec]
      rw [hset, hfun]
    rw [hpast, hfuture, hrhs] at hconv
    exact hsum.trans hconv.symm

/-- `lawOn` is additive over a finite disjoint union. -/
private lemma lawOn_finset_biUnion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    {s : Finset ι} {E : ι → Set Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (hdisj : (s : Set ι).Pairwise (Function.onFun Disjoint E))
    (hmeas : ∀ i ∈ s, NullMeasurableSet (E i) P) :
    lawOn P (⋃ i ∈ s, E i) Y = ∑ i ∈ s, lawOn P (E i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lawOn]
  | insert a s ha ih =>
    have hsub : (s : Set ι) ⊆ ((insert a s : Finset ι) : Set ι) := by
      intro i hi
      exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hi))
    have hdisj' : (s : Set ι).Pairwise (Function.onFun Disjoint E) := hdisj.mono hsub
    have hmeas' : ∀ i ∈ s, NullMeasurableSet (E i) P :=
      fun i hi => hmeas i (Finset.mem_insert_of_mem hi)
    have hUnionMeas : NullMeasurableSet (⋃ i ∈ s, E i) P :=
      Finset.nullMeasurableSet_biUnion s hmeas'
    have hdisjA : Disjoint (E a) (⋃ i ∈ s, E i) := by
      refine Set.disjoint_left.2 fun ω h1 h2 => ?_
      rw [Set.mem_iUnion₂] at h2
      obtain ⟨i, hi, h2i⟩ := h2
      have hdisj_ai : Disjoint (E a) (E i) :=
        hdisj (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))
      exact Set.disjoint_left.1 hdisj_ai h1 h2i
    rw [Finset.set_biUnion_insert, lawOn_union hY hUnionMeas hdisjA, Finset.sum_insert ha,
      ih hdisj' hmeas']

/-- The event that the prefix has a strict maximum at `n` decomposes according to the first strict
ascending ladder time. -/
private lemma preimage_strictMax_eq_union {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ} (hn : 0 < n) :
    pastVec X n ⁻¹' strictMaxSet n =
      (pastVec X n ⁻¹' strictAscSet n) ∪
        ⋃ k ∈ Finset.Ioo 0 n,
          ((pastVec X k ⁻¹' strictAscSet k) ∩
            (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) := by
  ext ω
  rw [Set.mem_preimage, mem_strictMaxSet]
  constructor
  · intro hmax
    have hmaxX : ∀ j < n, X j ω < X n ω := by
      intro j hj
      simpa [pastVec] using hmax ⟨j, by omega⟩ hj
    have hex : ∃ k, 0 < k ∧ X 0 ω < X k ω := ⟨n, hn, hmaxX 0 hn⟩
    let k : ℕ := Nat.find hex
    have hkSpec : 0 < k ∧ X 0 ω < X k ω := Nat.find_spec hex
    have hkMin : ∀ j < k, ¬ (0 < j ∧ X 0 ω < X j ω) := fun j hj => Nat.find_min hex hj
    have hkn : k ≤ n := Nat.find_min' hex ⟨hn, hmaxX 0 hn⟩
    have hkAsc : pastVec X k ω ∈ strictAscSet k := by
      rw [pastVec_mem_strictAscSet_iff,
        Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· < ·) (fun j => X j ω) k]
      exact ⟨hkSpec.1, hkSpec.2, fun i hi hik h => hkMin i hik ⟨hi, h⟩⟩
    by_cases hkeq : k = n
    · left
      rw [Set.mem_preimage, mem_strictAscSet]
      refine ⟨by omega, ?_, fun i hi1 hi2 => ?_⟩
      · simpa [pastVec, hkeq] using hkSpec.2
      · have hnot : ¬ (X 0 ω < X i.val ω) :=
          fun h => hkMin i.val (by omega) ⟨by simpa using hi1, h⟩
        simpa [pastVec] using not_lt.1 hnot
    · right
      have hklt : k < n := by omega
      rw [Set.mem_iUnion₂]
      refine ⟨k, Finset.mem_Ioo.2 ⟨hkSpec.1, hklt⟩, ?_⟩
      rw [Set.mem_inter_iff]
      refine ⟨hkAsc, ?_⟩
      rw [Set.mem_preimage, mem_strictMaxSet]
      intro i hi
      have hkadd : k + (n - k) = n := by omega
      have hXlt := hmaxX (k + i.val) (by omega)
      simp only [futureVec, Fin.val_last, hkadd]
      linarith
  · intro hmem i hi
    rcases hmem with hasc | hmemUnion
    · rw [Set.mem_preimage, mem_strictAscSet] at hasc
      rcases hasc with ⟨-, h0n, hrest⟩
      by_cases hi0 : i.val = 0
      · simpa [pastVec, hi0] using h0n
      · have hpos : 0 < i.val := by omega
        have hle := hrest i hpos hi
        have h0nX : X 0 ω < X n ω := by simpa [pastVec] using h0n
        have hile : X i.val ω ≤ X 0 ω := by simpa [pastVec] using hle
        have := lt_of_le_of_lt hile h0nX
        simpa [pastVec] using this
    · rw [Set.mem_iUnion₂] at hmemUnion
      obtain ⟨k, hk, hmemK⟩ := hmemUnion
      rw [Set.mem_inter_iff, Set.mem_preimage, mem_strictAscSet] at hmemK
      rw [Set.mem_preimage, mem_strictMaxSet] at hmemK
      rcases hmemK with ⟨⟨hkpos, h0k, hkrest⟩, hfut⟩
      have hklt : k < n := (Finset.mem_Ioo.1 hk).2
      have hkadd : k + (n - k) = n := by omega
      have hnk : 0 < n - k := by omega
      have hk_xn : X k ω < X n ω := by
        let z : Fin (n - k + 1) := ⟨0, by omega⟩
        have hz : z.val < n - k := by simpa [z] using hnk
        have h0 := hfut z hz
        have hleft : futureVec X k (n - k) ω z = 0 := by simp [futureVec, z]
        have hright : futureVec X k (n - k) ω (Fin.last (n - k)) = X n ω - X k ω := by
          simp [futureVec, hkadd]
        rw [hleft, hright] at h0
        linarith
      have h0kX : X 0 ω < X k ω := by simpa [pastVec] using h0k
      by_cases hi0 : i.val = 0
      · simpa [pastVec, hi0] using lt_trans h0kX hk_xn
      · have hpos : 0 < i.val := by omega
        by_cases hik : i.val < k
        · have hile : X i.val ω ≤ X 0 ω := by
            have h' := hkrest ⟨i.val, by omega⟩ (by simpa using hpos) hik
            simpa [pastVec] using h'
          have := lt_of_le_of_lt hile (lt_trans h0kX hk_xn)
          simpa [pastVec] using this
        · by_cases hik' : i.val = k
          · simpa [pastVec, hik'] using hk_xn
          · have hgt : k < i.val := by omega
            have hle : i.val - k < n - k := by omega
            let j : Fin (n - k + 1) := ⟨i.val - k, by omega⟩
            have hj : j.val < n - k := by simpa [j] using hle
            have h0 := hfut j hj
            have hsum : k + (i.val - k) = i.val := by omega
            have hleft : futureVec X k (n - k) ω j = X i.val ω - X k ω := by
              simp [futureVec, j, hsum]
            have hright : futureVec X k (n - k) ω (Fin.last (n - k)) = X n ω - X k ω := by
              simp [futureVec, hkadd]
            rw [hleft, hright] at h0
            have hxi : X i.val ω < X n ω := by linarith
            simpa [pastVec] using hxi

/-! ### Equation (b): the positivity law is `δ_0 + χ⁺ ∗ ρ` -/

/-- The time slices of `χ⁺` are finite. -/
private lemma isFiniteMeasure_strictAscSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    IsFiniteMeasure (strictAscSlice X P n) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  unfold strictAscSlice
  exact isFiniteMeasure_lawOn _ _

/-- The time slices of `ρ` are finite. -/
private lemma isFiniteMeasure_posSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    IsFiniteMeasure (posSlice X P n) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  cases n with
  | zero => unfold posSlice; simp only [↓reduceIte]; infer_instance
  | succ n => unfold posSlice; simp only [Nat.succ_ne_zero, ↓reduceIte]; exact isFiniteMeasure_lawOn _ _

/-- The law at time `n` of a path whose first strict ladder is at time `k < n` and whose last value
is a strict maximum is the convolution of the slices. -/
private lemma lawOn_strictAsc_inter_strictMax {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {k n : ℕ} (hkn : k < n) :
    lawOn P ((pastVec X k ⁻¹' strictAscSet k) ∩
        (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) (fun ω => X n ω) =
      strictAscSlice X P k ∗ posSlice X P (n - k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hconv := lawOn_conv (P := P) (PAST := pastVec X k) (FUT := futureVec X k (n - k))
    (hPAST := aemeasurable_pastVec hX k) (hFUT := aemeasurable_futureVec hX k (n - k))
    (hind := indepFun_pastVec_futureVec hX k (n - k))
    (SF := strictAscSet k) (measurableSet_strictAscSet k)
    (SG := strictMaxSet (n - k)) (measurableSet_strictMaxSet (n - k))
    (a := fun y : Fin (k + 1) → ℝ => y (Fin.last k))
    (ha := measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) (Fin.last k))
    (b := fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k)))
    (hb := measurable_pi_apply (X := fun _ : Fin (n - k + 1) => ℝ) (Fin.last (n - k)))
  have h1 : lawOn P (pastVec X k ⁻¹' strictAscSet k)
      ((fun y : Fin (k + 1) → ℝ => y (Fin.last k)) ∘ pastVec X k) = strictAscSlice X P k := by
    rw [lastCoord_comp_pastVec k, ← strictAscSlice_eq_lawOn_pastVec]
  have h2 : lawOn P (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))
      ((fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k))) ∘ futureVec X k (n - k)) =
      posSlice X P (n - k) := by
    rw [lastCoord_comp_futureVec k (n - k)]
    exact lawOn_futureStrictMax_eq_posSlice hX k (n - k)
  have h3 : (fun ω => (fun y : Fin (k + 1) → ℝ => y (Fin.last k)) (pastVec X k ω) +
      (fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k))) (futureVec X k (n - k) ω)) =
      fun ω => X n ω := by
    funext ω
    have hkadd : k + (n - k) = n := by omega
    simp [pastVec, futureVec, hkadd]
  rw [h1, h2] at hconv
  simpa [h3] using hconv.symm

/-- The positivity slice is the strict ascending slice plus the convolution terms of the first
strict ascending ladder time. -/
private lemma posSlice_eq_strictAsc_add_sum_Ioo {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) (hn : 0 < n) :
    posSlice X P n = strictAscSlice X P n +
      ∑ k ∈ Finset.Ioo 0 n, strictAscSlice X P k ∗ posSlice X P (n - k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ j, AEMeasurable (X j) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  rw [← lawOn_past_strictMax_eq_posSlice hX n]
  set E : Set Ω := pastVec X n ⁻¹' strictAscSet n with hE
  set F : Set Ω := ⋃ k ∈ Finset.Ioo 0 n,
    ((pastVec X k ⁻¹' strictAscSet k) ∩
      (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) with hF
  have hSF : NullMeasurableSet (pastVec X n ⁻¹' strictMaxSet n) P :=
    (aemeasurable_pastVec hX n).nullMeasurableSet_preimage (measurableSet_strictMaxSet n)
  have hE_null : NullMeasurableSet E P :=
    (aemeasurable_pastVec hX n).nullMeasurableSet_preimage (measurableSet_strictAscSet n)
  have hun : E ∪ F = pastVec X n ⁻¹' strictMaxSet n := by
    rw [hE, hF]
    exact (preimage_strictMax_eq_union hn).symm
  have hdisj : Disjoint E F := by
    refine Set.disjoint_left.2 fun ω hEω hFω => ?_
    rw [hE, Set.mem_preimage, pastVec_mem_strictAscSet_iff] at hEω
    rw [hF, Set.mem_iUnion₂] at hFω
    obtain ⟨k, hk, hkω⟩ := hFω
    rw [Set.mem_inter_iff, Set.mem_preimage, pastVec_mem_strictAscSet_iff] at hkω
    have hklt : k < n := (Finset.mem_Ioo.1 hk).2
    have hEq : ((n : ℕ) : ℕ∞) = ((k : ℕ) : ℕ∞) := hEω.symm.trans hkω.1
    exact absurd (WithTop.coe_injective hEq) (by omega)
  have hF_null : NullMeasurableSet F P := by
    have hEqdiff : F = (pastVec X n ⁻¹' strictMaxSet n) \ E := by
      ext ω
      constructor
      · intro hω
        exact ⟨hun ▸ Or.inr hω, fun hEω => Set.disjoint_left.1 hdisj hEω hω⟩
      · rintro ⟨hω, hnot⟩
        rcases (hun ▸ hω : ω ∈ E ∪ F) with hEω | hFω
        · exact absurd hEω hnot
        · exact hFω
    rw [hEqdiff]
    exact hSF.diff hE_null
  have hdisjF : ((Finset.Ioo 0 n : Finset ℕ) : Set ℕ).Pairwise (Function.onFun Disjoint fun k =>
      (pastVec X k ⁻¹' strictAscSet k) ∩
        (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) := by
    intro k hk l hl hkl
    refine Set.disjoint_left.2 fun ω hkω hlω => ?_
    rw [Set.mem_inter_iff, Set.mem_preimage, pastVec_mem_strictAscSet_iff] at hkω
    rw [Set.mem_inter_iff, Set.mem_preimage, pastVec_mem_strictAscSet_iff] at hlω
    have hEq : ((k : ℕ) : ℕ∞) = ((l : ℕ) : ℕ∞) := hkω.1.symm.trans hlω.1
    exact hkl (WithTop.coe_injective hEq)
  have hEk_null : ∀ k ∈ Finset.Ioo 0 n, NullMeasurableSet
      ((pastVec X k ⁻¹' strictAscSet k) ∩
        (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) P := fun k _ =>
    ((aemeasurable_pastVec hX k).nullMeasurableSet_preimage (measurableSet_strictAscSet k)).inter
      ((aemeasurable_futureVec hX k (n - k)).nullMeasurableSet_preimage
        (measurableSet_strictMaxSet (n - k)))
  rw [← hun, lawOn_union (hXm n) hF_null hdisj]
  rw [hE, ← strictAscSlice_eq_lawOn_pastVec]
  have hsum : lawOn P F (fun ω => X n ω) =
      ∑ k ∈ Finset.Ioo 0 n,
        lawOn P ((pastVec X k ⁻¹' strictAscSet k) ∩
          (futureVec X k (n - k) ⁻¹' strictMaxSet (n - k))) (fun ω => X n ω) := by
    rw [hF]
    exact lawOn_finset_biUnion (hXm n) hdisjF hEk_null
  rw [hsum]
  congr 1
  exact Finset.sum_congr rfl fun k hk =>
    lawOn_strictAsc_inter_strictMax hX (Finset.mem_Ioo.1 hk).2

/-- The time slice at `n` of the renewal equation for the positivity law. -/
private lemma posSlice_eq_delta_add_conv {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    posSlice X P n = deltaSlice n +
      ∑ k ∈ Finset.range (n + 1), strictAscSlice X P k ∗ posSlice X P (n - k) := by
  cases n with
  | zero =>
      have hsum : ∑ k ∈ Finset.range 1, strictAscSlice X P k ∗ posSlice X P (0 - k) = 0 := by
        rw [Finset.sum_range_one, strictAscSlice_zero]
        simp
      rw [hsum, add_zero]
      simp [posSlice, deltaSlice]
  | succ m =>
      rw [deltaSlice]
      simp only [Nat.succ_ne_zero, ite_false, zero_add]
      rw [posSlice_eq_strictAsc_add_sum_Ioo hX (m + 1) (by omega)]
      have hsum := sum_range_eq_add_Ioo (n := m + 1) (by omega)
        (fun k => strictAscSlice X P k ∗ posSlice X P (m + 1 - k))
      rw [hsum, strictAscSlice_zero, Measure.zero_conv, zero_add]
      have hfin : IsFiniteMeasure (strictAscSlice X P (m + 1)) :=
        isFiniteMeasure_strictAscSlice hX (m + 1)
      have hlast : strictAscSlice X P (m + 1) ∗ posSlice X P (m + 1 - (m + 1)) =
          strictAscSlice X P (m + 1) := by
        rw [Nat.sub_self, posSlice]
        simp
      rw [hlast]
      exact add_comm _ _

/-- The time slices of `ψ⁻` are finite. -/
private lemma isFiniteMeasure_weakDescSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    IsFiniteMeasure (weakDescSlice X P n) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  unfold weakDescSlice
  exact isFiniteMeasure_lawOn _ _

/-- The time slices of `χ⁻` are finite. -/
private lemma isFiniteMeasure_strictDescSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    IsFiniteMeasure (strictDescSlice X P n) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  unfold strictDescSlice
  exact isFiniteMeasure_lawOn _ _

/-- The step slice at `m + 1` is the convolution of the unit slice at `m` with the step law. -/
private lemma stepSlice_succ_eq_deltaSlice_conv {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (m : ℕ) :
    stepSlice X P (m + 1) = deltaSlice m ∗ P.map (X 1) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  cases m with
  | zero => simp [stepSlice, deltaSlice, Measure.dirac_zero_conv]
  | succ m => simp [stepSlice, deltaSlice]

/-- The range of a successor is the singleton at `0` together with the open interior. -/
private lemma range_succ_eq_insert_zero_Ioo (m : ℕ) :
    Finset.range (m + 1) = insert 0 (Finset.Ioo 0 (m + 1)) := by
  ext k
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
  omega

/-- The time slice identity underlying the first Wiener–Hopf factorization. -/
private lemma strictAscSlice_add_weakDescSlice_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    strictAscSlice X P n + weakDescSlice X P n =
      stepSlice X P n +
        ∑ k ∈ Finset.range (n + 1), strictAscSlice X P k ∗ weakDescSlice X P (n - k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hc : ∀ k, IsFiniteMeasure (strictAscSlice X P k) := isFiniteMeasure_strictAscSlice hX
  have ha : ∀ k, IsFiniteMeasure (weakDescSlice X P k) := isFiniteMeasure_weakDescSlice hX
  have hr : ∀ k, IsFiniteMeasure (posSlice X P k) := isFiniteMeasure_posSlice hX
  have hd : ∀ k, IsFiniteMeasure (deltaSlice k) := fun k => by
    unfold deltaSlice
    split_ifs <;> infer_instance
  cases n with
  | zero =>
      rw [Finset.sum_range_one]
      simp [strictAscSlice_zero, weakDescSlice_zero, stepSlice]
  | succ m =>
      refine (Measure.add_left_inj (posSlice X P (m + 1)) _ _).1 ?_
      have hL : (strictAscSlice X P (m + 1) + weakDescSlice X P (m + 1)) +
          posSlice X P (m + 1) =
          strictAscSlice X P (m + 1) + posSlice X P m ∗ P.map (X 1) := by
        have hA := posSlice_add_weakDescSlice_eq hX (m + 1) (by omega)
        rw [Nat.add_sub_cancel] at hA
        rw [add_assoc, add_comm (weakDescSlice X P (m + 1)) (posSlice X P (m + 1)), hA]
      have hB : posSlice X P (m + 1) =
          ∑ k ∈ Finset.range (m + 1 + 1),
            strictAscSlice X P k ∗ posSlice X P (m + 1 - k) := by
        simpa [deltaSlice] using posSlice_eq_delta_add_conv hX (m + 1)
      have hDr : (∑ k ∈ Finset.range (m + 1 + 1),
              strictAscSlice X P k ∗ weakDescSlice X P (m + 1 - k)) +
            posSlice X P (m + 1) =
          ∑ k ∈ Finset.range (m + 1 + 1),
            strictAscSlice X P k ∗
              (weakDescSlice X P (m + 1 - k) + posSlice X P (m + 1 - k)) := by
        rw [hB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Measure.conv_add]
      set f : ℕ → Measure ℝ := fun k =>
        strictAscSlice X P k ∗
          (weakDescSlice X P (m + 1 - k) + posSlice X P (m + 1 - k)) with hf
      have hsplit : (∑ k ∈ Finset.range (m + 1 + 1), f k) =
          f 0 + (∑ k ∈ Finset.Ioo 0 (m + 1), f k) + f (m + 1) :=
        sum_range_eq_add_Ioo (n := m + 1) (by omega) f
      have hf0 : f 0 = 0 := by
        simp [hf, strictAscSlice_zero, Measure.zero_conv]
      have hfm1 : f (m + 1) = strictAscSlice X P (m + 1) := by
        simp [hf, weakDescSlice_zero, posSlice]
      have hfk : ∀ k ∈ Finset.Ioo 0 (m + 1), f k =
          (strictAscSlice X P k ∗ posSlice X P (m - k)) ∗ P.map (X 1) := by
        intro k hk
        have hklt : k < m + 1 := (Finset.mem_Ioo.1 hk).2
        have hkpos : 0 < k := (Finset.mem_Ioo.1 hk).1
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hf]
        dsimp only
        rw [hsub, add_comm (weakDescSlice X P ((m - k) + 1)) (posSlice X P ((m - k) + 1)),
          posSlice_add_weakDescSlice_eq hX ((m - k) + 1) (by omega), Nat.add_sub_cancel,
          Measure.conv_assoc]
      have hsumIoo : (∑ k ∈ Finset.Ioo 0 (m + 1), f k) =
          (∑ k ∈ Finset.Ioo 0 (m + 1),
            strictAscSlice X P k ∗ posSlice X P (m - k)) ∗ P.map (X 1) := by
        rw [Finset.sum_congr rfl hfk]
        exact (measure_finset_sum_conv_left _ _ _).symm
      have hIoo_eq : (∑ k ∈ Finset.Ioo 0 (m + 1),
            strictAscSlice X P k ∗ posSlice X P (m - k)) + deltaSlice m =
          posSlice X P m := by
        have h := posSlice_eq_delta_add_conv hX m
        have hsplit2 : (∑ k ∈ Finset.range (m + 1),
              strictAscSlice X P k ∗ posSlice X P (m - k)) =
            ∑ k ∈ Finset.Ioo 0 (m + 1),
              strictAscSlice X P k ∗ posSlice X P (m - k) := by
          rw [range_succ_eq_insert_zero_Ioo m, Finset.sum_insert (by simp)]
          simp [strictAscSlice_zero]
        rw [h, hsplit2, add_comm]
      have hstep : stepSlice X P (m + 1) +
          (∑ k ∈ Finset.Ioo 0 (m + 1),
            strictAscSlice X P k ∗ posSlice X P (m - k)) ∗ P.map (X 1) =
          posSlice X P m ∗ P.map (X 1) := by
        rw [stepSlice_succ_eq_deltaSlice_conv hX m, ← Measure.add_conv,
          add_comm (deltaSlice m), hIoo_eq]
      have hDplus : (stepSlice X P (m + 1) +
            ∑ k ∈ Finset.range (m + 1 + 1),
              strictAscSlice X P k ∗ weakDescSlice X P (m + 1 - k)) +
            posSlice X P (m + 1) =
          posSlice X P m ∗ P.map (X 1) + strictAscSlice X P (m + 1) := by
        rw [add_assoc, hDr, hsplit, hf0, zero_add, hsumIoo, hfm1, ← add_assoc, hstep]
      have hR : (stepSlice X P (m + 1) +
            ∑ k ∈ Finset.range (m + 1 + 1),
              strictAscSlice X P k ∗ weakDescSlice X P (m + 1 - k)) +
            posSlice X P (m + 1) =
          strictAscSlice X P (m + 1) + posSlice X P m ∗ P.map (X 1) := by
        rw [hDplus, add_comm]
      exact hL.trans hR.symm

/-! ### Symmetry under reflecting the height -/

/-- Reflection of the height coordinate `(n, x) ↦ (n, -x)`, as an additive monoid homomorphism. -/
private def flipHeight : ℕ × ℝ →+ ℕ × ℝ where
  toFun p := (p.1, -p.2)
  map_zero' := by simp
  map_add' p q := by
    ext
    · simp
    · simp
      ring

/-- Reflection of the height coordinate is measurable. -/
private lemma measurable_flipHeight : Measurable flipHeight := by
  have h : (flipHeight : ℕ × ℝ → ℕ × ℝ) = Prod.map id (fun x : ℝ => -x) := by
    funext p
    rfl
  rw [h]
  exact measurable_id.prodMap measurable_neg

/-- The preimage of a rectangle under the height reflection. -/
private lemma flipHeight_preimage_prod (n : ℕ) (B : Set ℝ) :
    flipHeight ⁻¹' ({n} ×ˢ B : Set (ℕ × ℝ)) = {n} ×ˢ ((fun x : ℝ => -x) ⁻¹' B) := by
  ext p
  simp [flipHeight, Set.mem_prod, Set.mem_preimage]

/-- Reflecting the height turns an ascending ladder law into a descending ladder law of the opposite
walk. -/
private lemma map_flip_ladderLaw {r r' : ℝ → ℝ → Prop}
    (hr : ∀ a b : ℝ, r a b ↔ r' (-a) (-b))
    (hrmeas : MeasurableSet {p : ℝ × ℝ | r p.1 p.2})
    (hr'meas : MeasurableSet {p : ℝ × ℝ | r' p.1 p.2})
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {Y : ℕ → Ω → ℝ}
    (hY : IsRandomWalk Y P) :
    Measure.map flipHeight (ladderLaw r Y P) =
      ladderLaw r' (fun n ω => -Y n ω) P := by
  have hYm : ∀ n, AEMeasurable (Y n) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY
  have hnegY : IsRandomWalk (fun n ω => -Y n ω) P := isRandomWalk_neg hY
  have hnegYm : ∀ n, AEMeasurable ((fun n ω => -Y n ω) n) P :=
    Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hnegY
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hB' : MeasurableSet ((fun x : ℝ => -x) ⁻¹' B) := measurable_neg hB
  rw [Measure.map_apply measurable_flipHeight ((measurableSet_singleton n).prod hB),
    flipHeight_preimage_prod n B,
    ladderLaw_singleton_prod hrmeas hYm n hB',
    ladderLaw_singleton_prod hr'meas hnegYm n hB]
  congr 1
  ext ω
  have hT : ladderTime r (fun k => Y k ω) 1 =
      ladderTime r' (fun k => (-Y) k ω) 1 :=
    Kallenberg.Internal.RandomWalk.ladderTime_congr
      (r := r) (r' := r') (x := fun k => Y k ω) (x' := fun k => (-Y) k ω)
      (fun i j => hr _ _) 1
  simp [hT]

/-- Reflecting the height turns the strict ascending ladder law of `Y` into the strict descending
ladder law of `-Y`. -/
private lemma map_flip_strictAscLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : IsRandomWalk Y P) :
    Measure.map flipHeight (strictAscLaw Y P) =
      strictDescLaw (fun n ω => -Y n ω) P :=
  map_flip_ladderLaw (r := (· < ·)) (r' := (· > ·))
    (fun a b => by simp [neg_lt_neg_iff])
    measurableSet_lt' (measurableSet_lt measurable_snd measurable_fst) hY

/-- Reflecting the height turns the weak ascending ladder law of `Y` into the weak descending ladder
law of `-Y`. -/
private lemma map_flip_weakAscLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : IsRandomWalk Y P) :
    Measure.map flipHeight (weakAscLaw Y P) =
      weakDescLaw (fun n ω => -Y n ω) P :=
  map_flip_ladderLaw (r := (· ≤ ·)) (r' := (· ≥ ·))
    (fun a b => by simp [neg_le_neg_iff])
    measurableSet_le' (measurableSet_le (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst) hY

/-- Reflecting the height turns the weak descending ladder law of `Y` into the weak ascending ladder
law of `-Y`. -/
private lemma map_flip_weakDescLaw {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : IsRandomWalk Y P) :
    Measure.map flipHeight (weakDescLaw Y P) =
      weakAscLaw (fun n ω => -Y n ω) P :=
  map_flip_ladderLaw (r := (· ≥ ·)) (r' := (· ≤ ·))
    (fun a b => by simp [neg_le_neg_iff])
    (measurableSet_le (f := Prod.snd) (g := Prod.fst) measurable_snd measurable_fst)
    measurableSet_le' hY

/-- Reflecting the height preserves the time-one step law product. -/
private lemma map_flip_stepProd {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : IsRandomWalk Y P) :
    Measure.map flipHeight ((Measure.dirac (1 : ℕ)).prod (P.map (Y 1))) =
      (Measure.dirac (1 : ℕ)).prod (P.map (fun ω => -Y 1 ω)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hY
  have hY1 : AEMeasurable (Y 1) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hY 1
  have hY1neg : AEMeasurable (fun ω => -Y 1 ω) P := hY1.neg
  refine measure_eq_of_singleton_prod fun n B hB => ?_
  have hB' : MeasurableSet ((fun x : ℝ => -x) ⁻¹' B) := measurable_neg hB
  rw [Measure.map_apply measurable_flipHeight ((measurableSet_singleton n).prod hB),
    flipHeight_preimage_prod n B, Measure.prod_prod, Measure.prod_prod,
    Measure.map_apply_of_aemeasurable hY1 hB',
    Measure.map_apply_of_aemeasurable hY1neg hB]
  have hset : (Y 1) ⁻¹' ((fun x : ℝ => -x) ⁻¹' B) = (fun ω => -Y 1 ω) ⁻¹' B := by
    ext ω
    simp
  rw [hset]

/-- The law `χ⁰` of the opposite walk is the same. -/
private lemma firstZeroAfterPosLaw_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    firstZeroAfterPosLaw (fun n ω => -X n ω) P = firstZeroAfterPosLaw X P := by
  unfold firstZeroAfterPosLaw
  congr 1
  funext n
  congr 1
  change P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < -X k ω) ∧ -X n ω = 0} =
      P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0}
  by_cases hn : 0 < n
  · have h1 : P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < -X k ω) ∧ -X n ω = 0} =
        P {ω | (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
      congr 1
      ext ω
      simp only [Set.mem_ofPred_eq, neg_pos, neg_eq_zero, hn, true_and]
    have h2 : P {ω | 0 < n ∧ (∀ k, 0 < k → k < n → 0 < X k ω) ∧ X n ω = 0} =
        P {ω | (∀ k, 0 < k → k < n → X k ω < 0) ∧ X n ω = 0} := by
      rw [← firstZeroAfterPosLaw_singleton X P n, (firstZeroAfterPosLaw_singleton_eq hX hn).2]
    exact h1.trans h2.symm
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- Reflecting the height preserves `χ⁰` seen on `ℕ × {0}`. -/
private lemma map_flip_firstZeroProd {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} :
    Measure.map flipHeight ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))) =
      (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) := by
  have hflip : (flipHeight : ℕ × ℝ → ℕ × ℝ) = Prod.map id (fun x : ℝ => -x) := by
    funext p
    rfl
  rw [hflip, ← Measure.map_prod_map (firstZeroAfterPosLaw X P) (Measure.dirac (0 : ℝ))
    measurable_id measurable_neg]
  simp [Measure.map_id, Measure.map_dirac]

/-- The first identity of the Wiener–Hopf factorization, obtained from the slices. -/
private lemma wienerHopf_add_eq_asc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictAscLaw X P + weakDescLaw X P =
      (Measure.dirac (1 : ℕ)).prod (P.map (X 1)) + strictAscLaw X P ∗ weakDescLaw X P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  rw [strictAscLaw_eq_fromSlices hX, weakDescLaw_eq_fromSlices hX,
    stepProd_eq_fromSlices X P,
    @fromSlices_conv (strictAscSlice X P) (weakDescSlice X P)
      (isFiniteMeasure_strictAscSlice hX) (isFiniteMeasure_weakDescSlice hX),
    ← fromSlices_add, ← fromSlices_add]
  exact fromSlices_eq_of_slice_eq (strictAscSlice_add_weakDescSlice_eq hX)

/-- The second identity of the Wiener–Hopf factorization, by reflection of the height. -/
private lemma wienerHopf_add_eq_desc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakAscLaw X P + strictDescLaw X P =
      (Measure.dirac (1 : ℕ)).prod (P.map (X 1)) + weakAscLaw X P ∗ strictDescLaw X P := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hneg : IsRandomWalk (fun n ω => -X n ω) P := isRandomWalk_neg hX
  have h := wienerHopf_add_eq_asc hneg
  have hmap := congrArg (Measure.map flipHeight) h
  rw [Measure.map_add _ _ measurable_flipHeight,
      Measure.map_add _ _ measurable_flipHeight,
      Measure.map_conv_addMonoidHom flipHeight measurable_flipHeight] at hmap
  rw [map_flip_strictAscLaw hneg, map_flip_weakDescLaw hneg] at hmap
  have hneg2 : (fun n ω => - -X n ω) = X := by
    funext n ω
    simp
  rw [hneg2] at hmap
  rw [map_flip_stepProd hneg] at hmap
  have hmapX : P.map (fun ω => - -X 1 ω) = P.map (X 1) := by
    apply Measure.map_congr
    filter_upwards with ω
    simp
  rw [hmapX] at hmap
  rw [add_comm (weakAscLaw X P), Measure.conv_comm]
  exact hmap

/-- [kallenberg2021], Theorem 12.16 (i) (Wiener–Hopf factorization), without subtraction. For a real
random walk with step law `μ`, as measures on `ℕ × ℝ`, `χ⁺ + ψ⁻ = δ_1 ⊗ μ + χ⁺ ∗ ψ⁻` and
`ψ⁺ + χ⁻ = δ_1 ⊗ μ + ψ⁺ ∗ χ⁻`. -/
theorem wienerHopf_add_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    strictAscLaw X P + weakDescLaw X P =
        (Measure.dirac 1).prod (P.map (X 1)) + strictAscLaw X P ∗ weakDescLaw X P ∧
      weakAscLaw X P + strictDescLaw X P =
        (Measure.dirac 1).prod (P.map (X 1)) + weakAscLaw X P ∗ strictDescLaw X P :=
  ⟨wienerHopf_add_eq_asc hX, wienerHopf_add_eq_desc hX⟩

/-! ### The weak–strict factorization -/

/-- The law `χ⁰` has no mass at time `0`. -/
private lemma firstZeroAfterPosLaw_singleton_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) : firstZeroAfterPosLaw X P {0} = 0 := by
  rw [firstZeroAfterPosLaw_singleton]
  have hempty : {ω | 0 < 0 ∧ (∀ k, 0 < k → k < 0 → 0 < X k ω) ∧ X 0 ω = 0} = ∅ := by
    ext ω
    simp
  rw [hempty, measure_empty]

/-- The weak ascending slice at time `0` vanishes. -/
private lemma weakAscSlice_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    weakAscSlice X P 0 = 0 := by
  have hE : {ω | weakAscTime X 1 ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : ladderTime (· ≤ ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by
      simpa [weakAscTime] using h
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· ≤ ·) (fun k => X k ω) 0] at h'
    omega
  unfold weakAscSlice
  rw [hE]
  simp [lawOn]

/-- On an event where a function vanishes, its law is the unit mass at `0` scaled by the event's
probability. -/
private lemma lawOn_eq_zero_of_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hzero : ∀ ω, ω ∈ E → Y ω = 0) :
    lawOn P E Y = P E • Measure.dirac (0 : ℝ) := by
  ext B hB
  rw [lawOn_apply hY hB, Measure.smul_apply, Measure.dirac_apply' (0 : ℝ) hB, smul_eq_mul]
  by_cases h0 : (0 : ℝ) ∈ B
  · have hpre : E ∩ Y ⁻¹' B = E := by
      ext ω
      constructor
      · intro h
        exact h.1
      · intro hω
        exact ⟨hω, by rw [Set.mem_preimage, hzero ω hω]; exact h0⟩
    rw [hpre, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
  · have hpre : E ∩ Y ⁻¹' B = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro hω hmem
      exact h0 (by rwa [hzero ω hω] at hmem)
    rw [hpre, measure_empty, Set.indicator_of_notMem h0, mul_zero]

/-- Restricting `lawOn` to a set of heights amounts to intersecting the event with the preimage. -/
private lemma lawOn_restrict_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : Set Ω}
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) {C : Set ℝ} (hC : MeasurableSet C) :
    (lawOn P E Y).restrict C = lawOn P (E ∩ Y ⁻¹' C) Y := by
  ext B hB
  rw [Measure.restrict_apply hB, lawOn_apply hY (hB.inter hC), lawOn_apply hY hB]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  tauto

/-- The law of `weakAscSlice` at height `0` is `χ⁰`. -/
private lemma lawOn_weakAscSet_zero_eq_firstZeroSlice {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (k : ℕ) :
    lawOn P (pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) (fun ω => X k ω) =
      firstZeroSlice X P k := by
  have hXk : AEMeasurable (X k) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX k
  by_cases hk : 0 < k
  · have hzero : ∀ ω ∈ (pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}), X k ω = 0 :=
      fun ω hω => hω.2
    rw [lawOn_eq_zero_of_eq_zero hXk hzero]
    simp only [firstZeroSlice]
    congr 1
    have hset : (pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) =
        {ω | weakAscTime X 1 ω = (k : ℕ∞) ∧ X k ω = 0} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      rw [pastVec_mem_weakAscSet_iff]
    rw [hset, (firstZeroAfterPosLaw_singleton_eq hX hk).2]
    have hm := measure_congr (weakAsc_event_eq_zero hX k)
    rw [show {ω | 0 < k ∧ (∀ j, 0 < j → j < k → X j ω < 0) ∧ X k ω = 0} =
        {ω | (∀ j, 0 < j → j < k → X j ω < 0) ∧ X k ω = 0} from by
          ext ω; simp [hk]] at hm
    exact hm
  · have hk0 : k = 0 := by omega
    subst hk0
    have hempty : pastVec X 0 ⁻¹' weakAscSet 0 ∩ {ω | X 0 ω = 0} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro h
      have h' := h.1
      rw [mem_weakAscSet] at h'
      omega
    rw [hempty]
    simp [lawOn, firstZeroSlice, firstZeroAfterPosLaw_singleton_zero]

/-- Splitting `ψ⁺` into its strictly positive part and `χ⁰`. -/
private lemma weakAscSlice_eq_restrict_add_firstZero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    weakAscSlice X P n =
      (weakAscSlice X P n).restrict {x : ℝ | 0 < x} + firstZeroSlice X P n := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ k, AEMeasurable (X k) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  cases n with
  | zero =>
      have hfz0 : firstZeroSlice X P 0 = 0 := by
        simp [firstZeroSlice, firstZeroAfterPosLaw_singleton_zero]
      simp [weakAscSlice_zero, hfz0]
  | succ m =>
      set n := m + 1 with hn_def
      have hn : 0 < n := by omega
      have hE_null : NullMeasurableSet {ω | weakAscTime X 1 ω = (n : ℕ∞)} P :=
        nullMeasurableSet_ladderTime_eq_of_isRandomWalk hX measurableSet_le' 1 n
      have hA_null : NullMeasurableSet
          ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | 0 < X n ω}) P :=
        hE_null.inter (hXm n |>.nullMeasurableSet_preimage measurableSet_Ioi)
      have hB_null : NullMeasurableSet
          ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}) P :=
        hE_null.inter (hXm n |>.nullMeasurableSet_preimage (measurableSet_singleton 0))
      have hdisj : Disjoint ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | 0 < X n ω})
          ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}) := by
        refine Set.disjoint_left.2 fun ω hA hB => ?_
        have hlt : 0 < X n ω := hA.2
        rw [hB.2] at hlt
        exact lt_irrefl 0 hlt
      have hev : {ω | weakAscTime X 1 ω = (n : ℕ∞)} =ᵐ[P]
          ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | 0 < X n ω}) ∪
            ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}) := by
        filter_upwards [hX.zero_ae] with ω h0
        apply propext
        constructor
        · intro hEω
          have hmem : pastVec X n ω ∈ weakAscSet n := by
            rw [pastVec_mem_weakAscSet_iff]; exact hEω
          rw [mem_weakAscSet] at hmem
          have hle : 0 ≤ X n ω := by simpa [pastVec, Fin.last, h0] using hmem.2.1
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hEω, hlt⟩
          · exact Or.inr ⟨hEω, heq.symm⟩
        · rintro (⟨hEω, -⟩ | ⟨hEω, -⟩) <;> exact hEω
      have hweak : weakAscSlice X P n = lawOn P {ω | weakAscTime X 1 ω = (n : ℕ∞)}
          (fun ω => X n ω) := rfl
      rw [hweak]
      conv_lhs => rw [lawOn_congr hev, lawOn_union (hXm n) hB_null hdisj]
      congr 1
      · change lawOn P ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | 0 < X n ω}) (fun ω => X n ω) =
          (lawOn P {ω | weakAscTime X 1 ω = (n : ℕ∞)} (fun ω => X n ω)).restrict (Set.Ioi (0 : ℝ))
        rw [lawOn_restrict_eq (hXm n) measurableSet_Ioi]
        rfl
      · change lawOn P ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}) (fun ω => X n ω) =
          firstZeroSlice X P n
        have hzero : ∀ ω ∈ ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}), X n ω = 0 :=
          fun ω hω => hω.2
        rw [lawOn_eq_zero_of_eq_zero (hXm n) hzero]
        simp only [firstZeroSlice]
        congr 1
        have hset : ({ω | weakAscTime X 1 ω = (n : ℕ∞)} ∩ {ω | X n ω = 0}) =
            {ω | weakAscTime X 1 ω = (n : ℕ∞) ∧ X n ω = 0} := rfl
        rw [hset, (firstZeroAfterPosLaw_singleton_eq hX hn).2]
        have hm := measure_congr (weakAsc_event_eq_zero hX n)
        rw [show {ω | 0 < n ∧ (∀ j, 0 < j → j < n → X j ω < 0) ∧ X n ω = 0} =
            {ω | (∀ j, 0 < j → j < n → X j ω < 0) ∧ X n ω = 0} from by
              ext ω; simp [hn]] at hm
        exact hm

/-- The strict ascending event splits at the first weak ascending time with a zero. -/
private lemma strictAsc_eq_union_weakIntersect {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {n : ℕ} (hn : 0 < n) :
    pastVec X n ⁻¹' strictAscSet n =ᵐ[P]
      (pastVec X n ⁻¹' (strictAscSet n ∩ weakAscSet n)) ∪
        ⋃ k ∈ Finset.Ioo 0 n,
          ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
            (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) := by
  filter_upwards [hX.zero_ae] with ω h0
  apply propext
  constructor
  · intro hL
    rw [Set.mem_preimage, mem_strictAscSet] at hL
    rcases hL with ⟨_, h0n, hrest⟩
    have h0n' : X 0 ω < X n ω := by simpa [pastVec] using h0n
    have hrest' : ∀ i, 0 < i → i < n → X i ω ≤ X 0 ω := fun i hi1 hi2 =>
      (by simpa [pastVec] using hrest ⟨i, by omega⟩ (by simpa using hi1) hi2)
    let Q : ℕ → Prop := fun k => 0 < k ∧ X 0 ω ≤ X k ω
    have hex : ∃ k, Q k := ⟨n, hn, le_of_lt h0n'⟩
    let k := Nat.find hex
    have hk_spec : Q k := Nat.find_spec hex
    have hk_min : ∀ j < k, ¬ Q j := fun j hj => Nat.find_min hex hj
    have hk_le : k ≤ n := Nat.find_min' hex ⟨hn, le_of_lt h0n'⟩
    have hk_pos : 0 < k := hk_spec.1
    have hk_le' : X 0 ω ≤ X k ω := hk_spec.2
    have hk_rest : ∀ i, 0 < i → i < k → X i ω < X 0 ω := by
      intro i hi1 hi2
      exact lt_of_not_ge fun hle => hk_min i hi2 ⟨hi1, hle⟩
    by_cases hkeq : k = n
    · left
      rw [Set.mem_preimage, Set.mem_inter_iff, mem_strictAscSet, mem_weakAscSet]
      refine ⟨⟨hn, ?_, fun i hi1 hi2 => ?_⟩, ⟨hn, ?_, fun i hi1 hi2 => ?_⟩⟩
      · simpa [pastVec] using h0n'
      · simpa [pastVec] using hrest' i.val hi1 hi2
      · simpa [pastVec, Fin.last, hkeq] using hk_le'
      · have hlt := hk_rest i.val hi1 (by omega)
        simpa [pastVec] using hlt
    · right
      have hk_lt : k < n := lt_of_le_of_ne hk_le hkeq
      have hk0 : X k ω = 0 := by
        have h1 : X k ω ≤ 0 := by
          have h := hrest' k hk_pos hk_lt
          rwa [h0] at h
        have h2 : 0 ≤ X k ω := by
          have h := hk_le'
          rwa [h0] at h
        exact le_antisymm h1 h2
      rw [Set.mem_iUnion₂]
      refine ⟨k, Finset.mem_Ioo.2 ⟨hk_pos, hk_lt⟩, ?_⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Set.mem_preimage, mem_weakAscSet]
        refine ⟨hk_pos, ?_, fun i hi1 hi2 => ?_⟩
        · simpa [pastVec] using hk_le'
        · simpa [pastVec] using hk_rest i.val hi1 hi2
      · exact hk0
      · rw [Set.mem_preimage, mem_strictAscSet]
        refine ⟨by omega, ?_, fun j hj1 hj2 => ?_⟩
        · have hleft : futureVec X k (n - k) ω 0 = 0 := by simp [futureVec]
          have hright : futureVec X k (n - k) ω (Fin.last (n - k)) = X n ω - X k ω := by
            simp [futureVec, Nat.add_sub_cancel' hk_le]
          rw [hleft, hright, hk0, sub_zero]
          have : 0 < X n ω := by rwa [h0] at h0n'
          exact this
        · have hleft : futureVec X k (n - k) ω 0 = 0 := by simp [futureVec]
          have hval : futureVec X k (n - k) ω j = X (k + j.val) ω - X k ω := by
            simp [futureVec]
          rw [hleft, hval, hk0, sub_zero]
          have hle := hrest' (k + j.val) (by omega) (by omega)
          rwa [h0] at hle
  · rintro (hL | hR)
    · rw [Set.mem_preimage, Set.mem_inter_iff] at hL
      exact hL.1
    · rw [Set.mem_iUnion₂] at hR
      obtain ⟨k, hk, hω⟩ := hR
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        mem_weakAscSet, mem_strictAscSet] at hω
      rcases hω with ⟨⟨hweak, hk0⟩, hfut⟩
      rcases hweak with ⟨hkpos, hk_le0, hk_rest⟩
      rcases hfut with ⟨hnkpos, hfut_lt, hfut_rest⟩
      have hklt : k < n := (Finset.mem_Ioo.1 hk).2
      rw [Set.mem_preimage, mem_strictAscSet]
      refine ⟨hn, ?_, fun i hi1 hi2 => ?_⟩
      · have hk0' : X k ω = 0 := hk0
        have hleft : futureVec X k (n - k) ω 0 = 0 := by simp [futureVec]
        have hright : futureVec X k (n - k) ω (Fin.last (n - k)) = X n ω - X k ω := by
          simp [futureVec, Nat.add_sub_cancel' (le_of_lt hklt)]
        rw [hleft, hright, hk0', sub_zero] at hfut_lt
        simpa [pastVec, Fin.last, h0] using hfut_lt
      · by_cases hik : i.val < k
        · exact le_of_lt (by simpa [pastVec] using hk_rest ⟨i.val, by omega⟩ hi1 hik)
        · by_cases hik' : i.val = k
          · have hk0' : X k ω = 0 := hk0
            have : X i.val ω = X 0 ω := by rw [hik', hk0', h0]
            simpa [pastVec] using this.le
          · have hgt : k < i.val := by omega
            let j : Fin (n - k + 1) := ⟨i.val - k, by omega⟩
            have hjpos : 0 < j.val := by simp [j]; omega
            have hj : j.val < n - k := by simp [j]; omega
            have hrest := hfut_rest j hjpos hj
            have hleft : futureVec X k (n - k) ω 0 = 0 := by simp [futureVec]
            have hval : futureVec X k (n - k) ω j = X i.val ω - X k ω := by
              have hsum : k + (i.val - k) = i.val := by omega
              simp [futureVec, j, hsum]
            rw [hleft, hval] at hrest
            have hk0' : X k ω = 0 := hk0
            rw [hk0', sub_zero] at hrest
            simpa [pastVec, h0] using hrest

/-- The strict ascending slice restricted to positive heights is the weak ascending slice restricted
to positive heights. -/
private lemma lawOn_strictAsc_inter_weakAsc_eq_restrict {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    lawOn P (pastVec X n ⁻¹' (strictAscSet n ∩ weakAscSet n)) (fun ω => X n ω) =
      (weakAscSlice X P n).restrict {x : ℝ | 0 < x} := by
  have hXm : AEMeasurable (X n) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  rw [weakAscSlice_eq_lawOn_pastVec n]
  change lawOn P (pastVec X n ⁻¹' (strictAscSet n ∩ weakAscSet n)) (fun ω => X n ω) =
    (lawOn P (pastVec X n ⁻¹' weakAscSet n) (fun ω => X n ω)).restrict (Set.Ioi (0 : ℝ))
  rw [lawOn_restrict_eq hXm measurableSet_Ioi]
  refine lawOn_congr ?_ (fun ω => X n ω)
  filter_upwards [hX.zero_ae] with ω h0
  apply propext
  constructor
  · intro h
    simp only [Set.mem_preimage, Set.mem_inter_iff] at h ⊢
    refine ⟨h.2, ?_⟩
    have hS := h.1
    rw [mem_strictAscSet] at hS
    simpa [pastVec, Fin.last, h0] using hS.2.1
  · intro h
    simp only [Set.mem_preimage, Set.mem_inter_iff] at h ⊢
    refine ⟨?_, h.1⟩
    rw [mem_strictAscSet]
    have hW := h.1
    rw [mem_weakAscSet] at hW
    refine ⟨hW.1, ?_, fun i hi1 hi2 => ?_⟩
    · simpa [pastVec, Fin.last, h0] using h.2
    · exact le_of_lt (by simpa [pastVec] using hW.2.2 i hi1 hi2)

/-- The interior contribution to the strict ascending slice is a convolution of the first zero law
and the strict ascending slice. -/
private lemma lawOn_strictAsc_inter_future_eq_conv {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) {k n : ℕ} (hkn : k < n) :
    lawOn P ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
        (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) (fun ω => X n ω) =
      firstZeroSlice X P k ∗ strictAscSlice X P (n - k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  let SF : Set (Fin (k + 1) → ℝ) :=
    weakAscSet k ∩ {y : Fin (k + 1) → ℝ | y (Fin.last k) = 0}
  have hmeasSF : MeasurableSet SF :=
    (measurableSet_weakAscSet k).inter
      ((measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) (Fin.last k))
        (measurableSet_singleton 0))
  have hSFpre : pastVec X k ⁻¹' SF = pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0} := by
    ext ω
    simp [SF, Set.mem_preimage, pastVec]
  have hconv := lawOn_conv (P := P) (PAST := pastVec X k) (FUT := futureVec X k (n - k))
    (hPAST := aemeasurable_pastVec hX k) (hFUT := aemeasurable_futureVec hX k (n - k))
    (hind := indepFun_pastVec_futureVec hX k (n - k))
    (SF := SF) hmeasSF
    (SG := strictAscSet (n - k)) (measurableSet_strictAscSet (n - k))
    (a := fun y : Fin (k + 1) → ℝ => y (Fin.last k))
    (ha := measurable_pi_apply (X := fun _ : Fin (k + 1) => ℝ) (Fin.last k))
    (b := fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k)))
    (hb := measurable_pi_apply (X := fun _ : Fin (n - k + 1) => ℝ) (Fin.last (n - k)))
  have h1 : lawOn P (pastVec X k ⁻¹' SF)
      ((fun y : Fin (k + 1) → ℝ => y (Fin.last k)) ∘ pastVec X k) = firstZeroSlice X P k := by
    rw [lastCoord_comp_pastVec k, hSFpre]
    exact lawOn_weakAscSet_zero_eq_firstZeroSlice hX k
  have h2 : lawOn P (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))
      ((fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k))) ∘ futureVec X k (n - k)) =
      strictAscSlice X P (n - k) := by
    rw [lastCoord_comp_futureVec k (n - k)]
    exact lawOn_futureStrictAsc_eq_strictAscSlice hX k (n - k)
  have h3 : (fun ω => (fun y : Fin (k + 1) → ℝ => y (Fin.last k)) (pastVec X k ω) +
      (fun z : Fin (n - k + 1) → ℝ => z (Fin.last (n - k))) (futureVec X k (n - k) ω)) =
      fun ω => X n ω := by
    funext ω
    have hkadd : k + (n - k) = n := by omega
    simp [pastVec, futureVec, hkadd]
  rw [h1, h2, hSFpre, h3] at hconv
  exact hconv.symm

/-- The strict ascending slice decomposes into the restriction to positive heights and a convolution
with `χ⁰`. -/
private lemma strictAscSlice_eq_weakAscSlice_restrict_add_sum {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    strictAscSlice X P n = (weakAscSlice X P n).restrict {x : ℝ | 0 < x} +
      ∑ k ∈ Finset.Ioo 0 n, firstZeroSlice X P k ∗ strictAscSlice X P (n - k) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hXm : ∀ k, AEMeasurable (X k) P := Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX
  cases n with
  | zero =>
      rw [strictAscSlice_zero, weakAscSlice_zero]
      simp
  | succ m =>
      set n := m + 1 with hn_def
      have hn : 0 < n := by omega
      let A : Set Ω := pastVec X n ⁻¹' (strictAscSet n ∩ weakAscSet n)
      let B : Set Ω := ⋃ k ∈ Finset.Ioo 0 n,
        ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
          (futureVec X k (n - k) ⁻¹' strictAscSet (n - k)))
      have hA_null : NullMeasurableSet A P :=
        (aemeasurable_pastVec hX n).nullMeasurableSet_preimage
          ((measurableSet_strictAscSet n).inter (measurableSet_weakAscSet n))
      have hE_null : NullMeasurableSet (pastVec X n ⁻¹' strictAscSet n) P :=
        (aemeasurable_pastVec hX n).nullMeasurableSet_preimage (measurableSet_strictAscSet n)
      have hev : pastVec X n ⁻¹' strictAscSet n =ᵐ[P] A ∪ B :=
        strictAsc_eq_union_weakIntersect hX hn
      have hAB_null : NullMeasurableSet (A ∪ B) P := hE_null.congr hev
      have hdisjAB : Disjoint A B := by
        refine Set.disjoint_left.2 fun ω hAω hBω => ?_
        have hA' := hAω
        simp only [A, Set.mem_preimage, Set.mem_inter_iff] at hA'
        rw [pastVec_mem_weakAscSet_iff] at hA'
        have hB'unf : ω ∈ B ↔ ∃ k ∈ Finset.Ioo 0 n,
            ω ∈ ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
              (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) := by
          simp only [B, Set.mem_iUnion, exists_prop]
        rw [hB'unf] at hBω
        obtain ⟨k, hk, hkω⟩ := hBω
        simp only [Set.mem_inter_iff, Set.mem_preimage] at hkω
        rw [pastVec_mem_weakAscSet_iff] at hkω
        have hk_time : weakAscTime X 1 ω = (k : ℕ∞) := hkω.1.1
        have hEq : ((n : ℕ) : ℕ∞) = ((k : ℕ) : ℕ∞) := hA'.2.symm.trans hk_time
        have hkn : n = k := WithTop.coe_injective hEq
        have hklt : k < n := (Finset.mem_Ioo.1 hk).2
        omega
      have hB_null : NullMeasurableSet B P := by
        have hEq : B = (A ∪ B) \ A := by
          ext ω
          constructor
          · intro hω
            exact ⟨Or.inr hω, fun hAω => Set.disjoint_left.1 hdisjAB hAω hω⟩
          · rintro ⟨hOr | hOr, hnot⟩
            · exact absurd hOr hnot
            · exact hOr
        rw [hEq]
        exact hAB_null.diff hA_null
      have hdisjB : ((Finset.Ioo 0 n : Finset ℕ) : Set ℕ).Pairwise (Function.onFun Disjoint fun k =>
          ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
            (futureVec X k (n - k) ⁻¹' strictAscSet (n - k)))) := by
        intro k hk l hl hkl
        refine Set.disjoint_left.2 fun ω hkω hlω => ?_
        simp only [Set.mem_inter_iff, Set.mem_preimage] at hkω hlω
        rw [pastVec_mem_weakAscSet_iff] at hkω hlω
        have hEq : ((k : ℕ) : ℕ∞) = ((l : ℕ) : ℕ∞) := hkω.1.1.symm.trans hlω.1.1
        exact hkl (WithTop.coe_injective hEq)
      have hBk_null : ∀ k ∈ Finset.Ioo 0 n, NullMeasurableSet
          ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
            (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) P := fun k _ =>
        (((aemeasurable_pastVec hX k).nullMeasurableSet_preimage (measurableSet_weakAscSet k)).inter
          ((hXm k).nullMeasurableSet_preimage (measurableSet_singleton 0))).inter
          ((aemeasurable_futureVec hX k (n - k)).nullMeasurableSet_preimage
            (measurableSet_strictAscSet (n - k)))
      calc
        strictAscSlice X P n
            = lawOn P (pastVec X n ⁻¹' strictAscSet n) (fun ω => X n ω) :=
              strictAscSlice_eq_lawOn_pastVec n
        _ = lawOn P (A ∪ B) (fun ω => X n ω) := lawOn_congr hev (fun ω => X n ω)
        _ = lawOn P A (fun ω => X n ω) + lawOn P B (fun ω => X n ω) :=
              lawOn_union (hXm n) hB_null hdisjAB
        _ = lawOn P A (fun ω => X n ω) +
              ∑ k ∈ Finset.Ioo 0 n, firstZeroSlice X P k ∗ strictAscSlice X P (n - k) := by
              congr 1
              have hB_eq : lawOn P B (fun ω => X n ω) =
                  ∑ k ∈ Finset.Ioo 0 n,
                    lawOn P ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
                      (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) (fun ω => X n ω) := by
                have hB_def : B = ⋃ k ∈ Finset.Ioo 0 n,
                    ((pastVec X k ⁻¹' weakAscSet k ∩ {ω | X k ω = 0}) ∩
                      (futureVec X k (n - k) ⁻¹' strictAscSet (n - k))) := rfl
                rw [hB_def]
                exact lawOn_finset_biUnion (hXm n) hdisjB hBk_null
              rw [hB_eq]
              exact Finset.sum_congr rfl fun k hk =>
                lawOn_strictAsc_inter_future_eq_conv hX (Finset.mem_Ioo.1 hk).2
        _ = (weakAscSlice X P n).restrict {x : ℝ | 0 < x} +
              ∑ k ∈ Finset.Ioo 0 n, firstZeroSlice X P k ∗ strictAscSlice X P (n - k) := by
              rw [lawOn_strictAsc_inter_weakAsc_eq_restrict hX n]

/-- The time slices of `χ⁰` seen at height `0` are finite. -/
private lemma isFiniteMeasure_firstZeroSlice {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    IsFiniteMeasure (firstZeroSlice X P n) := by
  have hfin : IsFiniteMeasure (firstZeroAfterPosLaw X P) := isFiniteMeasure_firstZeroAfterPosLaw hX
  refine ⟨?_⟩
  simp only [firstZeroSlice, Measure.smul_apply, Measure.dirac_apply' (0 : ℝ) MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply]
  rw [smul_eq_mul, mul_one]
  exact measure_lt_top (firstZeroAfterPosLaw X P) {n}

/-- The convolution of `χ⁺` with `χ⁰` at time `n`, written in the order adapted to the strict ladder
time. -/
private lemma sum_range_strictAsc_conv_firstZero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), strictAscSlice X P k ∗ firstZeroSlice X P (n - k)) =
      ∑ k ∈ Finset.Ioo 0 n, firstZeroSlice X P k ∗ strictAscSlice X P (n - k) := by
  have hc : ∀ k, IsFiniteMeasure (strictAscSlice X P k) := isFiniteMeasure_strictAscSlice hX
  have hfz : ∀ k, IsFiniteMeasure (firstZeroSlice X P k) := isFiniteMeasure_firstZeroSlice hX
  cases n with
  | zero =>
      rw [Finset.sum_range_one, strictAscSlice_zero, Measure.zero_conv]
      simp
  | succ m =>
      have hsum := sum_range_eq_add_Ioo (n := m + 1) (by omega)
        (fun k => strictAscSlice X P k ∗ firstZeroSlice X P (m + 1 - k))
      rw [hsum]
      have h0 : strictAscSlice X P 0 ∗ firstZeroSlice X P (m + 1 - 0) = 0 := by
        rw [strictAscSlice_zero, Measure.zero_conv]
      have hlast : strictAscSlice X P (m + 1) ∗ firstZeroSlice X P (m + 1 - (m + 1)) = 0 := by
        have hf0 : firstZeroSlice X P 0 = 0 := by
          simp [firstZeroSlice, firstZeroAfterPosLaw_singleton_zero]
        rw [Nat.sub_self, hf0, Measure.conv_zero]
      rw [h0, zero_add, hlast, add_zero]
      refine Finset.sum_nbij (fun k => m + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Ioo] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_coe, Finset.mem_Ioo] at hk₁ hk₂
        dsimp only at h
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ioo] at hj
        refine ⟨m + 1 - j, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ioo]; omega
        · dsimp only; omega
      · intro k hk
        simp only [Finset.mem_Ioo] at hk
        have hsub : m + 1 - (m + 1 - k) = k := by omega
        rw [hsub, Measure.conv_comm]

/-- The ascending weak–strict factorization. -/
private lemma wienerHopf_weak_strict_add_eq_asc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakAscLaw X P + strictAscLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) =
      strictAscLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hfz : IsFiniteMeasure (firstZeroAfterPosLaw X P) := isFiniteMeasure_firstZeroAfterPosLaw hX
  rw [weakAscLaw_eq_fromSlices hX, strictAscLaw_eq_fromSlices hX,
    firstZeroProd_eq_fromSlices X P,
    @fromSlices_conv (strictAscSlice X P) (firstZeroSlice X P)
      (isFiniteMeasure_strictAscSlice hX) (isFiniteMeasure_firstZeroSlice hX),
    ← fromSlices_add, ← fromSlices_add]
  refine fromSlices_eq_of_slice_eq fun n => ?_
  rw [show (∑ k ∈ Finset.range (n + 1), strictAscSlice X P k ∗ firstZeroSlice X P (n - k)) =
      ∑ k ∈ Finset.Ioo 0 n, firstZeroSlice X P k ∗ strictAscSlice X P (n - k) from
    sum_range_strictAsc_conv_firstZero hX n]
  rw [weakAscSlice_eq_restrict_add_firstZero hX n,
    strictAscSlice_eq_weakAscSlice_restrict_add_sum hX n]
  ac_rfl

/-- The descending weak–strict factorization, by reflection of the height. -/
private lemma wienerHopf_weak_strict_add_eq_desc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakDescLaw X P + strictDescLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) =
      strictDescLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hfz : IsFiniteMeasure (firstZeroAfterPosLaw (fun n ω => -X n ω) P) :=
    isFiniteMeasure_firstZeroAfterPosLaw (isRandomWalk_neg hX)
  have hneg : IsRandomWalk (fun n ω => -X n ω) P := isRandomWalk_neg hX
  have h := wienerHopf_weak_strict_add_eq_asc hneg
  have hmap := congrArg (Measure.map flipHeight) h
  rw [Measure.map_add _ _ measurable_flipHeight,
      Measure.map_add _ _ measurable_flipHeight,
      Measure.map_conv_addMonoidHom flipHeight measurable_flipHeight] at hmap
  rw [map_flip_weakAscLaw hneg, map_flip_strictAscLaw hneg] at hmap
  have hneg2 : (fun n ω => - -X n ω) = X := by
    funext n ω
    simp
  rw [hneg2] at hmap
  have hfz_eq : firstZeroAfterPosLaw (fun n ω => -X n ω) P = firstZeroAfterPosLaw X P := firstZeroAfterPosLaw_neg hX
  rw [hfz_eq, map_flip_firstZeroProd] at hmap
  exact hmap

/-- [kallenberg2021], Theorem 12.16 (ii), without subtraction. As measures on `ℕ × ℝ`,
`ψ^± + χ^± ∗ χ⁰ = χ^± + χ⁰`. -/
theorem wienerHopf_weak_strict_add_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) :
    weakAscLaw X P + strictAscLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) =
        strictAscLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) ∧
      weakDescLaw X P + strictDescLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) =
        strictDescLaw X P + (firstZeroAfterPosLaw X P).prod (Measure.dirac 0) :=
  ⟨wienerHopf_weak_strict_add_eq_asc hX, wienerHopf_weak_strict_add_eq_desc hX⟩

/-- The strict descending slice at time `0` vanishes. -/
private lemma strictDescSlice_zero {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    strictDescSlice X P 0 = 0 := by
  have hE : {ω | strictDescTime X 1 ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : ladderTime (· > ·) (fun k => X k ω) 1 = ((0 : ℕ) : ℕ∞) := by
      simpa [strictDescTime] using h
    rw [Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff (· > ·) (fun k => X k ω) 0] at h'
    omega
  unfold strictDescSlice
  rw [hE]
  simp [lawOn]

/-- The mass of a set under a convolution with `χ⁰` at a fixed height slice. -/
private lemma conv_firstZeroSlice_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (P : Measure Ω) (ν : Measure ℝ) [SFinite ν]
    (j : ℕ) [SFinite (firstZeroSlice X P j)] {B : Set ℝ} (_hB : MeasurableSet B) :
    (ν ∗ firstZeroSlice X P j) B = firstZeroAfterPosLaw X P {j} * ν B := by
  rw [Measure.conv_comm, firstZeroSlice, Measure.conv_smul_left, Measure.dirac_zero_conv,
    Measure.smul_apply]
  simp [smul_eq_mul]

/-- The mass of `{n} ×ˢ B` under the convolution of a `fromSlices` measure with `χ⁰`. -/
private lemma fromSlices_conv_firstZeroProd_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (ν : ℕ → Measure ℝ) [∀ k, IsFiniteMeasure (ν k)]
    [∀ k, IsFiniteMeasure (firstZeroSlice X P k)] (hν0 : ν 0 = 0) (n : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (fromSlices ν ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))) ({n} ×ˢ B) =
      ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * (fromSlices ν) ({n - k} ×ˢ B) := by
  rw [firstZeroProd_eq_fromSlices X P,
    conv_fromSlices_apply ν (firstZeroSlice X P) n hB]
  have hterm : ∀ k, (ν k ∗ firstZeroSlice X P (n - k)) B =
      firstZeroAfterPosLaw X P {n - k} * ν k B := fun k => conv_firstZeroSlice_apply X P (ν k) (n - k) hB
  simp_rw [hterm]
  have hslice : ∀ m, (fromSlices ν) ({m} ×ˢ B) = ν m B :=
    fun m => fromSlices_apply_singleton_prod ν m hB
  simp_rw [hslice]
  by_cases hn : 0 < n
  · rw [sum_range_eq_add_Ioo hn]
    have h0 : firstZeroAfterPosLaw X P {n - 0} * ν 0 B = 0 := by
      rw [hν0]; simp
    have hlast : firstZeroAfterPosLaw X P {n - n} * ν n B = 0 := by
      rw [Nat.sub_self, firstZeroAfterPosLaw_singleton_zero]; simp
    rw [h0, zero_add, hlast, add_zero]
    refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ioo] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hk₁ hk₂
      dsimp only at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ioo] at hj
      refine ⟨n - j, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_Ioo]; omega
      · dsimp only; omega
    · intro k hk
      simp only [Finset.mem_Ioo] at hk
      have hsub : n - (n - k) = k := by omega
      rw [hsub]
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [Finset.range_one, Finset.sum_singleton, Finset.Ioo_eq_empty (by simp)]
    simp [hν0, firstZeroAfterPosLaw_singleton_zero]

/-- The mass of `{n} ×ˢ B` under `χ⁰`. -/
private lemma firstZeroProd_apply {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (n : ℕ) {B : Set ℝ} (_hB : MeasurableSet B) :
    ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))) ({n} ×ˢ B) =
      firstZeroAfterPosLaw X P {n} * Measure.dirac (0 : ℝ) B := by
  rw [Measure.prod_prod]

/-- [kallenberg2021], Theorem 12.16 (ii), with the convolution in the time variable only. -/
theorem wienerHopf_weak_strict_apply {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : IsRandomWalk X P) (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    weakAscLaw X P ({n} ×ˢ B) +
          ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictAscLaw X P ({n - k} ×ˢ B) =
        strictAscLaw X P ({n} ×ˢ B) + firstZeroAfterPosLaw X P {n} * Measure.dirac (0 : ℝ) B ∧
      weakDescLaw X P ({n} ×ˢ B) +
          ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictDescLaw X P ({n - k} ×ˢ B) =
        strictDescLaw X P ({n} ×ˢ B) + firstZeroAfterPosLaw X P {n} * Measure.dirac (0 : ℝ) B := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hc : ∀ k, IsFiniteMeasure (strictAscSlice X P k) := isFiniteMeasure_strictAscSlice hX
  have hd : ∀ k, IsFiniteMeasure (strictDescSlice X P k) := isFiniteMeasure_strictDescSlice hX
  have hfz : ∀ k, IsFiniteMeasure (firstZeroSlice X P k) := isFiniteMeasure_firstZeroSlice hX
  have hconvAsc : (strictAscLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))) ({n} ×ˢ B) =
      ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictAscLaw X P ({n - k} ×ˢ B) := by
    rw [strictAscLaw_eq_fromSlices hX]
    rw [fromSlices_conv_firstZeroProd_apply (X := X) (P := P) (strictAscSlice X P)
      (strictAscSlice_zero X P) n hB]
  have hconvDesc : (strictDescLaw X P ∗ (firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))) ({n} ×ˢ B) =
      ∑ k ∈ Finset.Ioo 0 n, firstZeroAfterPosLaw X P {k} * strictDescLaw X P ({n - k} ×ˢ B) := by
    rw [strictDescLaw_eq_fromSlices hX]
    rw [fromSlices_conv_firstZeroProd_apply (X := X) (P := P) (strictDescSlice X P)
      (strictDescSlice_zero X P) n hB]
  have h1 := congrArg (fun μ : Measure (ℕ × ℝ) => μ ({n} ×ˢ B))
    (wienerHopf_weak_strict_add_eq hX).1
  have h2 := congrArg (fun μ : Measure (ℕ × ℝ) => μ ({n} ×ˢ B))
    (wienerHopf_weak_strict_add_eq hX).2
  rw [Measure.add_apply, Measure.add_apply, hconvAsc, firstZeroProd_apply X P n hB] at h1
  rw [Measure.add_apply, Measure.add_apply, hconvDesc, firstZeroProd_apply X P n hB] at h2
  exact ⟨h1, h2⟩

/-! ### The signed Wiener–Hopf factorizations -/

/-- A helper for the signed Wiener–Hopf identities: if `d` is neutral for convolution and
`c + a = s + c ∗ a`, then `d - s = (d - c) ∗ (d - a)`. -/
private lemma signed_wienerHopf_of_add_eq {d c a s : SignedMeasure (ℕ × ℝ)}
    (hdd : SignedMeasure.conv d d = d)
    (hcd : SignedMeasure.conv c d = c)
    (hda : SignedMeasure.conv d a = a)
    (hv : c + a = s + SignedMeasure.conv c a) :
    d - s = SignedMeasure.conv (d - c) (d - a) := by
  have hR : SignedMeasure.conv (d - c) (d - a) = d - c - a + SignedMeasure.conv c a := by
    rw [(signedMeasure_sub_conv_and_conv_sub d c (d - a)).1,
      (signedMeasure_sub_conv_and_conv_sub d a d).2,
      (signedMeasure_sub_conv_and_conv_sub d a c).2,
      hdd, hda, hcd]
    abel
  have hca : SignedMeasure.conv c a = c + a - s := by
    rw [hv]
    abel
  rw [hR, hca]
  abel

/-- The first signed Wiener–Hopf identity. -/
private lemma wienerHopf_factorization_asc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure -
        ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
      SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
        ((Measure.dirac 0).toSignedMeasure - (weakDescLaw X P).toSignedMeasure) := by
  set d : SignedMeasure (ℕ × ℝ) := (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure with hd
  set s : SignedMeasure (ℕ × ℝ) := ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure with hs
  set c : SignedMeasure (ℕ × ℝ) := (strictAscLaw X P).toSignedMeasure with hc
  set a : SignedMeasure (ℕ × ℝ) := (weakDescLaw X P).toSignedMeasure with ha
  have hdd : SignedMeasure.conv d d = d := by
    rw [hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (Measure.dirac (0 : ℕ × ℝ)))
  have hcd : SignedMeasure.conv c d = c := by
    rw [hc, hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.conv_dirac_zero (strictAscLaw X P))
  have hda : SignedMeasure.conv d a = a := by
    rw [hd, ha, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (weakDescLaw X P))
  have hv : c + a = s + SignedMeasure.conv c a := by
    have h := (wienerHopf_add_eq hX).1
    have hts := Measure.toSignedMeasure_congr h
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hts
    rw [← toSignedMeasure_conv (strictAscLaw X P) (weakDescLaw X P)] at hts
    rw [← hc, ← ha, ← hs] at hts
    exact hts
  exact signed_wienerHopf_of_add_eq hdd hcd hda hv

/-- The second signed Wiener–Hopf identity. -/
private lemma wienerHopf_factorization_desc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure -
        ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
      SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (weakAscLaw X P).toSignedMeasure)
        ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure) := by
  set d : SignedMeasure (ℕ × ℝ) := (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure with hd
  set s : SignedMeasure (ℕ × ℝ) := ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure with hs
  set c : SignedMeasure (ℕ × ℝ) := (weakAscLaw X P).toSignedMeasure with hc
  set a : SignedMeasure (ℕ × ℝ) := (strictDescLaw X P).toSignedMeasure with ha
  have hdd : SignedMeasure.conv d d = d := by
    rw [hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (Measure.dirac (0 : ℕ × ℝ)))
  have hcd : SignedMeasure.conv c d = c := by
    rw [hc, hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.conv_dirac_zero (weakAscLaw X P))
  have hda : SignedMeasure.conv d a = a := by
    rw [hd, ha, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (strictDescLaw X P))
  have hv : c + a = s + SignedMeasure.conv c a := by
    have h := (wienerHopf_add_eq hX).2
    have hts := Measure.toSignedMeasure_congr h
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hts
    rw [← toSignedMeasure_conv (weakAscLaw X P) (strictDescLaw X P)] at hts
    rw [← hc, ← ha, ← hs] at hts
    exact hts
  exact signed_wienerHopf_of_add_eq hdd hcd hda hv

/-- [kallenberg2021], Theorem 12.16 (i) (Wiener–Hopf factorization), with signed measures on
`ℕ × ℝ`. -/
theorem wienerHopf_factorization {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure - (weakDescLaw X P).toSignedMeasure) ∧
      (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - ((Measure.dirac (1 : ℕ)).prod (P.map (X 1))).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (weakAscLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure) :=
  ⟨wienerHopf_factorization_asc hX, wienerHopf_factorization_desc hX⟩

/-- The ascending signed weak–strict factorization. -/
private lemma wienerHopf_factorization_weak_strict_asc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] [IsFiniteMeasure (firstZeroAfterPosLaw X P)] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakAscLaw X P).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure -
            ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) := by
  set d : SignedMeasure (ℕ × ℝ) := (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure with hd
  set s : SignedMeasure (ℕ × ℝ) := (weakAscLaw X P).toSignedMeasure with hs
  set c : SignedMeasure (ℕ × ℝ) := (strictAscLaw X P).toSignedMeasure with hc
  set a : SignedMeasure (ℕ × ℝ) := ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure with ha
  have hdd : SignedMeasure.conv d d = d := by
    rw [hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (Measure.dirac (0 : ℕ × ℝ)))
  have hcd : SignedMeasure.conv c d = c := by
    rw [hc, hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.conv_dirac_zero (strictAscLaw X P))
  have hda : SignedMeasure.conv d a = a := by
    rw [hd, ha, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr
      (Measure.dirac_zero_conv ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))))
  have hv : c + a = s + SignedMeasure.conv c a := by
    have h := (wienerHopf_weak_strict_add_eq hX).1
    have hts := Measure.toSignedMeasure_congr h.symm
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hts
    rw [← toSignedMeasure_conv (strictAscLaw X P) ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)))] at hts
    rw [← hc, ← ha, ← hs] at hts
    exact hts
  exact signed_wienerHopf_of_add_eq hdd hcd hda hv

/-- The descending signed weak–strict factorization. -/
private lemma wienerHopf_factorization_weak_strict_desc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] [IsFiniteMeasure (firstZeroAfterPosLaw X P)] (hX : IsRandomWalk X P) :
    (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakDescLaw X P).toSignedMeasure =
        SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure)
          ((Measure.dirac 0).toSignedMeasure -
            ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) := by
  set d : SignedMeasure (ℕ × ℝ) := (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure with hd
  set s : SignedMeasure (ℕ × ℝ) := (weakDescLaw X P).toSignedMeasure with hs
  set c : SignedMeasure (ℕ × ℝ) := (strictDescLaw X P).toSignedMeasure with hc
  set a : SignedMeasure (ℕ × ℝ) := ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure with ha
  have hdd : SignedMeasure.conv d d = d := by
    rw [hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.dirac_zero_conv (Measure.dirac (0 : ℕ × ℝ)))
  have hcd : SignedMeasure.conv c d = c := by
    rw [hc, hd, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr (Measure.conv_dirac_zero (strictDescLaw X P))
  have hda : SignedMeasure.conv d a = a := by
    rw [hd, ha, toSignedMeasure_conv]
    exact Measure.toSignedMeasure_congr
      (Measure.dirac_zero_conv ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))))
  have hv : c + a = s + SignedMeasure.conv c a := by
    have h := (wienerHopf_weak_strict_add_eq hX).2
    have hts := Measure.toSignedMeasure_congr h.symm
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hts
    rw [← toSignedMeasure_conv (strictDescLaw X P) ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ)))] at hts
    rw [← hc, ← ha, ← hs] at hts
    exact hts
  exact signed_wienerHopf_of_add_eq hdd hcd hda hv

/-- [kallenberg2021], Theorem 12.16 (ii), with signed measures on `ℕ × ℝ`: the measure `χ⁰` is
finite and `δ_0 - ψ^± = (δ_0 - χ^±) ∗ (δ_0 - χ⁰)`, where `χ⁰` is seen on `ℕ × {0}`. -/
theorem wienerHopf_factorization_weak_strict {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} [IsProbabilityMeasure P] (hX : IsRandomWalk X P) :
    ∃ _ : IsFiniteMeasure (firstZeroAfterPosLaw X P),
      (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakAscLaw X P).toSignedMeasure =
          SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictAscLaw X P).toSignedMeasure)
            ((Measure.dirac 0).toSignedMeasure -
              ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) ∧
        (Measure.dirac (0 : ℕ × ℝ)).toSignedMeasure - (weakDescLaw X P).toSignedMeasure =
          SignedMeasure.conv ((Measure.dirac 0).toSignedMeasure - (strictDescLaw X P).toSignedMeasure)
            ((Measure.dirac 0).toSignedMeasure -
              ((firstZeroAfterPosLaw X P).prod (Measure.dirac (0 : ℝ))).toSignedMeasure) := by
  have hfz : IsFiniteMeasure (firstZeroAfterPosLaw X P) := isFiniteMeasure_firstZeroAfterPosLaw hX
  refine ⟨hfz, ?_⟩
  exact ⟨wienerHopf_factorization_weak_strict_asc hX, wienerHopf_factorization_weak_strict_desc hX⟩

end Kallenberg.Internal.Renewal
