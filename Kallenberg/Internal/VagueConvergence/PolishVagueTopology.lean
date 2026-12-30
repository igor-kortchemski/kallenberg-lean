/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.VagueRelativeCompactness

/-! # Auxiliary results: the vague topology is Polish

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueTopology`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*}

/-- A closed subset of a Polish space intersected with a countable intersection of open sets is
Polish, for the subspace topology. -/
theorem polishSpace_of_isClosed_inter_iInter_isOpen {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {F : Set X} (hF : IsClosed F) {ι : Type*} [Countable ι] {O : ι → Set X} (hO : ∀ i, IsOpen (O i)) :
    PolishSpace {x : X // x ∈ F ∩ ⋂ i, O i} := by
  classical
  have hP : ∀ i, PolishSpace (O i) := fun i ↦ (hO i).polishSpace
  have : PolishSpace (X × (∀ i, O i)) := inferInstance
  let f : {x : X // x ∈ F ∩ ⋂ i, O i} → X × (∀ i, O i) :=
    fun y ↦ (y.1, fun i ↦ ⟨y.1, mem_iInter.1 y.2.2 i⟩)
  have hcont : Continuous f := by
    refine Continuous.prodMk continuous_subtype_val ?_
    exact continuous_pi fun i ↦ Continuous.subtype_mk continuous_subtype_val _
  have hinj : Function.Injective f := by
    intro y₁ y₂ h
    exact Subtype.ext (congrArg Prod.fst h)
  have hcl : IsClosedMap f := by
    intro s hs
    obtain ⟨C, hC, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff.1 hs
    have himg : f '' (Subtype.val ⁻¹' C) =
        {p : X × (∀ i, O i) | p.1 ∈ C ∧ p.1 ∈ F ∧ ∀ i, (p.2 i).1 = p.1} := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, y.2.1, fun i ↦ rfl⟩
      · rintro ⟨hpC, hpF, hp⟩
        let y : {x : X // x ∈ F ∩ ⋂ i, O i} := ⟨p.1, hpF, mem_iInter.2 fun i ↦ by
          have hi : p.1 = (p.2 i).1 := (hp i).symm
          rw [hi]
          exact (p.2 i).2⟩
        refine ⟨y, hpC, ?_⟩
        exact Prod.ext rfl (funext fun i ↦ Subtype.ext (hp i).symm)
    rw [himg]
    refine (hC.preimage continuous_fst).inter ?_
    refine (hF.preimage continuous_fst).inter ?_
    have hdiag : IsClosed {p : X × (∀ i, O i) | ∀ i, (p.2 i).1 = p.1} := by
      have h_eval : ∀ i : ι, Continuous fun p : X × (∀ i, O i) ↦ (p.2 i).1 :=
        fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      have := isClosed_iInter (fun i : ι ↦ isClosed_eq (h_eval i) continuous_fst)
      simpa only [Set.ofPred_forall] using this
    exact hdiag
  exact (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hcl).polishSpace

/-- [kallenberg2021], Lemma A5.5 (ii): on a separable, complete metric space, the vague topology of
`𝓜_S` is Polish. -/
theorem polishSpace_boundedlyFiniteMeasure [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S]
    [BorelSpace S] : PolishSpace (BoundedlyFiniteMeasure S) := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have : Subsingleton (BoundedlyFiniteMeasure S) := ⟨fun μ ν ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  · have : Nonempty S := ⟨x₀⟩
    let x : ℕ → S := TopologicalSpace.denseSeq S
    have hx : DenseRange x := TopologicalSpace.denseRange_denseSeq S
    let T : Set (S → ℝ≥0) :=
      Set.range (fun N : ℕ ↦ radialCutoff x₀ N) ∪
        Set.range (fun p : ℕ × ℕ × ℕ ↦ denseCutoff x₀ x p.1 p.2.1 p.2.2)
    have hT : T.Countable :=
      (Set.countable_range _).union (Set.countable_range _)
    have hTf : ∀ f ∈ T, IsVagueTestFunction f := by
      rintro f (⟨N, rfl⟩ | ⟨⟨N, m, k⟩, rfl⟩)
      · exact isVagueTestFunction_radialCutoff x₀ N
      · exact isVagueTestFunction_denseCutoff x₀ x N m k
    obtain ⟨g, hg, hTg, hemb⟩ := exists_seq_isEmbedding_lintegral hT hTf
    have hmemχ : ∀ N : ℕ, ∃ n : ℕ, g n = radialCutoff x₀ N := fun N ↦
      hTg (Or.inl (mem_range_self N))
    choose idxχ hidxχ using hmemχ
    have hmemφ : ∀ p : ℕ × ℕ × ℕ, ∃ n : ℕ, g n = denseCutoff x₀ x p.1 p.2.1 p.2.2 := fun p ↦
      hTg (Or.inr (mem_range_self p))
    choose idxφ hidxφ using hmemφ
    let j : BoundedlyFiniteMeasure S → (ℕ → ℝ≥0∞) :=
      fun μ n ↦ ∫⁻ s, g n s ∂(μ : Measure S)
    have hemb_j : Topology.IsEmbedding j := hemb
    let O : (ℕ ⊕ (ℕ × ℕ × ℕ)) → Set (ℕ → ℝ≥0∞) := fun i ↦
      match i with
      | Sum.inl N => {a | a (idxχ N) < ∞}
      | Sum.inr p => ⋃ k, {a | a (idxφ (p.1, p.2.1, k)) < ((p.2.2 + 1 : ℕ) : ℝ≥0∞)⁻¹}
    have hO : ∀ i, IsOpen (O i) := by
      rintro (N | ⟨N, m, l⟩)
      · exact isOpen_lt (continuous_apply (idxχ N)) continuous_const
      · exact isOpen_iUnion fun k ↦ isOpen_lt (continuous_apply (idxφ (N, m, k))) continuous_const
    have htendsto_inv : Tendsto (fun l : ℕ ↦ ((l + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    have hpos_inv : ∀ l : ℕ, (0 : ℝ≥0∞) < ((l + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun l ↦
      ENNReal.inv_pos.2 (by simp)
    have hj_mem : ∀ μ : BoundedlyFiniteMeasure S, j μ ∈ closure (Set.range j) ∩ ⋂ i, O i := by
      intro μ
      refine ⟨subset_closure (mem_range_self μ), ?_⟩
      rw [Set.mem_iInter]
      rintro (N | ⟨N, m, l⟩)
      · change j μ (idxχ N) < ∞
        rw [show j μ (idxχ N) = ∫⁻ s, radialCutoff x₀ N s ∂(μ : Measure S) by
          simp [j, hidxχ N]]
        exact lintegral_lt_top_of_isVagueTestFunction (isVagueTestFunction_radialCutoff x₀ N) μ.2
      · rw [Set.mem_iUnion]
        have hlim := tendsto_lintegral_denseCutoff x₀ hx N m (μ := (μ : Measure S)) μ.2
        obtain ⟨k, hk⟩ := (Filter.Tendsto.eventually_lt_const (hpos_inv l) hlim).exists
        refine ⟨k, ?_⟩
        simpa [j, hidxφ (N, m, k), BoundedlyFiniteMeasure.toMeasure] using hk
    have hY_subset : ∀ a : ℕ → ℝ≥0∞, a ∈ closure (Set.range j) ∩ ⋂ i, O i → a ∈ Set.range j := by
      intro a ha
      obtain ⟨haF, haO⟩ := ha
      have haχ : ∀ N : ℕ, a (idxχ N) < ∞ := by
        intro N
        simpa only [O, Set.mem_ofPred_eq] using Set.mem_iInter.1 haO (Sum.inl N)
      have haφ : ∀ N m l : ℕ, ∃ k : ℕ, a (idxφ (N, m, k)) < ((l + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        intro N m l
        simpa only [O, Set.mem_iUnion, Set.mem_ofPred_eq] using Set.mem_iInter.1 haO (Sum.inr (N, m, l))
      obtain ⟨ν, hν_mem, hν_lim⟩ := mem_closure_iff_seq_limit.1 haF
      choose μ hμj using hν_mem
      have hμ_lim : Tendsto (fun n ↦ j (μ n)) atTop (𝓝 a) := by
        simpa only [hμj] using hν_lim
      have hmass : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B →
          (⨆ m ∈ Set.range μ, (m : Measure S) B) < ∞ := by
        intro B hBm hBb
        obtain ⟨R, hR⟩ := hBb.subset_closedBall x₀
        obtain ⟨N, hN⟩ := exists_nat_ge R
        have hBN : B ⊆ Metric.closedBall x₀ (N : ℝ) :=
          hR.trans (Metric.closedBall_subset_closedBall hN)
        have hle : ∀ n : ℕ, (μ n : Measure S) B ≤ j (μ n) (idxχ N) := by
          intro n
          have hmeas : Measurable fun s ↦ (radialCutoff x₀ N s : ℝ≥0∞) :=
            (continuous_radialCutoff x₀ N).measurable.coe_nnreal_ennreal
          have hsub : Metric.closedBall x₀ (N : ℝ) ⊆ {s | (1 : ℝ≥0∞) ≤ radialCutoff x₀ N s} := by
            intro s hs
            simp only [Set.mem_ofPred_eq]
            rw [radialCutoff_eq_one hs]
            exact le_rfl
          calc (μ n : Measure S) B
              ≤ (μ n : Measure S) (Metric.closedBall x₀ (N : ℝ)) := measure_mono hBN
            _ ≤ (μ n : Measure S) {s | (1 : ℝ≥0∞) ≤ radialCutoff x₀ N s} := measure_mono hsub
            _ = 1 * (μ n : Measure S) {s | (1 : ℝ≥0∞) ≤ radialCutoff x₀ N s} := (one_mul _).symm
            _ ≤ ∫⁻ s, radialCutoff x₀ N s ∂(μ n : Measure S) :=
                mul_meas_ge_le_lintegral hmeas 1
            _ = j (μ n) (idxχ N) := by simp [j, hidxχ N]
        have hlimχ : Tendsto (fun n : ℕ ↦ j (μ n) (idxχ N)) atTop (𝓝 (a (idxχ N))) :=
          ((continuous_apply (idxχ N)).tendsto a).comp hμ_lim
        have hlt : a (idxχ N) < a (idxχ N) + 1 :=
          ENNReal.lt_add_right (haχ N).ne (by norm_num)
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Filter.Tendsto.eventually_lt_const hlt hlimχ)
        let M : ℝ≥0∞ := (Finset.range N₀).sup (fun n ↦ j (μ n) (idxχ N)) ⊔ (a (idxχ N) + 1)
        have hsup_lt : (Finset.range N₀).sup (fun n ↦ j (μ n) (idxχ N)) < ∞ := by
          rw [Finset.sup_lt_iff (by simp : (0 : ℝ≥0∞) < ∞)]
          intro n _
          simpa [j, hidxχ N, BoundedlyFiniteMeasure.toMeasure] using
            lintegral_lt_top_of_isVagueTestFunction (isVagueTestFunction_radialCutoff x₀ N) (μ := (μ n : Measure S)) (μ n).2
        have hM_lt : M < ∞ := by
          refine max_lt hsup_lt ?_
          exact ENNReal.add_lt_top.2 ⟨haχ N, ENNReal.one_lt_top⟩
        have hbound : ∀ n : ℕ, j (μ n) (idxχ N) ≤ M := by
          intro n
          by_cases hn : n < N₀
          · calc j (μ n) (idxχ N) ≤ (Finset.range N₀).sup (fun n ↦ j (μ n) (idxχ N)) :=
                Finset.le_sup (f := fun n ↦ j (μ n) (idxχ N)) (Finset.mem_range.2 hn)
              _ ≤ M := le_sup_left
          · push Not at hn
            exact (hN₀ n hn).le.trans le_sup_right
        have hbdd : (⨆ m ∈ Set.range μ, (m : Measure S) B) ≤ M := by
          refine iSup₂_le fun m hm ↦ ?_
          obtain ⟨n, rfl⟩ := hm
          exact (hle n).trans (hbound n)
        exact lt_of_le_of_lt hbdd hM_lt
      have htail : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B →
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ m ∈ Set.range μ, (m : Measure S) (B \ K)) = 0 := by
        intro B hBm hBb
        obtain ⟨R, hR⟩ := hBb.subset_closedBall x₀
        obtain ⟨N, hN⟩ := exists_nat_ge R
        have hBN : B ⊆ Metric.closedBall x₀ (N : ℝ) :=
          hR.trans (Metric.closedBall_subset_closedBall hN)
        have hle : ∀ ε : ℝ≥0∞, 0 < ε →
            (⨅ (K : Set S) (_ : IsCompact K), ⨆ m ∈ Set.range μ, (m : Measure S) (B \ K)) ≤ ε := by
          intro ε hε
          let δ : ℕ → ℝ≥0∞ := fun m ↦ (ε / 4) * (2⁻¹ : ℝ≥0∞) ^ m
          have hδpos : ∀ m, 0 < δ m := by
            intro m
            have hε4 : 0 < ε / 4 := by
              rw [ENNReal.div_pos_iff]
              exact ⟨hε.ne', by norm_num⟩
            have hpow : 0 < (2⁻¹ : ℝ≥0∞) ^ m :=
              ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) m
            exact ENNReal.mul_pos hε4.ne' hpow.ne'
          have hδsum : ∑' m : ℕ, δ m = ε / 2 := by
            simp only [δ]
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
            have h : (1 - (2⁻¹ : ℝ≥0∞)) = 2⁻¹ :=
              ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.2 two_ne_zero) ENNReal.inv_two_add_inv_two.symm
            rw [h, inv_inv, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
            have h4 : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
              rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ∞))]
              rw [mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ∞), mul_one]
            calc (4⁻¹ * ε) * 2 = (4⁻¹ * 2) * ε := by ring
              _ = 2⁻¹ * ε := by rw [h4]
          have hk₀ : ∀ m : ℕ, ∃ k : ℕ, a (idxφ (N, m, k)) < δ m := by
            intro m
            obtain ⟨l, hl⟩ := (Filter.Tendsto.eventually_lt_const (hδpos m) htendsto_inv).exists
            obtain ⟨k, hk⟩ := haφ N m l
            exact ⟨k, lt_trans hk hl⟩
          choose k₀ hk₀ using hk₀
          have hN_m : ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, j (μ n) (idxφ (N, m, k₀ m)) < δ m := by
            intro m
            have hlim : Tendsto (fun n : ℕ ↦ j (μ n) (idxφ (N, m, k₀ m))) atTop
                (𝓝 (a (idxφ (N, m, k₀ m)))) :=
              ((continuous_apply (idxφ (N, m, k₀ m))).tendsto a).comp hμ_lim
            exact eventually_atTop.1 (Filter.Tendsto.eventually_lt_const (hk₀ m) hlim)
          choose N_m hN_m using hN_m
          have hsmall : ∀ m n : ℕ, ∃ k : ℕ,
              ∫⁻ s, denseCutoff x₀ x N m k s ∂(μ n : Measure S) < δ m := by
            intro m n
            have hlim := tendsto_lintegral_denseCutoff x₀ hx N m (μ := (μ n : Measure S)) (μ n).2
            exact (Filter.Tendsto.eventually_lt_const (hδpos m) hlim).exists
          choose k_small hk_small using hsmall
          let k : ℕ → ℕ := fun m ↦ max (k₀ m) ((Finset.range (N_m m)).sup (fun n ↦ k_small m n))
          have hanti : ∀ (m n k k' : ℕ), k ≤ k' →
              ∫⁻ s, denseCutoff x₀ x N m k' s ∂(μ n : Measure S) ≤
                ∫⁻ s, denseCutoff x₀ x N m k s ∂(μ n : Measure S) := by
            intro m n k k' hkk'
            exact lintegral_mono fun s ↦ ENNReal.coe_le_coe.2 (antitone_denseCutoff x₀ x N m hkk' s)
          have hkle : ∀ n m : ℕ,
              ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂(μ n : Measure S) < δ m := by
            intro n m
            by_cases hn : n < N_m m
            · have hle1 : k_small m n ≤ k m := by
                refine le_trans ?_ (le_max_right _ _)
                exact Finset.le_sup (f := fun n ↦ k_small m n) (Finset.mem_range.2 hn)
              exact (hanti m n (k_small m n) (k m) hle1).trans_lt (hk_small m n)
            · push Not at hn
              have hle1 : k₀ m ≤ k m := le_max_left _ _
              have h1 : ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂(μ n : Measure S) ≤
                  ∫⁻ s, denseCutoff x₀ x N m (k₀ m) s ∂(μ n : Measure S) :=
                hanti m n (k₀ m) (k m) hle1
              have h2 : ∫⁻ s, denseCutoff x₀ x N m (k₀ m) s ∂(μ n : Measure S) =
                  j (μ n) (idxφ (N, m, k₀ m)) := by
                simp [j, hidxφ (N, m, k₀ m), BoundedlyFiniteMeasure.toMeasure]
              rw [h2] at h1
              exact h1.trans_lt (hN_m m n hn)
          have hsum : ∀ n : ℕ,
              ∑' m : ℕ, ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂(μ n : Measure S) ≤ ε / 2 := by
            intro n
            calc ∑' m, ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂(μ n : Measure S)
                ≤ ∑' m, δ m := ENNReal.tsum_le_tsum fun m ↦ (hkle n m).le
              _ = ε / 2 := hδsum
          let K : Set S := denseCompact x₀ x N k
          have hKcompact : IsCompact K := isCompact_denseCompact x₀ x N k
          have hbound : ∀ n : ℕ, (μ n : Measure S) (B \ K) ≤ ε := by
            intro n
            have hsub : B \ K ⊆ Metric.closedBall x₀ (N : ℝ) \ K :=
              fun s hs ↦ ⟨hBN hs.1, hs.2⟩
            calc (μ n : Measure S) (B \ K)
                ≤ (μ n : Measure S) (Metric.closedBall x₀ (N : ℝ) \ K) := measure_mono hsub
              _ ≤ 2 * ∑' m, ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂(μ n : Measure S) :=
                  measure_closedBall_diff_denseCompact_le x₀ x N k (μ n : Measure S)
              _ ≤ 2 * (ε / 2) := mul_le_mul_right (hsum n) 2
              _ = ε := by
                  rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
                    ENNReal.mul_inv_cancel two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ∞), one_mul]
          have hsup : (⨆ m ∈ Set.range μ, (m : Measure S) (B \ K)) ≤ ε := by
            refine iSup₂_le fun m hm ↦ ?_
            obtain ⟨n, rfl⟩ := hm
            exact hbound n
          exact le_trans (iInf₂_le K hKcompact) hsup
        have hle0 : (⨅ (K : Set S) (_ : IsCompact K), ⨆ m ∈ Set.range μ, (m : Measure S) (B \ K)) ≤ 0 :=
          ge_of_tendsto' htendsto_inv fun n ↦ hle _ (hpos_inv n)
        exact le_antisymm hle0 zero_le
      have hcompact : IsCompact (closure (Set.range μ)) :=
        (isCompact_closure_boundedlyFiniteMeasure_iff (S := S) (A := Set.range μ)).2 ⟨hmass, htail⟩
      have hclosed_range : IsClosed (j '' closure (Set.range μ)) :=
        (hcompact.image hemb_j.continuous).isClosed
      have ha_mem : a ∈ j '' closure (Set.range μ) := by
        refine hclosed_range.mem_of_tendsto hμ_lim ?_
        exact Eventually.of_forall fun n ↦ ⟨μ n, subset_closure (mem_range_self n), rfl⟩
      obtain ⟨ν, _, haν⟩ := ha_mem
      exact ⟨ν, haν⟩
    have hY_eq_range : {a : ℕ → ℝ≥0∞ | a ∈ closure (Set.range j) ∩ ⋂ i, O i} = Set.range j := by
      ext a
      constructor
      · exact hY_subset a
      · rintro ⟨μ, rfl⟩
        exact hj_mem μ
    have hY_polish : PolishSpace {a : ℕ → ℝ≥0∞ // a ∈ closure (Set.range j) ∩ ⋂ i, O i} :=
      polishSpace_of_isClosed_inter_iInter_isOpen (F := closure (Set.range j)) isClosed_closure hO
    let e : {a : ℕ → ℝ≥0∞ // a ∈ closure (Set.range j) ∩ ⋂ i, O i} ≃ₜ Set.range j :=
      Homeomorph.setCongr hY_eq_range
    have hrange_polish : PolishSpace (Set.range j) :=
      e.symm.isClosedEmbedding.polishSpace
    exact hemb_j.toHomeomorph.isClosedEmbedding.polishSpace

end Kallenberg.Internal.VagueConvergence
