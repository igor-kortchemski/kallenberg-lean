/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickProducts
public import Kallenberg.WienerChaos.GaussianProcessLp
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.WienerChaos.GaussianTilt
public import Kallenberg.Internal.WienerChaos.WickSplit
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Gaussian exponential tests for Wick products

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.WickIntegrals`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u w

namespace Kallenberg.Internal.WienerChaos.WickMean

variable {Ω : Type w} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ}

/-- A local Hölder triple with exponents `2 * p`, `2 * p` and `p`, valid also at `p = 0`. -/
private lemma holderTriple_two_mul (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p where
  inv_add_inv_eq_inv := by
    rw [← two_mul, ENNReal.mul_inv (by norm_num) (by norm_num)]
    exact ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)

/-- The Hölder triple with exponents `4`, `4` and `2`. -/
private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  have h := holderTriple_two_mul 2
  rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] at h
  exact h

/-- A finite product of functions with all finite moments has all finite moments. -/
private lemma memLp_finsetProd_of_memLp_all {ι : Type*} [IsFiniteMeasure P]
    (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (f i) q P) :
    ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp (fun ω ↦ ∏ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro p _
      simpa using (memLp_const (μ := P) (p := p) (1 : ℝ))
  | insert i s hi ih =>
      intro p hp
      have hfun : (fun ω ↦ ∏ j ∈ insert i s, f j ω) =
          (fun ω ↦ f i ω * ∏ j ∈ s, f j ω) := by
        funext ω
        rw [Finset.prod_insert hi]
      rw [hfun]
      have hpqr : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
      have h2p : (2 * p : ℝ≥0∞) ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
      have hfi : MemLp (f i) (2 * p) P := hf i (Finset.mem_insert_self i s) (2 * p) h2p
      have hfs : MemLp (fun ω ↦ ∏ j ∈ s, f j ω) (2 * p) P :=
        ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (2 * p) h2p
      exact hfi.mul hfs

/-- Every Wick product of finitely many coordinates of an isonormal Gaussian process has all finite
moments. -/
theorem moments (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → H) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (wickProduct ζ h) p P := by
  classical
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hcoord (i : Fin n) : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (ζ (h i)) q P :=
    fun q hq ↦ (hζ.isGaussianProcess.hasGaussianLaw_eval (h i)).memLp hq
  have hfactor (q : Equiv.Perm (Fin n)) (i : Fin n) :
      ∀ r : ℝ≥0∞, r ≠ ∞ → MemLp (fun ω ↦ if q i = i then ζ (h i) ω
        else if i < q i then -inner ℝ (h i) (h (q i)) else 1) r P := by
    intro r hr
    split_ifs with hfix hlt
    · exact hcoord i r hr
    · exact memLp_const _
    · exact memLp_const _
  let term : Equiv.Perm (Fin n) → Ω → ℝ := fun q ω ↦
    if q * q = 1 then
      ∏ i : Fin n,
        (if q i = i then ζ (h i) ω
         else if i < q i then -inner ℝ (h i) (h (q i)) else 1)
    else 0
  have hterm : ∀ q, MemLp (term q) p P := by
    intro q
    by_cases hq : q * q = 1
    · have hprod : MemLp (fun ω ↦ ∏ i : Fin n,
          (if q i = i then ζ (h i) ω
           else if i < q i then -inner ℝ (h i) (h (q i)) else 1)) p P := by
        simpa using (memLp_finsetProd_of_memLp_all (P := P)
          (s := Finset.univ)
          (f := fun i ω ↦ if q i = i then ζ (h i) ω
            else if i < q i then -inner ℝ (h i) (h (q i)) else 1)
          (fun i _ ↦ hfactor q i) p hp)
      simpa [term, hq] using hprod
    · have hzero : MemLp (fun _ : Ω ↦ (0 : ℝ)) p P := MemLp.zero
      simp [term, hq]
  have hsum := memLp_finsetSum (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (f := term) (fun q _ ↦ hterm q)
  show MemLp (fun ω ↦ wickProduct ζ h ω) p P
  convert hsum using 1
  funext ω
  simp [term, wickProduct]

/-- The product of a Wick product and one coordinate is square-integrable. -/
private lemma memLp_wickProduct_mul_eval (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin n → H) (a : H) :
    MemLp (fun ω ↦ wickProduct ζ h ω * ζ a ω) 2 P := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hW4 : MemLp (wickProduct ζ h) 4 P := moments hζ h (by norm_num)
  have hζ4 : MemLp (ζ a) 4 P :=
    (hζ.isGaussianProcess.hasGaussianLaw_eval a).memLp (by norm_num)
  have hpqr : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  exact hW4.mul hζ4

/-- Erasing one index from `Fin (k + 1)` agrees with reindexing the remaining indices by
`i.succAbove`. -/
private lemma prod_succAbove_eq_prod_erase {M : Type*} [CommMonoid M] {k : ℕ}
    (i : Fin (k + 1)) (f : Fin (k + 1) → M) :
    ∏ j : Fin k, f (i.succAbove j) = ∏ j ∈ Finset.univ.erase i, f j := by
  refine Finset.prod_bij (fun j _ => i.succAbove j) ?_ ?_ ?_ ?_
  · intro j _
    simp [Finset.mem_erase, Fin.succAbove_ne]
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro b hb
    rw [Finset.mem_erase] at hb
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hb.1
    exact ⟨j, Finset.mem_univ j, hj⟩
  · intro j _
    rfl

/-- The quadratic form `s ↦ ⟪t + s • a, t + s • a⟫ / 2` has derivative `⟪t, a⟫` at zero. -/
private lemma hasDerivAt_inner_quad (t a : H) :
    HasDerivAt (fun s : ℝ => inner ℝ (t + s • a) (t + s • a) / 2) (inner ℝ t a) 0 := by
  have hquad : (fun s : ℝ => inner ℝ (t + s • a) (t + s • a) / 2) =
      (fun s : ℝ => inner ℝ t t / 2 + s * inner ℝ t a + s ^ 2 * inner ℝ a a / 2) := by
    funext s
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a t]
    ring
  rw [hquad]
  have h1 : HasDerivAt (fun s : ℝ => s * inner ℝ t a) (inner ℝ t a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ t a)
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * inner ℝ a a / 2) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (inner ℝ a a)).div_const 2
    simpa using h
  have h3 : HasDerivAt (fun s : ℝ => inner ℝ t t / 2 + s * inner ℝ t a) (inner ℝ t a) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (inner ℝ t t / 2)).add h1
    convert h using 1
    simp
  have h := h3.add h2
  convert h using 1
  simp

/-- The linear function `s ↦ ⟪t + s • a, y⟫` has derivative `⟪a, y⟫` at zero. -/
private lemma hasDerivAt_inner_linear (t a : H) (y : H) :
    HasDerivAt (fun s : ℝ => inner ℝ (t + s • a) y) (inner ℝ a y) 0 := by
  have hlin : (fun s : ℝ => inner ℝ (t + s • a) y) =
      (fun s : ℝ => inner ℝ t y + s * inner ℝ a y) := by
    funext s
    simp only [inner_add_left, real_inner_smul_left]
  rw [hlin]
  have h1 : HasDerivAt (fun s : ℝ => s * inner ℝ a y) (inner ℝ a y) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ a y)
  have h := (hasDerivAt_const (0 : ℝ) (inner ℝ t y)).add h1
  convert h using 1
  simp

/-- Derivative at zero of the Gaussian exponential test along `t + s • a`. -/
private lemma hasDerivAt_exp_prod (t a : H) {n : ℕ} (u : Fin n → H) :
    HasDerivAt (fun s : ℝ =>
        Real.exp (inner ℝ (t + s • a) (t + s • a) / 2) * ∏ i : Fin n, inner ℝ (t + s • a) (u i))
      (Real.exp (inner ℝ t t / 2) *
        (inner ℝ t a * ∏ i : Fin n, inner ℝ t (u i) +
         ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) * inner ℝ a (u i))) 0 := by
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (inner ℝ (t + s • a) (t + s • a) / 2))
      (Real.exp (inner ℝ t t / 2) * inner ℝ t a) 0 := by
    have h := (hasDerivAt_inner_quad t a).exp
    simpa using h
  have hprod : HasDerivAt (fun s : ℝ => ∏ i : Fin n, inner ℝ (t + s • a) (u i))
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) * inner ℝ a (u i)) 0 := by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun i (s : ℝ) => inner ℝ (t + s • a) (u i))
      (f' := fun i : Fin n => inner ℝ a (u i)) (x := (0 : ℝ))
      (fun i _ => hasDerivAt_inner_linear t a (u i))
    convert h using 1
    simp [smul_eq_mul]
  have h := hexp.mul hprod
  simp only [zero_smul, add_zero] at h
  convert h using 1
  simp only [mul_add, Finset.mul_sum, mul_assoc]

/-- Multiplying a Wick product, a coordinate and the Gaussian exponential is integrable. -/
private lemma integrable_wickProduct_mul_eval_mul_exp (hζ : IsIsonormal ζ P) {n : ℕ}
    (h : Fin n → H) (a t : H) :
    Integrable (fun ω ↦ wickProduct ζ h ω * ζ a ω * Real.exp (ζ t ω)) P := by
  have hWζ2 : MemLp (fun ω ↦ wickProduct ζ h ω * ζ a ω) 2 P :=
    memLp_wickProduct_mul_eval hζ h a
  have hexp2 : MemLp (fun ω ↦ Real.exp (ζ t ω)) 2 P :=
    Kallenberg.Internal.WienerChaos.GaussianTilt.exp_two hζ t
  have hpqr : ENNReal.HolderTriple 2 2 1 := inferInstance
  exact hWζ2.integrable_mul hexp2

/-- The derivative identity for the Gaussian exponential test, from the induction formula. -/
private lemma integral_wickProduct_mul_eval_mul_exp_eq (hζ : IsIsonormal ζ P) {m : ℕ}
    (u : Fin m → H) (a t : H)
    (hu : ∀ s : H, ∫ ω, wickProduct ζ u ω * Real.exp (ζ s ω) ∂P =
      Real.exp (inner ℝ s s / 2) * ∏ i : Fin m, inner ℝ s (u i)) :
    ∫ ω, wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω) ∂P =
      Real.exp (inner ℝ t t / 2) *
        (inner ℝ t a * ∏ i : Fin m, inner ℝ t (u i) +
         ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) * inner ℝ a (u i)) := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hW2 : MemLp (wickProduct ζ u) 2 P := moments hζ u (by norm_num)
  have hWζ2 : MemLp (fun ω ↦ wickProduct ζ u ω * ζ a ω) 2 P :=
    memLp_wickProduct_mul_eval hζ u a
  have hderiv := Kallenberg.Internal.WienerChaos.GaussianTilt.deriv hζ t a (wickProduct ζ u) hW2 hWζ2
  have hG := hasDerivAt_exp_prod t a u
  have hfun : (fun s : ℝ => ∫ ω, wickProduct ζ u ω * Real.exp (ζ (t + s • a) ω) ∂P) =
      (fun s : ℝ => Real.exp (inner ℝ (t + s • a) (t + s • a) / 2) *
        ∏ i : Fin m, inner ℝ (t + s • a) (u i)) := by
    funext s
    exact hu (t + s • a)
  rw [hfun] at hderiv
  exact HasDerivAt.unique hderiv hG

/-- The Gaussian exponential test formula for Wick products. -/
private lemma integral_wickProduct_mul_exp (hζ : IsIsonormal ζ P) :
    ∀ (n : ℕ) (h : Fin n → H) (t : H),
      ∫ ω, wickProduct ζ h ω * Real.exp (ζ t ω) ∂P =
        Real.exp (inner ℝ t t / 2) * ∏ i : Fin n, inner ℝ t (h i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h t
    cases n with
    | zero =>
        have hW (ω : Ω) : wickProduct ζ h ω = 1 := by
          simp [wickProduct]
        simp only [hW, Fin.prod_univ_zero, one_mul, mul_one]
        exact Kallenberg.Internal.WienerChaos.GaussianTilt.mgf hζ t
    | succ k =>
        cases k with
        | zero =>
            let a : H := h 0
            have heq := integral_wickProduct_mul_eval_mul_exp_eq hζ (Fin.elim0 : Fin 0 → H) a t
              (fun s => by
                have h0 := ih 0 (Nat.zero_lt_one) (Fin.elim0 : Fin 0 → H) s
                simpa [wickProduct_empty] using h0)
            have hrewrite : (∫ ω, wickProduct ζ h ω * Real.exp (ζ t ω) ∂P) =
                ∫ ω, wickProduct ζ (Fin.elim0 : Fin 0 → H) ω * ζ a ω * Real.exp (ζ t ω) ∂P := by
              apply integral_congr_ae
              filter_upwards with ω
              simp [wickProduct_empty, a]
            rw [hrewrite, heq]
            simp [a]
        | succ m =>
            let a : H := h 0
            let u : Fin (m + 1) → H := Fin.tail h
            have hcons : Fin.cons a u = h := Fin.cons_self_tail h
            have hsplit (ω : Ω) : wickProduct ζ h ω =
                ζ a ω * wickProduct ζ u ω -
                  ∑ i : Fin (m + 1), inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω := by
              rw [← hcons]
              exact Kallenberg.Internal.WienerChaos.WickSplit.cons ζ a u ω
            have hu : ∀ s : H, ∫ ω, wickProduct ζ u ω * Real.exp (ζ s ω) ∂P =
                Real.exp (inner ℝ s s / 2) * ∏ i : Fin (m + 1), inner ℝ s (u i) :=
              fun s => ih (m + 1) (Nat.lt_succ_self (m + 1)) u s
            have heq := integral_wickProduct_mul_eval_mul_exp_eq hζ u a t hu
            have hWsplit_exp (ω : Ω) : wickProduct ζ h ω * Real.exp (ζ t ω) =
                (wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω)) -
                  ∑ i : Fin (m + 1), inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω *
                    Real.exp (ζ t ω) := by
              rw [hsplit ω]
              rw [sub_mul, Finset.sum_mul]
              congr 1
              ring
            have hIntFirst : Integrable
                (fun ω ↦ wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω)) P :=
              integrable_wickProduct_mul_eval_mul_exp hζ u a t
            have hInt_i (i : Fin (m + 1)) : Integrable
                (fun ω ↦ inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω *
                  Real.exp (ζ t ω)) P := by
              have hW2 : MemLp (wickProduct ζ (u ∘ i.succAbove)) 2 P :=
                moments hζ (u ∘ i.succAbove) (by norm_num)
              have hexp2 : MemLp (fun ω ↦ Real.exp (ζ t ω)) 2 P :=
                Kallenberg.Internal.WienerChaos.GaussianTilt.exp_two hζ t
              have hpqr : ENNReal.HolderTriple 2 2 1 := inferInstance
              have hInt : Integrable
                  (fun ω ↦ wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω)) P :=
                hW2.integrable_mul hexp2
              have hInt' : Integrable
                  (fun ω ↦ inner ℝ a (u i) *
                    (wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω))) P :=
                hInt.const_mul (inner ℝ a (u i))
              convert hInt' using 1
              funext ω
              ring
            have hdiff_integral :
                ∫ ω, wickProduct ζ h ω * Real.exp (ζ t ω) ∂P =
                  (∫ ω, wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω) ∂P) -
                    ∑ i : Fin (m + 1), ∫ ω, inner ℝ a (u i) *
                      wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω) ∂P := by
              calc
                ∫ ω, wickProduct ζ h ω * Real.exp (ζ t ω) ∂P
                    = ∫ ω, ((wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω)) -
                        ∑ i : Fin (m + 1), inner ℝ a (u i) *
                          wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω)) ∂P := by
                          apply integral_congr_ae
                          filter_upwards with ω
                          exact hWsplit_exp ω
                _ = (∫ ω, wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω) ∂P) -
                      ∫ ω, ∑ i : Fin (m + 1), inner ℝ a (u i) *
                        wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω) ∂P := by
                          rw [integral_sub hIntFirst (integrable_finsetSum _ (fun i _ => hInt_i i))]
                _ = (∫ ω, wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω) ∂P) -
                      ∑ i : Fin (m + 1), ∫ ω, inner ℝ a (u i) *
                        wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω) ∂P := by
                          rw [integral_finsetSum _ (fun i _ => hInt_i i)]
            have hsum_eval : ∀ i : Fin (m + 1),
                ∫ ω, inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω) ∂P =
                  inner ℝ a (u i) * (Real.exp (inner ℝ t t / 2) *
                    ∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) := by
              intro i
              have hi : ∫ ω, inner ℝ a (u i) * wickProduct ζ (u ∘ i.succAbove) ω *
                  Real.exp (ζ t ω) ∂P =
                  inner ℝ a (u i) * ∫ ω, wickProduct ζ (u ∘ i.succAbove) ω *
                    Real.exp (ζ t ω) ∂P := by
                rw [← integral_const_mul]
                apply integral_congr_ae
                filter_upwards with ω
                ring
              rw [hi]
              have hsub := ih m (Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1))) (u ∘ i.succAbove) t
              rw [hsub]
              congr 2
              simpa [Function.comp] using prod_succAbove_eq_prod_erase i (fun j => inner ℝ t (u j))
            calc
              ∫ ω, wickProduct ζ h ω * Real.exp (ζ t ω) ∂P
                  = (∫ ω, wickProduct ζ u ω * ζ a ω * Real.exp (ζ t ω) ∂P) -
                      ∑ i : Fin (m + 1), ∫ ω, inner ℝ a (u i) *
                        wickProduct ζ (u ∘ i.succAbove) ω * Real.exp (ζ t ω) ∂P :=
                    hdiff_integral
              _ = Real.exp (inner ℝ t t / 2) *
                    (inner ℝ t a * ∏ i : Fin (m + 1), inner ℝ t (u i) +
                      ∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) *
                        inner ℝ a (u i)) -
                    ∑ i : Fin (m + 1), inner ℝ a (u i) *
                      (Real.exp (inner ℝ t t / 2) *
                        ∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) := by
                    rw [heq]
                    congr 1
                    apply Finset.sum_congr rfl
                    intro i _
                    exact hsum_eval i
              _ = Real.exp (inner ℝ t t / 2) *
                    (inner ℝ t a * ∏ i : Fin (m + 1), inner ℝ t (u i)) := by
                    have hsum_rewrite :
                        ∑ i : Fin (m + 1), inner ℝ a (u i) *
                          (Real.exp (inner ℝ t t / 2) *
                            ∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) =
                        Real.exp (inner ℝ t t / 2) *
                          ∑ i : Fin (m + 1), (∏ j ∈ Finset.univ.erase i, inner ℝ t (u j)) *
                            inner ℝ a (u i) := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl
                      intro i _
                      ring
                    rw [hsum_rewrite]
                    ring
              _ = Real.exp (inner ℝ t t / 2) * ∏ i : Fin (m + 2), inner ℝ t (h i) := by
                    have hprod_h : ∏ i : Fin (m + 2), inner ℝ t (h i) =
                        inner ℝ t a * ∏ i : Fin (m + 1), inner ℝ t (u i) := by
                      rw [← hcons, Fin.prod_univ_succ]
                      simp [a, u, Fin.cons_zero, Fin.cons_succ]
                    rw [hprod_h]

/-- Every nonempty Wick product of coordinates of an isonormal Gaussian process has zero integral.
-/
theorem centered (hζ : IsIsonormal ζ P) {n : ℕ} (h : Fin (n + 1) → H) :
    (∫ ω, wickProduct ζ h ω ∂P) = 0 := by
  have hprob : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have hzero : ∀ᵐ ω ∂P, ζ (0 : H) ω = 0 := by
    have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal hζ 0 0 (0 : H) (0 : H)).1
    filter_upwards [hlin] with ω hω
    simpa using hω
  have hexp_one : ∀ᵐ ω ∂P, Real.exp (ζ (0 : H) ω) = 1 := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  calc
    ∫ ω, wickProduct ζ h ω ∂P
        = ∫ ω, wickProduct ζ h ω * Real.exp (ζ (0 : H) ω) ∂P := by
          apply integral_congr_ae
          filter_upwards [hexp_one] with ω hω
          simp [hω]
    _ = Real.exp (inner ℝ 0 0 / 2) * ∏ i : Fin (n + 1), inner ℝ 0 (h i) :=
          integral_wickProduct_mul_exp hζ (n + 1) h 0
    _ = 0 := by
          simp

end Kallenberg.Internal.WienerChaos.WickMean
