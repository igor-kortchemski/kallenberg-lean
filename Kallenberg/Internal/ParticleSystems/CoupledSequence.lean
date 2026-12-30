/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
-- `import all` for the private `measurable_infinitePi_kernel`
import all Kallenberg.Internal.PointProcesses.TransformKernelConstruction

/-! # Auxiliary results: One extension for all Poisson samples

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v

namespace Kallenberg.Internal.ParticleSystems.CoupledSequence

/-- Given a sequence of random measures `D n` under `P`, there is a single probability space `Ω'`
with a measure-preserving surjection `π : Ω' → Ω` on which, for every `n`, a Cox process directed
by `D n ∘ π` exists. -/
theorem extend {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {D : ℕ → Ω → Measure S}
    (hd : ∀ n, IsRandomMeasure (D n) P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (Q : Measure Ω') (π : Ω' → Ω)
      (Z : ℕ → Ω' → Measure S),
      IsProbabilityMeasure Q ∧ MeasurePreserving π Q P ∧ Function.Surjective π ∧
        ∀ n, IsCoxProcess (Z n) (fun ω ↦ D n (π ω)) Q := by
  have hpoisson : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let Ω' : Type (max u v) := Ω × (ℕ → Measure S)
  let K : Kernel Ω (ℕ → Measure S) :=
    { toFun := fun ω => Measure.infinitePi (fun n => poissonKernel S (D n ω))
      measurable' := by
        have hD : Measurable (fun ω : Ω => fun n : ℕ => D n ω) :=
          measurable_pi_iff.2 (fun n => (hd n).measurable)
        exact (Kallenberg.Internal.PointProcesses.measurable_infinitePi_kernel
          (ν := poissonKernel S) (ι := ℕ)).comp hD }
  have hKmarkov : IsMarkovKernel K := ⟨fun ω => by
    change IsProbabilityMeasure (Measure.infinitePi (fun n : ℕ => poissonKernel S (D n ω)))
    infer_instance⟩
  let Q : Measure Ω' := P ⊗ₘ K
  let π : Ω' → Ω := Prod.fst
  let Z : ℕ → Ω' → Measure S := fun n ω => ω.2 n
  have hQ : IsProbabilityMeasure Q := inferInstance
  have hπ : MeasurePreserving π Q P := by
    refine ⟨measurable_fst, ?_⟩
    simpa [Measure.fst] using Measure.fst_compProd P K
  have hπsurj : Function.Surjective π := fun ω => ⟨(ω, fun _ => 0), rfl⟩
  refine ⟨Ω', inferInstance, Q, π, Z, hQ, hπ, hπsurj, ?_⟩
  intro n
  have hfst : Q.map Prod.fst = P := hπ.map_eq
  have hbase : HasCondDistrib (Prod.snd : Ω' → ℕ → Measure S) (Prod.fst : Ω' → Ω) K Q := by
    change HasLaw (fun z : Ω' => (Prod.fst z, Prod.snd z)) ((Q.map Prod.fst) ⊗ₘ K) Q
    have hid : (fun z : Ω' => (Prod.fst z, Prod.snd z)) = id := rfl
    have hm : Measurable (fun z : Ω' => (Prod.fst z, Prod.snd z)) := hid ▸ measurable_id
    refine ⟨hm.aemeasurable, ?_⟩
    rw [hid, Measure.map_id, hfst]
  have hKmap : K.map (Function.eval n) = (poissonKernel S).comap (D n) (hd n).measurable := by
    refine Kernel.ext fun ω => ?_
    rw [Kernel.map_apply K (measurable_pi_apply n), Kernel.comap_apply]
    exact Measure.infinitePi_map_eval (fun m : ℕ => poissonKernel S (D m ω)) n
  have hcoord : HasCondDistrib (fun z : Ω' => z.2 n) Prod.fst
      ((poissonKernel S).comap (D n) (hd n).measurable) Q := by
    rw [← hKmap]
    exact hbase.comp_left (measurable_pi_apply n)
  have hcond : HasCondDistrib (fun z : Ω' => z.2 n) (fun z : Ω' => D n z.1) (poissonKernel S) Q := by
    have hcomp := hcoord.comp_right (f := D n) (hf := (hd n).measurable) (Z := Prod.fst)
    simpa [Function.comp_def] using hcomp
  refine ⟨?_, ?_, hcond⟩
  · refine ⟨(hd n).measurable.comp measurable_fst, ?_⟩
    exact hπ.quasiMeasurePreserving.ae (hd n).ae_isBoundedlyFinite
  · exact (measurable_pi_apply n).comp measurable_snd

end Kallenberg.Internal.ParticleSystems.CoupledSequence
