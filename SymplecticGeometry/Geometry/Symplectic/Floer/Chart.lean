/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Floer data in a chart, over sets of parameters

Tau Ceti's `TauCeti.Geometry.Symplectic.Floer.Chart` reads families of almost complex structures
and Hamiltonian vector fields in the charts of a manifold `M`
(`TauCeti.Floer.almostComplexInChartAt`, `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt`)
and proves their regularity. Its statements ask for regularity on the whole space of parameters,
or at every point of a set of parameters. This file gives the versions for data that are regular
only within a set of parameters, such as a family over a closed simplex.

## Main results

* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn`: a family
  reparametrized by a map `f` that is `Cⁿ` on a set `U`, read in the chart, is `Cⁿ` on every set
  of points `(q, y)` with `q ∈ U` that `(q, y) ↦ (f q, y)` maps into a set where the family read
  in the chart is `Cⁿ`. They are Tau Ceti's `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp`
  and `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp`, whose `f` is `Cⁿ`
  everywhere, with the same proofs.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn`:
  for a nondegenerate `ω` and a family of Hamiltonians `K` that is jointly `C^(n+1)` on `U × M`,
  within that set, the Hamiltonian vector fields read in the chart at `α` are `C^n` on
  `U × (extChartAt I α).target`. Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt` asks for
  regularity at every point of `U × M`, which for an open `U` is the same. The proof adapts Tau
  Ceti's, with `contMDiffWithinAt_hamiltonianVectorField_uncurry` (in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`) and
  `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn` in place of
  their versions at a point.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

namespace Floer

variable {α : M} {P : Type*} {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- A family of structures reparametrized by a map `f` of the parameter that is `Cⁿ` on a set `U`,
read in the chart, is `Cⁿ` on every set `S` of points `(q, y)` with `q ∈ U` that
`(q, y) ↦ (f q, y)` maps into a set `T` where the family read in the chart is `Cⁿ`. -/
theorem contDiffOn_almostComplexInChartAt_comp_of_contDiffOn {Q : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : WithTop ℕ∞} {f : Q → P}
    {U : Set Q} {S : Set (Q × E)} {T : Set (P × E)}
    (hJ : ContDiffOn ℝ n (almostComplexInChartAt I α J) T) (hf : ContDiffOn ℝ n f U)
    (hSU : MapsTo Prod.fst S U) (hS : MapsTo (fun q : Q × E ↦ (f q.1, q.2)) S T) :
    ContDiffOn ℝ n (almostComplexInChartAt I α fun q ↦ J (f q)) S :=
  (hJ.comp ((hf.comp contDiff_fst.contDiffOn hSU).prodMk contDiff_snd.contDiffOn) hS).congr
    fun p _ ↦ almostComplexInChartAt_comp f p

end Floer

namespace SmoothTwoForm

variable {ω : SmoothTwoForm I M} {α : M}

omit [FiniteDimensional ℝ E] in
/-- The Hamiltonian vector field of a family of Hamiltonians reparametrized by a map `f` of the
parameter that is `Cⁿ` on a set `U`, read in the chart, is `Cⁿ` on every set `S` of points
`(q, y)` with `q ∈ U` that `(q, y) ↦ (f q, y)` maps into a set `T` where that of the family read in
the chart is `Cⁿ`. -/
theorem contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : WithTop ℕ∞} {K : P → M → ℝ} {f : Q → P} {U : Set Q} {S : Set (Q × E)} {T : Set (P × E)}
    (hX : ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) T) (hf : ContDiffOn ℝ n f U)
    (hSU : MapsTo Prod.fst S U) (hS : MapsTo (fun q : Q × E ↦ (f q.1, q.2)) S T) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α fun q ↦ K (f q)) S :=
  (hX.comp ((hf.comp contDiff_fst.contDiffOn hSU).prodMk contDiff_snd.contDiffOn) hS).congr
    fun p _ ↦ ω.hamiltonianVectorFieldInChartAt_comp α K f p

/-- **The Hamiltonian vector field in a chart is smooth over a set of parameters.** For a
nondegenerate two-form `ω` and a family of Hamiltonians `K(z)`, depending on a point `z` of a normed
space `Q`, which is jointly `C^(n+1)` on `U × M` for a set `U ⊆ Q`, the Hamiltonian vector field of
`K` read in the chart at `α` is `C^n` on `U × (extChartAt I α).target`. The set `U` need not be
open. -/
theorem IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn
    (hω : ω.IsNondegenerate) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}
    {K : Q → M → ℝ} {n : ℕ∞}
    (hK : ContMDiffOn (𝓘(ℝ, Q).prod I) 𝓘(ℝ) (n + 1) (Function.uncurry K) (U ×ˢ univ))
    (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) := by
  have hbase {w : E} (hw : w ∈ (extChartAt I α).target) :
      (extChartAt I α).symm w ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa using (extChartAt I α).map_target hw
  -- The Hamiltonian vector fields form a section of the tangent bundle which is `C^n` on `U × M`,
  -- and in the trivialization at `α` it is the vector field in tangent coordinates.
  refine (Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn
    (V := TangentSpace I) (σ := fun z ↦ ω.hamiltonianVectorField (K z)) (fun _ ↦ hbase)
    fun p hp ↦ hω.contMDiffWithinAt_hamiltonianVectorField_uncurry (n := n)
      (by exact_mod_cast le_top) (hK p hp) hp.1).congr fun p hp ↦ ?_
  rw [hamiltonianVectorFieldInChartAt_apply]
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (hbase hp.2) _

end SmoothTwoForm

end TauCeti

end
