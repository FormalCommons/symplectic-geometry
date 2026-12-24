/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.DegreeOne
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Trivialization
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Floer data in a chart, over sets of parameters

Tau Ceti's `TauCeti.Geometry.Symplectic.Floer.Chart` reads families of almost complex structures
and Hamiltonian vector fields in the charts of a manifold `M`
(`TauCeti.Floer.almostComplexInChartAt`, `TauCeti.SmoothTwoForm.hamiltonianVectorFieldInChartAt`)
and proves their regularity. Its statements ask for regularity on the whole space of parameters,
or at every point of a set of parameters. This file gives the versions for data that are regular
only within a set of parameters, such as a family over a closed simplex, and versions at a single
point for families over a normed space of parameters, in the tangent coordinates of `M`.

## Main results

* `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp_of_contDiffOn`,
  `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp_of_contDiffOn`: a family
  reparametrized by a map `f` that is `Cⁿ` on a set `U`, read in the chart, is `Cⁿ` on every set
  of points `(q, y)` with `q ∈ U` that `(q, y) ↦ (f q, y)` maps into a set where the family read
  in the chart is `Cⁿ`. They are Tau Ceti's `TauCeti.Floer.contDiffOn_almostComplexInChartAt_comp`
  and `TauCeti.SmoothTwoForm.contDiffOn_hamiltonianVectorFieldInChartAt_comp`, whose `f` is `Cⁿ`
  everywhere, with the same proofs.
* `TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt`: on the source of
  the chart, its tangent coordinates are complex linear, from a structure of the family to that
  structure read in the chart. Tau Ceti makes the same rewrite inside the proof of
  `isComplexLinearMap_perturbedMFDeriv_iff_fderiv_extChartAt_comp_stdComplexLineImag_sub`, in
  the namespace `TauCeti.SmoothTwoForm`.
* `TauCeti.Floer.almostComplexInChartAt_extChartAt`: at a point of the source of the chart at `α`,
  the family read in the chart is the structure read in the tangent coordinates at `α`. The
  continuity statement below and the two statements on smoothness and differentiability after it
  rest on it.
* `TauCeti.Floer.continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt`: if
  the family read in the chart at `γ x₀` is continuous within a set of parameters times the chart
  target, then along maps `c` into the parameters and `γ` into `M`, continuous at `x₀`, the
  structure `J (c x)` at `γ x`, read in the tangent coordinates at `γ x₀`, is continuous at
  `x₀`. It is the counterpart for almost complex structures of Tau Ceti's
  `TauCeti.SmoothTwoForm.continuousWithinAt_hamiltonianVectorField_of_continuousOn_inChartAt`,
  whose proof it follows.
* `TauCeti.Floer.contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt`,
  `TauCeti.Floer.mdifferentiableAt_inCoordinates_of_differentiableWithinAt_almostComplexInChartAt`:
  if the family over a normed space of parameters, read in the chart at `α`, is `Cⁿ`
  (differentiable) within the parameters times the target of the chart at
  `(p₀, extChartAt I α y₀)`, then `(p, y) ↦ J p y`, read in the tangent coordinates at `α`, is
  `Cⁿ` (differentiable) at `(p₀, y₀)`. This is the form of the hypothesis on a moving structure in
  `SymplecticGeometry.StableMap.sectionDeriv_eq_sectionDeriv_add_smul_mfderiv_comp`.
* `IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn_mvfderiv`, in the
  namespace `TauCeti.SmoothTwoForm`:
  for a nondegenerate `ω` and a family of functions `K` whose differentials in the point of `M`
  are jointly `C^n` on `U × M`, within that set, the Hamiltonian vector fields read in the chart at
  `α` are `C^n` on `U × (extChartAt I α).target`. The order in the parameter is thus only that of
  the differentials. The proof adapts that of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt`, with
  `contMDiffWithinAt_hamiltonianVectorField_uncurry_of_mvfderiv_of_isInvertible` (in the namespace
  `TauCeti.SmoothTwoForm`) and
  `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn` in place of
  their versions at a point.
* `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn`:
  for a nondegenerate `ω` and a family of Hamiltonians `K` that is jointly `C^(n+1)` on `U × M`,
  within that set, the Hamiltonian vector fields read in the chart at `α` are `C^n` on
  `U × (extChartAt I α).target`. Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt` asks for
  regularity at every point of `U × M`, which for an open `U` is the same. It follows from the
  above and `ContMDiffWithinAt.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry`.
* `TauCeti.SmoothTwoForm.IsNondegenerate.tames_iff_forall_associatedBilinFormInChartAt_pos`: at a
  point of the chart target, `ω` tames the structure exactly when Tau Ceti's
  `TauCeti.SmoothTwoForm.associatedBilinFormInChartAt` is positive on nonzero vectors there. Its
  proof passes through the tangent coordinates of the chart as the proof of Tau Ceti's
  `TauCeti.SmoothTwoForm.IsNondegenerate.exists_mem_nhds_forall_mul_norm_mvfderiv_sq_le` does.
* `TauCeti.SmoothTwoForm.IsNondegenerate.isOpen_inter_setOf_tames_inChartAt`: taming is an open
  condition. On an open set of pairs of a parameter and a chart coordinate where the structures
  read in the chart are continuous, those at which `ω` tames the structure form an open set. It
  follows from the above, since positive definiteness is open
  (`TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos`).
-/

public section

open Set
open scoped Manifold Topology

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

/-- On the source of the chart at `α`, the tangent coordinates at `y` of the chart at `α` are
complex linear, from the structure `J p y` to the structure read in the chart at
`(p, extChartAt I α y)`. -/
theorem isComplexLinear_continuousLinearMapAt_almostComplexInChartAt {y : M}
    (hy : y ∈ (extChartAt I α).source) (p : P) :
    IsComplexLinear (J p y).toLinearMap
      (almostComplexInChartAt I α J (p, extChartAt I α y)).toLinearMap
      ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ y).toLinearMap :=
  isComplexLinear_of_apply fun w ↦ by
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, almostComplexInChartAt_apply,
      PartialEquiv.left_inv _ hy, Bundle.Trivialization.symmL_continuousLinearMapAt _
        (TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source hy)]

/-- At a point `y` of the source of the chart at `α`, the family read in the chart at
`(p, extChartAt I α y)` is the structure `J p y` read in the tangent coordinates at `α`. -/
theorem almostComplexInChartAt_extChartAt {y : M} (hy : y ∈ (extChartAt I α).source) (p : P) :
    almostComplexInChartAt I α J (p, extChartAt I α y) =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α y α y
        (J p y).toLinearMap.toContinuousLinearMap := by
  ext v
  rw [almostComplexInChartAt_apply, (extChartAt I α).left_inv hy,
    ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']

/-- **Continuity in tangent coordinates from continuity in a chart.** Let `c : X → P` and
`γ : X → M` be continuous at `x₀`, with `c x ∈ S` for `x` near `x₀`, and let the family `J`, read
in the chart at `γ x₀`, be continuous within `S ×ˢ (extChartAt I (γ x₀)).target` at
`(c x₀, extChartAt I (γ x₀) (γ x₀))`. Then the structure `J (c x)` at `γ x`, read in the tangent
coordinates at `γ x₀`, is continuous at `x₀`. -/
theorem continuousAt_inCoordinates_of_continuousWithinAt_almostComplexInChartAt
    [TopologicalSpace P] {X : Type*} [TopologicalSpace X] {S : Set P} {c : X → P} {γ : X → M}
    {x₀ : X}
    (hJ : ContinuousWithinAt (almostComplexInChartAt I (γ x₀) J)
      (S ×ˢ (extChartAt I (γ x₀)).target) (c x₀, extChartAt I (γ x₀) (γ x₀)))
    (hc : ContinuousAt c x₀) (hγ : ContinuousAt γ x₀) (hcS : ∀ᶠ x in 𝓝 x₀, c x ∈ S) :
    ContinuousAt (fun x ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
      (γ x₀) (γ x) (γ x₀) (γ x) (J (c x) (γ x)).toLinearMap.toContinuousLinearMap) x₀ := by
  have hsrc : ∀ᶠ x in 𝓝 x₀, γ x ∈ (extChartAt I (γ x₀)).source :=
    hγ.preimage_mem_nhds (extChartAt_source_mem_nhds (γ x₀))
  -- The reading in the chart at `(c x, extChartAt I (γ x₀) (γ x))` is continuous at `x₀` ...
  have hcont : ContinuousAt (fun x ↦ almostComplexInChartAt I (γ x₀) J
      (c x, extChartAt I (γ x₀) (γ x))) x₀ :=
    (continuousWithinAt_univ _ _).1 <| ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin
      (f := fun x ↦ (c x, extChartAt I (γ x₀) (γ x))) hJ
      (hc.prodMk ((continuousAt_extChartAt (γ x₀)).comp hγ)).continuousWithinAt
      (by
        rw [nhdsWithin_univ]
        filter_upwards [hcS, hsrc] with x hxS hx
        exact ⟨hxS, (extChartAt I (γ x₀)).map_source hx⟩)
  -- ... and near `x₀`, where `γ x` lies in the chart, it is the structure in tangent coordinates.
  refine hcont.congr ?_
  filter_upwards [hsrc] with x hx
  exact almostComplexInChartAt_extChartAt hx (c x)

/-- **Smoothness in tangent coordinates from smoothness in a chart.** Let `y₀` lie in the source of
the chart at `α`, and let the family `J`, over a normed space of parameters, read in the chart at
`α`, be `Cⁿ` at `(p₀, extChartAt I α y₀)` within the parameters times the target of the chart.
Then the structure `J p` at `y`, read in the tangent coordinates at `α`, is `Cⁿ` in `(p, y)` at
`(p₀, y₀)`. Asking for regularity only within the target of the chart lets `M` have a boundary. -/
theorem contMDiffAt_inCoordinates_of_contDiffWithinAt_almostComplexInChartAt
    [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ∞} {p₀ : P} {y₀ : M}
    (hy₀ : y₀ ∈ (extChartAt I α).source)
    (hJ : ContDiffWithinAt ℝ n (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target)
      (p₀, extChartAt I α y₀)) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, E →L[ℝ] E) n
      (fun x : P × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α
        x.2 α x.2 (J x.1 x.2).toLinearMap.toContinuousLinearMap) (p₀, y₀) := by
  have : IsManifold I n M := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)
  have hext : ContMDiffAt I 𝓘(ℝ, E) n (extChartAt I α) y₀ :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])
  have hsrc : univ ×ˢ (extChartAt I α).source ∈ 𝓝 (p₀, y₀) :=
    prod_mem_nhds Filter.univ_mem (extChartAt_source_mem_nhds' hy₀)
  -- On the parameters times the source of the chart, `(p, y) ↦ (p, extChartAt I α y)` maps into
  -- the set within which the family read in the chart is `Cⁿ`.
  refine ((hJ.comp_contMDiffWithinAt (f := fun x : P × M ↦ (x.1, extChartAt I α x.2))
    (contMDiffAt_fst.prodMk_space (hext.comp (p₀, y₀) contMDiffAt_snd)).contMDiffWithinAt
    fun x (hx : x ∈ univ ×ˢ (extChartAt I α).source) ↦
      mk_mem_prod (mem_univ _) ((extChartAt I α).map_source hx.2)).contMDiffAt
    hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with x hx
  exact (almostComplexInChartAt_extChartAt hx.2 x.1).symm

/-- **Differentiability in tangent coordinates from differentiability in a chart.** Let `y₀` lie
in the source of the chart at `α`, and let the family `J`, over a normed space of parameters, read
in the chart at `α`, be differentiable at `(p₀, extChartAt I α y₀)` within the parameters times the
target of the chart. Then the structure `J p` at `y`, read in the tangent coordinates at `α`, is
differentiable in `(p, y)` at `(p₀, y₀)`. Asking for regularity only within the target of the
chart lets `M` have a boundary. -/
theorem mdifferentiableAt_inCoordinates_of_differentiableWithinAt_almostComplexInChartAt
    [NormedAddCommGroup P] [NormedSpace ℝ P] {p₀ : P} {y₀ : M}
    (hy₀ : y₀ ∈ (extChartAt I α).source)
    (hJ : DifferentiableWithinAt ℝ (almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target) (p₀, extChartAt I α y₀)) :
    MDifferentiableAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, E →L[ℝ] E)
      (fun x : P × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) α
        x.2 α x.2 (J x.1 x.2).toLinearMap.toContinuousLinearMap) (p₀, y₀) := by
  have hext : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I α) y₀ :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  have hsrc : univ ×ˢ (extChartAt I α).source ∈ 𝓝 (p₀, y₀) :=
    prod_mem_nhds Filter.univ_mem (extChartAt_source_mem_nhds' hy₀)
  -- On the parameters times the source of the chart, `(p, y) ↦ (p, extChartAt I α y)` maps into
  -- the set within which the family read in the chart is differentiable.
  refine ((hJ.comp_mdifferentiableWithinAt (f := fun x : P × M ↦ (x.1, extChartAt I α x.2))
    (mdifferentiableAt_fst.prodMk_space
      (hext.comp (p₀, y₀) mdifferentiableAt_snd)).mdifferentiableWithinAt
    fun x (hx : x ∈ univ ×ˢ (extChartAt I α).source) ↦
      mk_mem_prod (mem_univ _) ((extChartAt I α).map_source hx.2)).mdifferentiableAt
    hsrc).congr_of_eventuallyEq ?_
  filter_upwards [hsrc] with x hx
  exact (almostComplexInChartAt_extChartAt hx.2 x.1).symm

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

/-- **The Hamiltonian vector field in a chart is smooth over a set of parameters, from the
regularity of the differentials.** For a nondegenerate two-form `ω` and a family of functions
`K(z)` on `M`, depending on a point `z` of a normed space `Q`, whose differentials
`(z, x) ↦ d(K z)_x` in the point of `M`, as a map into the bundle of linear maps
`TangentSpace I x →L[ℝ] ℝ`, are jointly `C^n` on `U × M` for a set `U ⊆ Q`, the Hamiltonian vector
field of `K` read in the chart at `α` is `C^n` on `U × (extChartAt I α).target`. Only these
differentials enter: `K` need not be more regular in `z` than they are. -/
theorem IsNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn_mvfderiv
    (hω : ω.IsNondegenerate) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {U : Set Q}
    {K : Q → M → ℝ} {n : ℕ∞}
    (hK : ContMDiffOn (𝓘(ℝ, Q).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun q : Q × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) q.2 (mvfderiv I (K q.1) q.2)) (U ×ˢ univ))
    (α : M) :
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) := by
  have hbase {w : E} (hw : w ∈ (extChartAt I α).target) :
      (extChartAt I α).symm w ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa using (extChartAt I α).map_target hw
  -- The Hamiltonian vector fields form a section of the tangent bundle which is `C^n` on `U × M`,
  -- and in the trivialization at `α` it is the vector field in tangent coordinates.
  refine (Manifold.contDiffOn_trivializationAt_extChartAt_symm_prod_of_contMDiffOn
    (V := TangentSpace I) (σ := fun z ↦ ω.hamiltonianVectorField (K z)) (fun _ ↦ hbase)
    fun p hp ↦ contMDiffWithinAt_hamiltonianVectorField_uncurry_of_mvfderiv_of_isInvertible
      (by exact_mod_cast le_top) (hω.isInvertible_flat p.2) (hK p hp)).congr fun p hp ↦ ?_
  rw [hamiltonianVectorFieldInChartAt_apply]
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (hbase hp.2) _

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
    ContDiffOn ℝ n (ω.hamiltonianVectorFieldInChartAt α K) (U ×ˢ (extChartAt I α).target) :=
  hω.contDiffOn_hamiltonianVectorFieldInChartAt_of_contMDiffOn_mvfderiv
    (fun p hp ↦ ContMDiffWithinAt.contMDiffWithinAt_totalSpaceMk_mvfderiv_uncurry (hK p hp) hp.1)
    α

/-- **Taming read in a chart.** At a point `y` of the chart target at `α`, the structure `J(z, x)`
at `x = (extChartAt I α).symm y` is tamed by `ω_x` if and only if the form `ω(·, J ·)` read in the
chart is positive at `(z, y)` on every nonzero vector. -/
theorem IsNondegenerate.tames_iff_forall_associatedBilinFormInChartAt_pos
    (hω : ω.IsNondegenerate) {P : Type*}
    (J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)) (z : P) {y : E}
    (hy : y ∈ (extChartAt I α).target) :
    (hω.symplecticFormAt ((extChartAt I α).symm y)).Tames (J z ((extChartAt I α).symm y)) ↔
      ∀ a, a ≠ 0 → 0 < ω.associatedBilinFormInChartAt α J (z, y) a a := by
  set T := trivializationAt E (TangentSpace I) α
  have hx : (extChartAt I α).symm y ∈ T.baseSet :=
    TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hy
  simp only [ω.associatedBilinFormInChartAt_apply J z hy, ← hω.symplecticFormAt_apply]
  -- The tangent coordinates of the chart at `x` are a linear isomorphism.
  refine ⟨fun h a ha ↦ h _ fun h0 ↦ ha ?_, fun h v hv ↦ ?_⟩
  · have h1 := congrArg (T.continuousLinearMapAt ℝ ((extChartAt I α).symm y)) h0
    rwa [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx, map_zero] at h1
  · have := h (T.continuousLinearMapAt ℝ _ v) fun h0 ↦ hv ?_
    · rwa [Bundle.Trivialization.symmL_continuousLinearMapAt _ hx] at this
    · have h1 := congrArg (T.symmL ℝ ((extChartAt I α).symm y)) h0
      rwa [Bundle.Trivialization.symmL_continuousLinearMapAt _ hx, map_zero] at h1

/-- **Taming is open in a chart.** Let the structures `J(z, x)`, read in the chart at `α`, be
continuous on an open set `S` of pairs `(z, y)` of a parameter and a point of the chart target.
Then the pairs of `S` at which `J(z, x)` is tamed by `ω_x`, at the point
`x = (extChartAt I α).symm y`, form an open set. -/
theorem IsNondegenerate.isOpen_inter_setOf_tames_inChartAt (hω : ω.IsNondegenerate) {P : Type*}
    [TopologicalSpace P] {J : P → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {S : Set (P × E)} (hS : IsOpen S) (hSt : ∀ p ∈ S, p.2 ∈ (extChartAt I α).target)
    (hJ : ContinuousOn (Floer.almostComplexInChartAt I α J) S) :
    IsOpen (S ∩ {p | (hω.symplecticFormAt ((extChartAt I α).symm p.2)).Tames
      (J p.1 ((extChartAt I α).symm p.2))}) := by
  -- Taming at `x` is positivity of the form `ω(·, J ·)` read in the chart, which is continuous.
  convert (continuousOn_associatedBilinFormInChartAt (ω := ω) hSt hJ).isOpen_inter_preimage hS
    isOpen_setOf_forall_bilinear_apply_self_pos using 1
  ext ⟨z, y⟩
  exact and_congr_right fun hp ↦
    hω.tames_iff_forall_associatedBilinFormInChartAt_pos J z (hSt _ hp)

end SmoothTwoForm

end TauCeti

end
