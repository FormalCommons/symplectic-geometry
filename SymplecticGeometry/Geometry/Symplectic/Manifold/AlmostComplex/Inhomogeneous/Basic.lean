/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Domain-dependent hom sections at a fixed point of the domain

Tau Ceti's `TauCeti.DomainDependentHomSection I M IP P n` are `Cⁿ` sections over a product
`P × M` of the bundle of real-linear maps `T_x P → T_y M`. This file reads such a section at a
fixed point `x : P`, as a function of `y : M`:

* `TauCeti.DomainDependentHomSection.contMDiffOn_continuousLinearMapAt_comp_tangentHom`: read
  in the trivialization of the tangent bundle of `M` at `y₀`, the map
  `y ↦ T_{y₀}(y) ∘ A (x, y)` is `Cⁿ` on the chart source at `y₀`, where the trivialization is
  the derivative of the extended chart (`TangentBundle.continuousLinearMapAt_trivializationAt`).

It is Tau Ceti's `TauCeti.DomainDependentHomSection.contMDiffOn_inCoordinates` restricted to
`{x} × M`, with the trivialization of the domain's tangent bundle at `x` undone.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.DomainDependentHomSection

variable {E H M EP HP P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] {n : ℕ∞}

/-- A `Cⁿ` section `A` over `P × M` of the bundle of linear maps `T_x P → T_y M`, at a fixed
point `x` of `P` and read in the trivialization of the tangent bundle of `M` at `y₀`, is `Cⁿ` on
the chart source at `y₀`. On that set the trivialization is the derivative of the extended chart
at `y₀` (`TangentBundle.continuousLinearMapAt_trivializationAt`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (A : DomainDependentHomSection I M IP P n) (x : P) (y₀ : M) :
    ContMDiffOn (M' := EP →L[ℝ] E) I 𝓘(ℝ, EP →L[ℝ] E) n
      (fun y : M ↦ ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y).comp
        (A.tangentHom (x, y)))
      (chartAt H y₀).source := by
  -- The reading in the trivializations at `x` and `y₀`, followed by the trivialization at `x`
  -- on the domain, which undoes its inverse there.
  have h := ((A.contMDiffOn_inCoordinates x y₀).comp (contMDiffOn_const.prodMk contMDiffOn_id)
    fun y hy ↦ ⟨mem_chart_source HP x, hy⟩).clm_comp (F₂ := EP)
      (contMDiffOn_const (M' := EP →L[ℝ] EP)
        (c := (trivializationAt EP (TangentSpace IP) x).continuousLinearMapAt ℝ x))
  refine h.congr fun y _ ↦ ?_
  ext v
  -- Both sides are `T (A (x, y) w)`, with `w = v` on the left and `w` the image of `v` under the
  -- trivialization at `x` and its inverse on the right.
  exact (congrArg ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y)
    (tangentHom_apply A (x, y) v)).trans
    (congrArg ((trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y)
      (congrArg (A (x, y)) (Trivialization.symmL_continuousLinearMapAt _
        (FiberBundle.mem_baseSet_trivializationAt' x) v)).symm)

end TauCeti.DomainDependentHomSection

end
