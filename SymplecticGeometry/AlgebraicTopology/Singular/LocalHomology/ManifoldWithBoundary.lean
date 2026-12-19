/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.HomotopyKSheaf
import SymplecticGeometry.Geometry.Manifold.Instances.FunctionalHalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Closed
import TauCeti.AlgebraicTopology.Singular.LocalHomology.HalfSpace
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
import TauCeti.Geometry.Manifold.Boundary.Charts

/-!
# Local homology of a manifold with boundary along closed sets

Let `M` be a Hausdorff `m`-manifold with boundary, modelled on Mathlib's `EuclideanHalfSpace m`.
This file bounds the local homology of `M` along a closed subset, compact or not, and the
cohomology of the K-presheaves of relative chains of `M` that it controls.

Tau Ceti states its bounds for charts in a half-space `{x : E | 0 ≤ f x}`. The proofs read the
charts of `M` there through `SymplecticGeometry.chartedSpaceHalfSpace`, as a local instance.

## Main results

* `SymplecticGeometry.isZero_localHomology_of_isClosed_euclideanHalfSpace`: for a closed
  `Z ⊆ M`, `Hₖ(M, M ∖ Z)` vanishes for `k > m + 1`, with coefficients in a module. It is Tau
  Ceti's `TauCeti.isZero_localHomology_of_isClosed` with
  `TauCeti.isZero_localHomology_of_isCompact_halfSpace` in the charts `chartedSpaceHalfSpace`.
* `SymplecticGeometry.exactAt_localChainKPresheaf_obj_of_isClosed`: for `M` of dimension
  `n + 1` and a monotone map `Z` from the compact subsets of a space `Y` to the subsets of `M`,
  the cohomology of `K ↦ C_(n + 1 - •)(M, M ∖ Z K)` (Tau Ceti's `TauCeti.localChainKPresheaf`)
  vanishes in degrees `≤ -2` on every `K` with `Z K` closed, through Tau Ceti's
  `TauCeti.localChainComplex_extend_exactAt_iff`.
* `SymplecticGeometry.isZero_localHomology_singleton_of_mem_boundary`: at a point of `∂M`,
  `Hₖ(M, M ∖ {x})` vanishes in every degree, with coefficients in any abelian category with
  coproducts. It is Tau Ceti's
  `TauCeti.isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero` in the chart at `x`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.6, where such bounds make the K-presheaves
  of relative chains pure.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TauCeti
open scoped Manifold

universe w

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M] [T2Space M] {Λ : Type w} [Ring Λ]
  (R : ModuleCat.{w} Λ)

attribute [local instance] chartedSpaceHalfSpace in
/-- **Local homology of a manifold with boundary along closed sets vanishes above one more than
its dimension.** For a Hausdorff `m`-manifold with boundary `M` and a closed `Z ⊆ M`, compact or
not, `Hₖ(M, M ∖ Z)` vanishes for `k > m + 1`, with coefficients in a module. -/
theorem isZero_localHomology_of_isClosed_euclideanHalfSpace {m : ℕ} [NeZero m]
    [ChartedSpace (EuclideanHalfSpace m) M] {Z : Set M} (hZ : IsClosed Z)
    {k : ℕ} (hk : m + 1 < k) : IsZero (localHomology R Z k) :=
  have := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ m) (M := M)
  isZero_localHomology_of_isClosed (n := m) R
    (fun _ hK _ hk ↦ isZero_localHomology_of_isCompact_halfSpace R
      (euclideanHalfSpaceFunctional_ne_zero m) (by simp) hK hk) hZ hk

/-- For a Hausdorff `(n + 1)`-manifold with boundary `M`, coefficients in a module and a monotone
map `Z` from the compact subsets of a space `Y` to the subsets of `M`, the cohomology of
`K ↦ C_(n + 1 - •)(M, M ∖ Z K)` vanishes in degrees `≤ -2` on every `K` with `Z K` closed, since
`Hₖ(M, M ∖ Z K)` then vanishes for `k > n + 2`
(`isZero_localHomology_of_isClosed_euclideanHalfSpace`). -/
theorem exactAt_localChainKPresheaf_obj_of_isClosed {n : ℕ}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {Y : TopCat.{w}} (Z : Compacts Y →o Set M)
    (K : (Compacts Y)ᵒᵖ) (hZ : IsClosed (Z K.unop)) {i : ℤ} (hi : i ≤ -2) :
    ((localChainKPresheaf R Z (n + 1)).obj K).ExactAt i :=
  (localChainComplex_extend_exactAt_iff R _ _ _).2 fun _ hk ↦
    isZero_localHomology_of_isClosed_euclideanHalfSpace (m := n + 1) R hZ (by omega)

section

universe v u

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (A : C)

attribute [local instance] chartedSpaceHalfSpace in
/-- **The local homology of a manifold with boundary vanishes at a boundary point.** For a
Hausdorff `(n + 1)`-manifold with boundary `M` and a point `x ∈ ∂M`, `Hₖ(M, M ∖ {x})` vanishes
in every degree `k`, with coefficients in an object of an abelian category with coproducts: the
chart at `x` sends `x` to the boundary hyperplane of the half-space. -/
theorem isZero_localHomology_singleton_of_mem_boundary {n : ℕ}
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] {x : M} (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
    (k : ℕ) :
    IsZero (localHomology A {x} k) :=
  isZero_localHomology_singleton_of_mem_source_halfSpace_of_eq_zero A (chartAt _ x)
    (euclideanHalfSpaceFunctional_ne_zero (n + 1)) (mem_chart_source _ _)
    (by simpa using (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
      (mem_chart_source (EuclideanHalfSpace (n + 1)) x)).1 hx) k

end

end SymplecticGeometry

end
