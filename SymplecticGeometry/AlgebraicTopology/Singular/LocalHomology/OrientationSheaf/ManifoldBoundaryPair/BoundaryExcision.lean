/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import SymplecticGeometry.Geometry.Manifold.Instances.ManifoldBoundaryPair
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# Local homology of the boundary of a face where the face fills the manifold

Let `(Y, B)` and `(F, bF)` be topological manifolds with boundary of the same dimension `n` in a
space `X` (`TauCeti.IsManifoldBoundaryPair`), with `F ⊆ Y`, and let `W` be an open set of `X`
with `W ∩ Y ⊆ F`. Then `W ∩ bF = W ∩ B`
(`TauCeti.IsManifoldBoundaryPair.inter_eq_inter_of_isOpen`), so `V = W ∩ bF` is an open part of
both boundaries. This file shows that at every point `y` of `V`, the inclusions of `V` into `bF`
and into `B` induce isomorphisms of local homology `Hₖ(V, V ∖ {y}) ⟶ Hₖ(bF, bF ∖ {y})` and
`Hₖ(V, V ∖ {y}) ⟶ Hₖ(B, B ∖ {y})`, in every degree `k`. This is how the boundary isomorphisms of
the orientation sheaves of the two pairs are compared at a point of `V`.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `isIso_localHomologyMap_inclusion_inter`: the map of local homology induced by `V → bF` is an
  isomorphism;
* `isIso_localHomologyMap_inclusion_inter_of_inter_subset`: the map of local homology induced by
  `V → B` is an isomorphism.

Both are excision, `TauCeti.isIso_localHomologyMap_inclusion_of_mem_nhdsWithin`; the boundaries
are `T₁` spaces since they are manifolds (`TauCeti.IsManifoldBoundaryPair.boundary`,
`TauCeti.IsManifoldBoundaryPair.t1Space`), so no separation axiom is assumed.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti.IsManifoldBoundaryPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X : Type w} [TopologicalSpace X] {Y B F bF W : Set X} {n : ℤ}

/-- **Excision into the boundary of a manifold with boundary.** Let `(F, bF)` be a manifold with
boundary, `W` an open set of `X`, and `y` a point of `W ∩ bF`. Then the inclusion
`W ∩ bF → bF` induces an isomorphism `Hₖ(W ∩ bF, (W ∩ bF) ∖ {y}) ≅ Hₖ(bF, bF ∖ {y})` in every
degree `k`. -/
theorem isIso_localHomologyMap_inclusion_inter (hF : IsManifoldBoundaryPair F bF n)
    (hW : IsOpen W) (y : ↥(W ∩ bF)) (k : ℕ) :
    IsIso (localHomologyMap R (ContinuousMap.inclusion (inter_subset_right : W ∩ bF ⊆ bF))
      (ContinuousMap.preimage_inclusion_singleton inter_subset_right y).le k) := by
  have := hF.boundary.t1Space
  exact isIso_localHomologyMap_inclusion_of_mem_nhdsWithin R inter_subset_right y
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds y.property.1))
      self_mem_nhdsWithin) k

/-- **Excision into the boundary of the ambient manifold where a face fills it.** Let `(Y, B)`
and `(F, bF)` be manifolds with boundary of the same dimension `n`, with `F ⊆ Y`, let `W` be an
open set of `X` with `W ∩ Y ⊆ F`, and let `y` be a point of `W ∩ bF`. Then `W ∩ bF ⊆ B`
(`TauCeti.IsManifoldBoundaryPair.inter_eq_inter_of_isOpen`), and the inclusion `W ∩ bF → B`
induces an isomorphism `Hₖ(W ∩ bF, (W ∩ bF) ∖ {y}) ≅ Hₖ(B, B ∖ {y})` in every degree `k`. -/
theorem isIso_localHomologyMap_inclusion_inter_of_inter_subset (h : IsManifoldBoundaryPair Y B n)
    (hF : IsManifoldBoundaryPair F bF n) (hFY : F ⊆ Y) (hW : IsOpen W) (hWY : W ∩ Y ⊆ F)
    (y : ↥(W ∩ bF)) (k : ℕ) :
    IsIso (localHomologyMap R (ContinuousMap.inclusion
        ((h.inter_eq_inter_of_isOpen hF hFY hW hWY).trans_subset inter_subset_right))
      (ContinuousMap.preimage_inclusion_singleton _ y).le k) := by
  have := h.boundary.t1Space
  have hWB := h.inter_eq_inter_of_isOpen hF hFY hW hWY
  refine isIso_localHomologyMap_inclusion_of_mem_nhdsWithin R
    (hWB.trans_subset inter_subset_right) y ?_ k
  have hy : (y : X) ∈ W := y.property.1
  have : W ∩ B ∈ 𝓝[B] (y : X) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hy)) self_mem_nhdsWithin
  rwa [← hWB] at this

end TauCeti.IsManifoldBoundaryPair

end
