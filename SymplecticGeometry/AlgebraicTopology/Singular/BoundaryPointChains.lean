/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.StratifiedChains.Basic
public import SymplecticGeometry.Algebra.Homology.HomotopyCofiber.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.ChainComplexFunctor
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldBoundaryPair
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair

/-!
# Homology of the homotopy cofiber at a boundary point

Suppose that `M` is, as a whole, a `d`-dimensional topological manifold with boundary `B`, as in
`TauCeti.IsManifoldBoundaryPair univ B d`, and let `p ∈ B`. The map of relative chains
`SymplecticGeometry.boundaryPointChainsMap p B R : C(B, B \ {p}) ⟶ C(M, M \ {p})`, with
coefficients in an object `R` of an abelian category, is the map whose homotopy cofiber is the
target of `SymplecticGeometry.stratifiedChainsToHomotopyCofiber`. This file computes the homology
of that homotopy cofiber: it is isomorphic to `R` in degree `d`
(`SymplecticGeometry.nonempty_homology_homotopyCofiber_boundaryPointChainsMap_iso`) and vanishes in
the other degrees (`SymplecticGeometry.isZero_homology_homotopyCofiber_boundaryPointChainsMap`).

* The relative chains of `(M, M \ {p})` are acyclic, since the local homology of `M` vanishes at
  a point of the boundary
  (`TauCeti.IsManifoldBoundaryPair.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem`).
* The homology of the cone of a map with acyclic target is that of its source shifted up by one
  (`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`); here the source is the chains of
  `(B, B \ {p})`, and the isomorphism in degree `k + 1` is
  `SymplecticGeometry.homotopyCofiberBoundaryPointChainsMapHomologyIso`.
* The boundary `B` is a manifold of dimension `d - 1` with empty boundary
  (`TauCeti.IsManifoldBoundaryPair.boundary`), so the homology of `(B, B \ {p})` is `R` in degree
  `d - 1` and zero elsewhere.

At a point `p ∉ B`, the corresponding computation is that of the local homology of `M` itself,
given by `TauCeti.IsManifoldBoundaryPair.nonempty_singularHomology_ofInclusion_iso_of_notMem`
and its companions applied to `(univ, B)`: they compute the homology of the pair
`(univ, univ ∩ {p}ᶜ)` of subsets of `M`, which is `(M, M \ {p})` through Tau Ceti's
`TopPair.ofInclusionIsoOfSubset`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), proof of Proposition 6.2.3][Pardon2016]
-/

public section

noncomputable section

open CategoryTheory Limits Set

universe w v u

namespace SymplecticGeometry

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] (R : C)
  {M : Type w} [TopologicalSpace M] {p : M} {B : Set M} {d : ℤ}

variable (p B)

/-- At a point `p` of the boundary `B` of a topological manifold `M`, the relative chains of
`(M, M \ {p})`, the target of `boundaryPointChainsMap p B R`, are acyclic. This is
`TauCeti.IsManifoldBoundaryPair.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem`,
stated for the chain complex functor. -/
theorem acyclic_singularChainComplexFunctor_ofSubset_compl_singleton_of_mem
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : p ∈ B) :
    (((TopPair.singularChainComplexFunctor C).obj R).obj
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of M)))).Acyclic := by
  rw [TopPair.singularChainComplexFunctor_obj_obj]
  exact hM.acyclic_singularChainComplex_ofSubset_compl_singleton_of_mem R hp

/-- **The homology of the homotopy cofiber at a boundary point, in positive degrees.** If the space
`M` is a topological manifold with boundary `B` and `p ∈ B`, the homology in degree `k + 1` of the
homotopy cofiber of `boundaryPointChainsMap p B R : C(B, B \ {p}) ⟶ C(M, M \ {p})` is isomorphic to
the relative homology of `(B, B \ {p})` in degree `k`. -/
def homotopyCofiberBoundaryPointChainsMapHomologyIso
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : p ∈ B) (k : ℕ) :
    (HomologicalComplex.homotopyCofiber (boundaryPointChainsMap p B R)).homology (k + 1) ≅
      (boundaryPointPair p B).singularHomology R k :=
  HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic _ (fun j ↦ ⟨j + 1, rfl⟩)
    (acyclic_singularChainComplexFunctor_ofSubset_compl_singleton_of_mem R p B hM hp) (k + 1) k
      rfl ≪≫
    TopPair.singularChainComplexFunctorHomologyIso _ R k

/-- The isomorphism `homotopyCofiberBoundaryPointChainsMapHomologyIso` is
`HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic`, the chains of `(M, M \ {p})` being
acyclic, followed by `TopPair.singularChainComplexFunctorHomologyIso`. -/
theorem homotopyCofiberBoundaryPointChainsMapHomologyIso_hom
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : p ∈ B) (k : ℕ) :
    (homotopyCofiberBoundaryPointChainsMapHomologyIso R p B hM hp k).hom =
      (HomologicalComplex.homotopyCofiber.homologyIsoOfAcyclic _ (fun j ↦ ⟨j + 1, rfl⟩)
        (acyclic_singularChainComplexFunctor_ofSubset_compl_singleton_of_mem R p B hM hp)
          (k + 1) k rfl).hom ≫
        (TopPair.singularChainComplexFunctorHomologyIso _ R k).hom :=
  (rfl)

/-- **The homology of the homotopy cofiber at a boundary point vanishes outside the dimension.**
If the space `M` is a `d`-dimensional topological manifold with boundary `B` and `p ∈ B`, the
homology of the homotopy cofiber of `boundaryPointChainsMap p B R` vanishes in degrees `n ≠ d`. -/
theorem isZero_homology_homotopyCofiber_boundaryPointChainsMap
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : p ∈ B) {n : ℕ}
    (hn : (n : ℤ) ≠ d) :
    IsZero ((HomologicalComplex.homotopyCofiber (boundaryPointChainsMap p B R)).homology n) := by
  rcases n with _ | k
  · exact HomologicalComplex.homotopyCofiber.isZero_homology_of_acyclic_of_not_rel _
      (fun j ↦ ⟨j + 1, rfl⟩)
      (acyclic_singularChainComplexFunctor_ofSubset_compl_singleton_of_mem R p B hM hp) 0
      (by simp)
  · exact (hM.boundary.isZero_singularHomology_ofInclusion_of_notMem R hp (notMem_empty p)
      (by push_cast at hn ⊢; omega)).of_iso
      (homotopyCofiberBoundaryPointChainsMapHomologyIso R p B hM hp k)

/-- **The homology of the homotopy cofiber at a boundary point in the dimension.** If the space
`M` is a `d`-dimensional topological manifold with boundary `B` and `p ∈ B`, the homology in degree
`d` of the homotopy cofiber of `boundaryPointChainsMap p B R` is isomorphic to `R`. -/
theorem nonempty_homology_homotopyCofiber_boundaryPointChainsMap_iso
    (hM : TauCeti.IsManifoldBoundaryPair (univ : Set M) B d) (hp : p ∈ B) {n : ℕ}
    (hn : (n : ℤ) = d) :
    Nonempty ((HomologicalComplex.homotopyCofiber (boundaryPointChainsMap p B R)).homology n ≅
      R) := by
  rcases n with _ | k
  · -- In degree `0`, the boundary `B` would have dimension `-1`, so it would be empty.
    have := hM.boundary.nonneg hp
    omega
  · obtain ⟨e⟩ := hM.boundary.nonempty_singularHomology_ofInclusion_iso_of_notMem R hp
      (notMem_empty p) (k := k) (by push_cast at hn; omega)
    exact ⟨homotopyCofiberBoundaryPointChainsMapHomologyIso R p B hM hp k ≪≫ e⟩

end SymplecticGeometry

end
