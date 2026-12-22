/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.AffineSingularChain
public import SymplecticGeometry.Topology.PL.Triangulation.Basic

/-!
# The singular chains of an ordered triangulation

An ordered triangulation `s` of a space `M` (`SymplecticGeometry.OrderedTriangulation`) gives a
chain map `SymplecticGeometry.OrderedTriangulation.singularChainMap` from the ordered simplicial
chains of its complex `s.K` to the singular chains of `M`: each ordered cell goes to its affine
singular simplex in the realization of `s.K` (`TauCeti.affineSingularChainMap`), which the
triangulation homeomorphism `s.e` then carries to `M`. This is the classical map from simplicial
to singular chains of a triangulated space.

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.singularChainMap`: the chain map from the ordered
  simplicial chains of the triangulating complex to the singular chains of the space.

## Main results

* `SymplecticGeometry.OrderedTriangulation.eqToHom_comp_singularChainMap_f`,
  `SymplecticGeometry.OrderedTriangulation.singularChainMap_f_eqToHom_apply`: in each degree, on
  ordered chains, it is the affine singular chain map followed by the map of singular chains of
  the triangulation homeomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u

variable {M : Type u} [TopologicalSpace M] (s : OrderedTriangulation M) (R : Type u) [Ring R]

/-- The **singular chain map** of an ordered triangulation `s` of `M`, with coefficients in `R`:
the chain map from the ordered simplicial chains of the triangulating complex `s.K` to the
singular chains of `M` that sends an ordered cell to its affine singular simplex in the
realization of `s.K`, carried to `M` by the triangulation homeomorphism. -/
def singularChainMap :
    orderedSimplicialChainComplex s.K R ⟶ (singularChains R).obj (TopCat.of M) :=
  affineSingularChainMap s.K R ≫ (singularChains R).map (TopCat.ofHom s.e.toContinuousMap)

theorem singularChainMap_def :
    s.singularChainMap R =
      affineSingularChainMap s.K R ≫ (singularChains R).map (TopCat.ofHom s.e.toContinuousMap) :=
  (rfl)

/-- In degree `n` the singular chain map is the affine singular chain map followed by the map of
singular chains of the triangulation homeomorphism. -/
theorem singularChainMap_f (n : ℕ) :
    (s.singularChainMap R).f n =
      (affineSingularChainMap s.K R).f n ≫
        ((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n := by
  -- `rw [HomologicalComplex.comp_f]` fails: the target of `affineSingularChainMap` is
  -- `singularChains` only after unfolding.
  exact HomologicalComplex.comp_f _ _ n

/-- Read on ordered `n`-chains, through the identification
`TauCeti.orderedSimplicialChainComplex_X`, the singular chain map in degree `n` is the linear map
`TauCeti.affineSingularChainLinearMap` followed by the map of singular chains of the
triangulation homeomorphism. -/
@[simp]
theorem eqToHom_comp_singularChainMap_f (n : ℕ) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (s.singularChainMap R).f n =
      ModuleCat.ofHom (affineSingularChainLinearMap s.K R n) ≫
        ((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n := by
  -- `rw [← Category.assoc]` fails here: the target of `affineSingularChainMap` is
  -- `singularChains` only after unfolding, so the composite is checked with `exact`.
  rw [singularChainMap_f, ← eqToHom_comp_affineSingularChainMap_f]
  exact (Category.assoc _ _ _).symm

variable {R} in
/-- The singular chain map sends an ordered `n`-chain `y` to the image, under the map of singular
chains of the triangulation homeomorphism, of the affine singular chain of `y`. -/
@[simp]
theorem singularChainMap_f_eqToHom_apply {n : ℕ} (y : OrderedSimplicialChain s.K R n) :
    dsimp% ((s.singularChainMap R).f n).hom
        ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom y) =
      (((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n).hom
        (affineSingularChainLinearMap s.K R n y) := by
  rw [← ModuleCat.comp_apply, eqToHom_comp_singularChainMap_f]
  exact ModuleCat.comp_apply _ _ _

-- `simp` uses the lemma above.
example {n : ℕ} (y : OrderedSimplicialChain s.K R n) :
    ((s.singularChainMap R).f n).hom ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom y) =
      (((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n).hom
        (affineSingularChainLinearMap s.K R n y) := by
  simp

end OrderedTriangulation

end SymplecticGeometry

end
