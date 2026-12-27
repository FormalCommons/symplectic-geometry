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
* `OrderedTriangulation.Realizes.singularChains_map_affineSingularChainLinearMap`:
  a continuous map realized by a map of vertices `g` carries the singular chain of an ordered
  chain on whose cells `g` is strictly increasing to the singular chain of its image under the
  chain map of `g`.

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
  -- The identity `eqToHom` of `TauCeti.singularChains_obj` passes from the form of the target of
  -- `TauCeti.affineSingularChainMap` to that of the source of the map of singular chains, so that
  -- both sides of each composite in the lemmas below have the same form and `Category.assoc`
  -- and `@[reassoc]` apply there.
  affineSingularChainMap s.K R ≫ eqToHom (singularChains_obj R _).symm ≫
    (singularChains R).map (TopCat.ofHom s.e.toContinuousMap)

theorem singularChainMap_def :
    s.singularChainMap R = affineSingularChainMap s.K R ≫
      eqToHom (singularChains_obj R _).symm ≫
        (singularChains R).map (TopCat.ofHom s.e.toContinuousMap) :=
  (rfl)

/-- In degree `n` the singular chain map is the affine singular chain map followed by the map of
singular chains of the triangulation homeomorphism. -/
theorem singularChainMap_f (n : ℕ) :
    (s.singularChainMap R).f n =
      (affineSingularChainMap s.K R).f n ≫
        eqToHom (congrArg (·.X n) (singularChains_obj R _).symm) ≫
          ((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n := by
  rw [singularChainMap_def, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    HomologicalComplex.eqToHom_f]

/-- Read on ordered `n`-chains, through the identification
`TauCeti.orderedSimplicialChainComplex_X`, the singular chain map in degree `n` is the linear map
`TauCeti.affineSingularChainLinearMap` followed by the map of singular chains of the
triangulation homeomorphism. -/
@[reassoc (attr := simp)]
theorem eqToHom_comp_singularChainMap_f (n : ℕ) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (s.singularChainMap R).f n =
      ModuleCat.ofHom (affineSingularChainLinearMap s.K R n) ≫
        eqToHom (congrArg (·.X n) (singularChains_obj R _).symm) ≫
          ((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n := by
  rw [singularChainMap_f, eqToHom_comp_affineSingularChainMap_f_assoc]

-- `simp` uses the `_assoc` form of the lemma above on a longer composite.
example {n : ℕ} {N : ModuleCat.{u} R} (g : ((singularChains R).obj (TopCat.of M)).X n ⟶ N) :
    eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ (s.singularChainMap R).f n ≫ g =
      ModuleCat.ofHom (affineSingularChainLinearMap s.K R n) ≫
        eqToHom (congrArg (·.X n) (singularChains_obj R _).symm) ≫
          ((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n ≫ g := by
  simp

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
  simp

-- `simp` uses the lemma above.
example {n : ℕ} (y : OrderedSimplicialChain s.K R n) :
    ((s.singularChainMap R).f n).hom ((eqToHom (orderedSimplicialChainComplex_X R n).symm).hom y) =
      (((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n).hom
        (affineSingularChainLinearMap s.K R n y) := by
  simp

/-! ### Maps realized by maps of vertices -/

section Realizes

open PreAbstractSimplicialComplex

variable {s} {N : Type u} [TopologicalSpace N] {t : OrderedTriangulation N} {g : s.ι → t.ι}
  {f : C(M, N)}

variable {R} in
/-- **Realized maps carry the singular chains of a triangulation.** Let a map of vertices `g`
realize a continuous map `f`, and let `g` be strictly increasing on every cell in the support of
an ordered chain `y` of `s.K`. Then the map of singular chains of `f` sends the singular chain of
`y` in `M` (its affine singular chain, carried by `s.e`) to the singular chain in `N` of the image
of `y` under the chain map of `g`. -/
theorem Realizes.singularChains_map_affineSingularChainLinearMap (hf : s.Realizes t g f)
    {n : ℕ} (y : OrderedSimplicialChain s.K R n)
    (hy : ∀ c ∈ y.support, StrictMonoOn g (↑c.val.val : Set s.ι)) :
    (((singularChains R).map (TopCat.ofHom f)).f n).hom
        ((((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n).hom
          (affineSingularChainLinearMap s.K R n y)) =
      (((singularChains R).map (TopCat.ofHom t.e.toContinuousMap)).f n).hom
        (affineSingularChainLinearMap t.K R n
          (OrderedSimplicialChain.map R (SimplicialMap.ofMapLE g hf.map_le) n y)) := by
  -- The composite of the maps of singular chains of `s.e` and `f` is that of
  -- `Realizes.comp_e_eq_e_comp_realizationMap`, stated on all singular chains of the realization.
  have h : ∀ w : ((singularChains R).obj (TopCat.of s.K.Realization)).X n,
      (((singularChains R).map (TopCat.ofHom f)).f n).hom
          ((((singularChains R).map (TopCat.ofHom s.e.toContinuousMap)).f n).hom w) =
        (((singularChains R).map (TopCat.ofHom t.e.toContinuousMap)).f n).hom
          ((((singularChains R).map
            (TopCat.ofHom (SimplicialMap.ofMapLE g hf.map_le).realizationMap)).f n).hom w) :=
    fun w ↦ by
      have hw := congrArg (fun φ ↦ (((singularChains R).map (TopCat.ofHom φ)).f n).hom w)
        hf.comp_e_eq_e_comp_realizationMap
      simpa only [TopCat.ofHom_comp, Functor.map_comp, HomologicalComplex.comp_f,
        ModuleCat.hom_comp, LinearMap.comp_apply] using hw
  refine (h _).trans (congrArg _ ?_)
  exact singularChains_map_realizationMap_affineSingularChainLinearMap _ y
    (by simpa only [SimplicialMap.coe_ofMapLE] using hy)

end Realizes

end OrderedTriangulation

end SymplecticGeometry

end
