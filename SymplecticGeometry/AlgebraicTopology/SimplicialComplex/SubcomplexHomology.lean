/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Ordered simplicial homology of a subcomplex is singular homology of its polyhedron

Let `K` be a simplicial complex with linearly ordered vertices and let `P ≤ K` be a subcomplex,
given as a family of faces closed under nonempty subsets (a `PreAbstractSimplicialComplex`). The
ordered chains of `K` supported on `P` form the chain complex
`TauCeti.orderedSimplicialChainComplexOn K R P`. This file identifies its homology with the
singular homology of the polyhedron of `P`, the subspace of the realization of `K` of the points
whose barycentric coordinates are supported on a face of `P`, in every degree, and shows that the
identification commutes with the maps induced by a simplicial map `f : K → K'` that sends `P` into a
subcomplex `P'` of `K'`, and in particular with those induced by an inclusion `P ≤ Q` of
subcomplexes.

The subcomplex is first made a complex of its own,
`PreAbstractSimplicialComplex.toComplexOnVertices`
of `SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.ComplexOnVertices`, whose
realization is the polyhedron of `P`
(`PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`). Its ordered chain complex is the
complex of chains of `K` supported on `P`, by the chain map of the inclusion of vertices, which is
increasing and injective. Tau Ceti's comparison
`TauCeti.orderedSimplicialHomologyIsoSingularHomology` of ordered simplicial and singular homology
then gives the isomorphism, and its naturality
`TauCeti.OrderedSimplicialComplexCat.homologyIsoSingularHomology`, applied to the restriction
`PreAbstractSimplicialComplex.toComplexOnVerticesMap` of `f` to the vertices, gives the
compatibility with simplicial maps. The proof of that compatibility adapts the proof of Tau Ceti's
`IsSimplicialApproximation.orderedSimplicialHomologyIsoSingularHomology_hom_naturality`, in the
namespace `PreAbstractSimplicialComplex.SimplicialMap`, which applies the same naturality to the
simplicial map of a simplicial approximation.

## Main definitions

* `TauCeti.orderedSimplicialChainComplexToComplexOnVerticesIso`: the ordered chain complex of
  `P.toComplexOnVertices` is the complex of the chains of `K` supported on `P`.
* `TauCeti.orderedSimplicialHomologyOnIsoSingularHomology`: the homology of the chains of `K`
  supported on `P` is the singular homology of the polyhedron of `P`.

## Main results

* `TauCeti.orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality_simplicialMap`: for a
  simplicial map `f : K → K'` with `P.map f ≤ P'`, the isomorphisms carry the homology map of the
  chain map of `f` on supported chains to the map of singular homology induced by the realization
  of `f` on the polyhedra.
* `TauCeti.orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality`: for `P ≤ Q ≤ K`, the
  isomorphisms carry the homology map of the inclusion of chains to the map of singular homology
  induced by the inclusion of polyhedra.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (Theorem 2.27, simplicial and
  singular homology agree).
-/

public section

noncomputable section

open CategoryTheory Finsupp AbstractSimplicialComplex

universe u

namespace TauCeti

open _root_.PreAbstractSimplicialComplex OrderedSimplicialChain

-- The ordered chain maps and Tau Ceti's comparison use the decidable equality of the linear order
-- on the vertices of a subcomplex, not the one that a subtype inherits.
attribute [local instance high] LinearOrder.toDecidableEq

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
  (R : Type u) [Ring R]

namespace OrderedSimplicialChain

/-- The inclusion of the vertices of a subcomplex is increasing. -/
private theorem strictMonoOn_verticesInclusion (σ : Finset P.vertices) :
    StrictMonoOn (verticesInclusion hP) (σ : Set P.vertices) :=
  coe_verticesInclusion hP ▸ fun _ _ _ _ h ↦ h

/-- The map on cells of the inclusion of the vertices of `P ≤ K`. -/
private abbrev verticesInclusionCell (n : ℕ) (c : RealizationCell P.toComplexOnVertices n) :
    RealizationCell K n :=
  c.map (verticesInclusion hP) (strictMonoOn_verticesInclusion hP _).injOn

/-- The cells of `K` that are the images of cells of `P.toComplexOnVertices` are those of `P`. -/
private theorem range_verticesInclusionCell (n : ℕ) :
    Set.range (verticesInclusionCell hP n) = {c | c.val.val ∈ P} := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    rw [Set.mem_ofPred_eq, RealizationCell.val_val_map]
    exact (map_val_toComplexOnVertices P).le
      (mem_map_iff.mpr ⟨_, d.val.property, by rw [coe_verticesInclusion]⟩)
  · intro hc
    obtain ⟨τ, hτ, hτc⟩ := exists_mem_toComplexOnVertices_map_eq hc
    refine ⟨⟨⟨τ, hτ⟩, ?_⟩, RealizationCell.ext ?_⟩
    · exact (Finset.card_map _).symm.trans ((congrArg Finset.card hτc).trans c.property)
    · rw [RealizationCell.val_val_map, coe_verticesInclusion]
      exact (Finset.map_eq_image _ _).symm.trans hτc

/-- The chain map of the inclusion of the vertices of `P ≤ K` is the linear extension of its map
on cells. -/
private theorem map_verticesInclusion (n : ℕ) :
    map R (verticesInclusion hP) n = lmapDomain R R (verticesInclusionCell hP n) :=
  map_eq_lmapDomain_of_strictMonoOn R _ (fun σ _ ↦ strictMonoOn_verticesInclusion hP σ) n

/-- The chains of `P.toComplexOnVertices` map onto the chains of `K` supported on `P`. -/
theorem range_map_verticesInclusion (n : ℕ) :
    LinearMap.range (map R (verticesInclusion hP) n) = supportedOn K R P n := by
  rw [map_verticesInclusion, LinearMap.range_eq_map, ← supported_univ, lmapDomain_supported,
    Set.image_univ, range_verticesInclusionCell, supportedOn_def]

/-- The chain map of the inclusion of the vertices of `P ≤ K` is injective. -/
theorem map_verticesInclusion_injective (n : ℕ) :
    Function.Injective (map R (verticesInclusion hP) n) :=
  map_injective_of_injective R n (coe_verticesInclusion hP ▸ Subtype.val_injective)

/-- The `n`-chains of `P.toComplexOnVertices` are the `n`-chains of `K` supported on `P`, by the
chain map of the inclusion of vertices. -/
def verticesInclusionLinearEquiv (n : ℕ) :
    OrderedSimplicialChain P.toComplexOnVertices R n ≃ₗ[R] supportedOn K R P n :=
  (LinearEquiv.ofInjective _ (map_verticesInclusion_injective hP R n)).trans
    (LinearEquiv.ofEq _ _ (range_map_verticesInclusion hP R n))

/-- The underlying chain of `verticesInclusionLinearEquiv` is the image under the chain map of the
inclusion of vertices. -/
@[simp]
theorem coe_verticesInclusionLinearEquiv_apply (n : ℕ)
    (x : OrderedSimplicialChain P.toComplexOnVertices R n) :
    (verticesInclusionLinearEquiv hP R n x : OrderedSimplicialChain K R n) =
      map R (verticesInclusion hP) n x :=
  (rfl)

end OrderedSimplicialChain

/-- The degree-`n` components of `orderedSimplicialChainComplexToComplexOnVerticesIso`. -/
private def toComplexOnVerticesXIso (n : ℕ) :
    (orderedSimplicialChainComplex P.toComplexOnVertices R).X n ≅
      (orderedSimplicialChainComplexOn K R P).X n :=
  eqToIso (orderedSimplicialChainComplex_X R n) ≪≫
    (verticesInclusionLinearEquiv hP R n).toModuleIso ≪≫
      eqToIso (orderedSimplicialChainComplexOn_X R P n).symm

private theorem toComplexOnVerticesXIso_hom_comp_ι_f (n : ℕ) :
    (toComplexOnVerticesXIso hP R n).hom ≫ (orderedSimplicialChainComplexOnι R P).f n =
      (orderedSimplicialChainComplexMap R (verticesInclusion hP)).f n := by
  rw [orderedSimplicialChainComplexOnι_f, orderedSimplicialChainComplexMap_f]
  simp only [toComplexOnVerticesXIso, Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- The remaining components agree by `coe_verticesInclusionLinearEquiv_apply`, which holds by
  -- definition, so `congr 1` closes the goal.
  congr 1

/-- For a subcomplex `P ≤ K`, the ordered chain complex of `P.toComplexOnVertices` is the complex
of the ordered chains of `K` supported on `P`, by the chain map of the inclusion of vertices
(`TauCeti.orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι`). -/
def orderedSimplicialChainComplexToComplexOnVerticesIso :
    orderedSimplicialChainComplex P.toComplexOnVertices R ≅
      orderedSimplicialChainComplexOn K R P :=
  HomologicalComplex.Hom.isoOfComponents (toComplexOnVerticesXIso hP R) fun i j _ ↦ by
    rw [← cancel_mono ((orderedSimplicialChainComplexOnι R P).f j), Category.assoc,
      Category.assoc, toComplexOnVerticesXIso_hom_comp_ι_f,
      ← (orderedSimplicialChainComplexOnι R P).comm, ← Category.assoc,
      toComplexOnVerticesXIso_hom_comp_ι_f]
    exact (orderedSimplicialChainComplexMap R (verticesInclusion hP)).comm i j

/-- The chain isomorphism followed by the inclusion of the chains supported on `P` into all chains
of `K` is the chain map of the inclusion of vertices. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι :
    (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).hom ≫
        orderedSimplicialChainComplexOnι R P =
      orderedSimplicialChainComplexMap R (verticesInclusion hP) := by
  ext n : 1
  exact toComplexOnVerticesXIso_hom_comp_ι_f hP R n

/-- For subcomplexes `P ≤ Q ≤ K`, the chain isomorphisms carry the chain map of the inclusion of
vertices of `P` into those of `Q` to the inclusion of the chains supported on `P` into those
supported on `Q`. -/
theorem orderedSimplicialChainComplexMap_comp_toComplexOnVerticesIso_hom
    {Q : PreAbstractSimplicialComplex ι} (hQ : Q ≤ K.toPreAbstractSimplicialComplex) (h : P ≤ Q) :
    orderedSimplicialChainComplexMap R (toComplexOnVerticesInclusion h) ≫
        (orderedSimplicialChainComplexToComplexOnVerticesIso hQ R).hom =
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).hom ≫
        orderedSimplicialChainComplexOnInclusion R h := by
  rw [← cancel_mono (orderedSimplicialChainComplexOnι R Q), Category.assoc, Category.assoc,
    orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι,
    orderedSimplicialChainComplexOnInclusion_comp_ι,
    orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι,
    ← orderedSimplicialChainComplexMap_comp,
    verticesInclusion_comp_toComplexOnVerticesInclusion]

/-- **Ordered simplicial homology of a subcomplex is singular homology of its polyhedron.** For a
subcomplex `P ≤ K`, the homology of the ordered chains of `K` supported on `P` is, in each degree,
the singular homology of the subspace of the realization of `K` of the points supported on a face
of `P`. -/
def orderedSimplicialHomologyOnIsoSingularHomology (n : ℕ) :
    (orderedSimplicialChainComplexOn K R P).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of {x : Realization K // x.val.support ∈ P}) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).symm ≪≫
    orderedSimplicialHomologyIsoSingularHomology P.toComplexOnVertices R n ≪≫
      ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).mapIso (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hP))

/-- The isomorphism of `orderedSimplicialHomologyOnIsoSingularHomology` is the homology map of the
inverse chain isomorphism, followed by Tau Ceti's comparison for `P.toComplexOnVertices` and the
map of singular homology of the homeomorphism onto the polyhedron. -/
theorem orderedSimplicialHomologyOnIsoSingularHomology_hom (n : ℕ) :
    (orderedSimplicialHomologyOnIsoSingularHomology hP R n).hom =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).inv
          n ≫
        (orderedSimplicialHomologyIsoSingularHomology P.toComplexOnVertices R n).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).map (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hP)).hom :=
  (rfl)

section SimplicialMap

variable {κ : Type u} [LinearOrder κ] {K' : AbstractSimplicialComplex κ}
  {P' : PreAbstractSimplicialComplex κ} (hP' : P' ≤ K'.toPreAbstractSimplicialComplex)
  (f : SimplicialMap K.toPreAbstractSimplicialComplex K'.toPreAbstractSimplicialComplex)

/-- For a simplicial map `f : K → K'` and subcomplexes `P ≤ K`, `P' ≤ K'` with `P.map f ≤ P'`, the
chain isomorphisms carry the chain map of the restriction of `f` to the vertices to the chain map
of `f` on the chains supported on `P` and `P'`. -/
theorem orderedSimplicialChainComplexMap_toComplexOnVerticesMap_comp_toComplexOnVerticesIso_hom
    (hf : P.map f ≤ P') :
    orderedSimplicialChainComplexMap R (toComplexOnVerticesMap f hf) ≫
        (orderedSimplicialChainComplexToComplexOnVerticesIso hP' R).hom =
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).hom ≫
        orderedSimplicialChainComplexOnMap R f hf := by
  rw [← cancel_mono (orderedSimplicialChainComplexOnι R P'), Category.assoc, Category.assoc,
    orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι,
    orderedSimplicialChainComplexOnMap_comp_ι,
    orderedSimplicialChainComplexToComplexOnVerticesIso_hom_comp_ι_assoc,
    ← orderedSimplicialChainComplexMap_comp, ← orderedSimplicialChainComplexMap_comp,
    verticesInclusion_comp_toComplexOnVerticesMap]

/-- **Naturality in simplicial maps.** For a simplicial map `f : K → K'` and subcomplexes
`P ≤ K`, `P' ≤ K'` with `P.map f ≤ P'`, the identifications of
`orderedSimplicialHomologyOnIsoSingularHomology` carry the homology map of the chain map of `f` on
the chains supported on `P` and `P'` to the map of singular homology induced by the realization of
`f`, restricted to the polyhedra of `P` and `P'`. -/
@[reassoc]
theorem orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality_simplicialMap
    (hf : P.map f ≤ P') (n : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexOnMap R f hf) n ≫
        (orderedSimplicialHomologyOnIsoSingularHomology hP' R n).hom =
      (orderedSimplicialHomologyOnIsoSingularHomology hP R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (TopCat.ofHom (f.polyhedronMap hf)) := by
  let g := toComplexOnVerticesMap f hf
  have hchain : orderedSimplicialChainComplexOnMap R f hf ≫
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP' R).inv =
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).inv ≫
        orderedSimplicialChainComplexMap R g := by
    rw [Iso.eq_inv_comp, ← Category.assoc,
      ← orderedSimplicialChainComplexMap_toComplexOnVerticesMap_comp_toComplexOnVerticesIso_hom
        hP R hP' f hf,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have htop := (OrderedSimplicialComplexCat.homologyIsoSingularHomology R n).hom.naturality
    (OrderedSimplicialComplexCat.ofHom (X := .of P.toComplexOnVertices)
      (Y := .of P'.toComplexOnVertices) g)
  dsimp only [Functor.comp_obj, Functor.comp_map, OrderedSimplicialComplexCat.chains_obj,
    OrderedSimplicialComplexCat.chains_map, OrderedSimplicialComplexCat.realization_obj,
    OrderedSimplicialComplexCat.realization_map, OrderedSimplicialComplexCat.hom_ofHom,
    HomologicalComplex.homologyFunctor_obj, HomologicalComplex.homologyFunctor_map] at htop
  simp only [OrderedSimplicialComplexCat.homologyIsoSingularHomology_hom_app] at htop
  have hhomeo : TopCat.ofHom g.realizationMap ≫
      (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hP')).hom =
      (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hP)).hom ≫
        TopCat.ofHom (f.polyhedronMap hf) := by
    ext x : 2
    simp only [TopCat.hom_comp, TopCat.isoOfHomeo_hom, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      Homeomorph.coe_toContinuousMap]
    rw [realizationHomeomorphPolyhedron_realizationMap_toComplexOnVerticesMap]
  rw [orderedSimplicialHomologyOnIsoSingularHomology_hom,
    orderedSimplicialHomologyOnIsoSingularHomology_hom, ← HomologicalComplex.homologyMap_comp_assoc,
    hchain, HomologicalComplex.homologyMap_comp_assoc, reassoc_of% htop, ← Functor.map_comp,
    hhomeo, Functor.map_comp]
  simp only [Category.assoc]

end SimplicialMap

/-- **Naturality in the subcomplex.** For subcomplexes `P ≤ Q ≤ K`, the identifications of
`orderedSimplicialHomologyOnIsoSingularHomology` carry the homology map of the inclusion of the
chains supported on `P` into those supported on `Q` to the map of singular homology induced by the
inclusion of the polyhedron of `P` into that of `Q`. This is the case of the identity of `K` in
`TauCeti.orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality_simplicialMap`. -/
@[reassoc]
theorem orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality
    {Q : PreAbstractSimplicialComplex ι} (hQ : Q ≤ K.toPreAbstractSimplicialComplex) (h : P ≤ Q)
    (n : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexOnInclusion R h) n ≫
        (orderedSimplicialHomologyOnIsoSingularHomology hQ R n).hom =
      (orderedSimplicialHomologyOnIsoSingularHomology hP R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨Subtype.map id fun _ hx ↦ h hx, continuous_id.subtype_map _⟩) := by
  have hid : P.map (SimplicialMap.id K.toPreAbstractSimplicialComplex) ≤ Q := by
    rw [SimplicialMap.coe_id, PreAbstractSimplicialComplex.map_id]
    exact h
  rw [← orderedSimplicialChainComplexOnMap_id_eq_inclusion R hid h,
    orderedSimplicialHomologyOnIsoSingularHomology_hom_naturality_simplicialMap hP R hQ _ hid]
  congr 3
  ext x : 2
  simp
end TauCeti

end
