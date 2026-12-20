/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeChain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Restriction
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
identification commutes with the maps induced by an inclusion `P ≤ Q` of subcomplexes.

The subcomplex is first made a complex of its own: its vertices are the `v` with `{v} ∈ P`, and
its faces are those of `P` (`PreAbstractSimplicialComplex.toComplexOnVertices`). Its vertex type
has to shrink to these vertices, since every vertex of an `AbstractSimplicialComplex` is a face.
Its realization is the polyhedron of `P`, by Tau Ceti's
`PreAbstractSimplicialComplex.realizationRelabelingHomeomorph` along the inclusion of the
vertices, and its ordered chain complex is the complex of chains of `K` supported on `P`, by the
chain map of the inclusion of vertices, which is increasing and injective. Tau Ceti's comparison
`TauCeti.orderedSimplicialHomologyIsoSingularHomology` of ordered simplicial and singular homology
then gives the isomorphism, and its naturality
`TauCeti.OrderedSimplicialComplexCat.homologyIsoSingularHomology` gives the compatibility with
inclusions. The same complex on the vertices of a subcomplex is the one that the library's
`SymplecticGeometry.OrderedTriangulation.restrict` builds for the restriction of a
triangulation.

## Main definitions

* `PreAbstractSimplicialComplex.toComplexOnVertices`: a precomplex as an abstract simplicial
  complex on its own vertices.
* `PreAbstractSimplicialComplex.verticesInclusion`: for `P ≤ K`, the inclusion of vertices, as a
  simplicial map into `K`.
* `PreAbstractSimplicialComplex.realizationHomeomorphPolyhedron`: the realization of
  `P.toComplexOnVertices` is the polyhedron of `P` in the realization of `K`.
* `TauCeti.orderedSimplicialChainComplexToComplexOnVerticesIso`: the ordered chain complex of
  `P.toComplexOnVertices` is the complex of the chains of `K` supported on `P`.
* `TauCeti.orderedSimplicialHomologyOnIsoSingularHomology`: the homology of the chains of `K`
  supported on `P` is the singular homology of the polyhedron of `P`.

## Main results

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

namespace PreAbstractSimplicialComplex

variable {ι : Type*}

/-- The vertices of a precomplex: the `v` whose singleton is a face. -/
def vertices (P : PreAbstractSimplicialComplex ι) : Set ι :=
  {v | ({v} : Finset ι) ∈ P}

/-- A vertex of a precomplex is a `v` whose singleton is a face. -/
@[simp]
theorem mem_vertices {P : PreAbstractSimplicialComplex ι} {v : ι} :
    v ∈ P.vertices ↔ ({v} : Finset ι) ∈ P :=
  Iff.rfl

/-- A precomplex with fewer faces has fewer vertices. -/
theorem vertices_mono {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    P.vertices ⊆ Q.vertices :=
  fun _ hv ↦ h hv

/-- Every vertex of a face of `P` is a vertex of `P`. -/
theorem coe_subset_vertices {P : PreAbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ P) :
    (σ : Set ι) ⊆ P.vertices :=
  fun _ hv ↦ singleton_mem_of_mem hσ hv

/-- A precomplex `P` as an abstract simplicial complex on its vertices: its faces are the faces of
`P`. The restriction of `P` to its vertices contains every singleton, so it is a complex. -/
def toComplexOnVertices (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex P.vertices :=
  toAbstractSimplicialComplex P.vertices (P.restrict P.vertices) fun v ↦ by
    rw [mem_faces, mem_restrict_iff_map, Finset.map_singleton]
    exact v.property

/-- Forgetting singletons, `P.toComplexOnVertices` is the restriction of `P` to its vertices. -/
@[simp]
theorem toComplexOnVertices_toPreAbstractSimplicialComplex (P : PreAbstractSimplicialComplex ι) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex = P.restrict P.vertices :=
  (rfl)

/-- The faces of `P.toComplexOnVertices` are the faces of `P`, read on its vertices. -/
theorem mem_toComplexOnVertices_iff {P : PreAbstractSimplicialComplex ι} {σ : Finset P.vertices} :
    σ ∈ P.toComplexOnVertices ↔ σ.map (Function.Embedding.subtype _) ∈ P := by
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    toComplexOnVertices_toPreAbstractSimplicialComplex]
  exact mem_restrict_iff_map _ _ σ

/-- Relabeling the faces of `P.toComplexOnVertices` into `ι` gives back `P`. -/
theorem map_val_toComplexOnVertices [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) :
    P.toComplexOnVertices.toPreAbstractSimplicialComplex.map (Subtype.val : P.vertices → ι) = P :=
  map_val_restrict fun _ hσ ↦ coe_subset_vertices hσ

variable {P : PreAbstractSimplicialComplex ι}

/-- Each face of `P` is the vertex set of a face of `P.toComplexOnVertices`. -/
theorem exists_mem_toComplexOnVertices_map_eq {σ : Finset ι} (hσ : σ ∈ P) :
    ∃ τ ∈ P.toComplexOnVertices, τ.map (Function.Embedding.subtype _) = σ := by
  classical
  have h := Finset.subtype_map_of_mem fun _ hv ↦ coe_subset_vertices hσ hv
  exact ⟨σ.subtype (· ∈ P.vertices), mem_toComplexOnVertices_iff.mpr (h.symm ▸ hσ), h⟩

variable {Q : PreAbstractSimplicialComplex ι} [DecidableEq Q.vertices]

/-- For precomplexes `P ≤ Q`, the inclusion of the vertices of `P` into those of `Q`, as a
simplicial map from `P.toComplexOnVertices` to `Q.toComplexOnVertices`. -/
def toComplexOnVerticesInclusion (h : P ≤ Q) :
    SimplicialMap P.toComplexOnVertices.toPreAbstractSimplicialComplex
      Q.toComplexOnVertices.toPreAbstractSimplicialComplex where
  toFun := Set.inclusion (vertices_mono h)
  map_face' σ hσ := by
    classical
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      mem_toComplexOnVertices_iff, Finset.map_eq_image, Finset.image_image,
      Function.Embedding.coe_subtype, Set.val_comp_inclusion, ← Function.Embedding.coe_subtype,
      ← Finset.map_eq_image]
    exact h (mem_toComplexOnVertices_iff.mp hσ)

/-- The inclusion of vertices of `P ≤ Q` is `Set.inclusion`. -/
@[simp]
theorem coe_toComplexOnVerticesInclusion (h : P ≤ Q) :
    ⇑(toComplexOnVerticesInclusion h) = Set.inclusion (vertices_mono h) :=
  (rfl)

variable [DecidableEq ι] {K : AbstractSimplicialComplex ι}
  (hP : P ≤ K.toPreAbstractSimplicialComplex)

/-- For a subcomplex `P ≤ K`, the inclusion of the vertices of `P` into those of `K`, as a
simplicial map from `P.toComplexOnVertices` to `K`. -/
def verticesInclusion :
    SimplicialMap P.toComplexOnVertices.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := hP (by
    rw [← Function.Embedding.coe_subtype (· ∈ P.vertices), ← Finset.map_eq_image]
    exact mem_toComplexOnVertices_iff.mp hσ)

/-- The inclusion of the vertices of `P ≤ K` is `Subtype.val`. -/
@[simp]
theorem coe_verticesInclusion : ⇑(verticesInclusion hP) = Subtype.val :=
  (rfl)

/-- Including `P` into `Q` and then `Q` into `K` is including `P` into `K`. -/
@[simp]
theorem verticesInclusion_comp_toComplexOnVerticesInclusion
    (hQ : Q ≤ K.toPreAbstractSimplicialComplex) (h : P ≤ Q) :
    (verticesInclusion hQ).comp (toComplexOnVerticesInclusion h) = verticesInclusion hP :=
  DFunLike.ext _ _ fun x ↦ SimplicialMap.comp_apply _ _ x

/-- The **polyhedron of a subcomplex**. For `P ≤ K`, the realization of `P.toComplexOnVertices`
is homeomorphic to the subspace of the realization of `K` of the points whose barycentric
coordinates are supported on a face of `P`. -/
def realizationHomeomorphPolyhedron :
    Realization P.toComplexOnVertices ≃ₜ {x : Realization K // x.val.support ∈ P} :=
  P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype _) (map_val_toComplexOnVertices P) rfl hP

/-- The homeomorphism onto the polyhedron of `P` is the realization of the inclusion of
vertices. -/
@[simp]
theorem coe_realizationHomeomorphPolyhedron_apply (x : Realization P.toComplexOnVertices) :
    (realizationHomeomorphPolyhedron hP x : Realization K) =
      (verticesInclusion hP).realizationMap x :=
  Subtype.ext <|
    (P.toComplexOnVertices.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val _
      (map_val_toComplexOnVertices P) rfl hP x).trans
        ((verticesInclusion hP).realizationMap_val x).symm

end PreAbstractSimplicialComplex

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
  fun _ _ _ _ h ↦ h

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
    exact (map_val_toComplexOnVertices P).le (mem_map_iff.mpr ⟨_, d.val.property, rfl⟩)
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
    Function.Injective (map R (verticesInclusion hP) n) := by
  rw [map_verticesInclusion]
  exact mapDomain_injective (RealizationCell.map_injective Subtype.val_injective)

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

private instance (n : ℕ) : Mono ((orderedSimplicialChainComplexOnι (K := K) R P).f n) := by
  rw [orderedSimplicialChainComplexOnι_f]
  have : Mono (ModuleCat.ofHom (supportedOn K R P n).subtype) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
  infer_instance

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
    verticesInclusion_comp_toComplexOnVerticesInclusion hP]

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

/-- **Naturality in the subcomplex.** For subcomplexes `P ≤ Q ≤ K`, the identifications of
`orderedSimplicialHomologyOnIsoSingularHomology` carry the homology map of the inclusion of the
chains supported on `P` into those supported on `Q` to the map of singular homology induced by the
inclusion of the polyhedron of `P` into that of `Q`. -/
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
  let j := toComplexOnVerticesInclusion h
  have hchain : orderedSimplicialChainComplexOnInclusion R h ≫
      (orderedSimplicialChainComplexToComplexOnVerticesIso hQ R).inv =
      (orderedSimplicialChainComplexToComplexOnVerticesIso hP R).inv ≫
        orderedSimplicialChainComplexMap R j := by
    rw [Iso.eq_inv_comp, ← Category.assoc,
      ← orderedSimplicialChainComplexMap_comp_toComplexOnVerticesIso_hom hP R hQ h,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have htop := (OrderedSimplicialComplexCat.homologyIsoSingularHomology R n).hom.naturality
    (OrderedSimplicialComplexCat.ofHom (X := .of P.toComplexOnVertices)
      (Y := .of Q.toComplexOnVertices) j)
  dsimp only [Functor.comp_obj, Functor.comp_map, OrderedSimplicialComplexCat.chains_obj,
    OrderedSimplicialComplexCat.chains_map, OrderedSimplicialComplexCat.realization_obj,
    OrderedSimplicialComplexCat.realization_map, OrderedSimplicialComplexCat.hom_ofHom,
    HomologicalComplex.homologyFunctor_obj, HomologicalComplex.homologyFunctor_map] at htop
  simp only [OrderedSimplicialComplexCat.homologyIsoSingularHomology_hom_app] at htop
  have hhomeo : TopCat.ofHom j.realizationMap ≫
      (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hQ)).hom =
      (TopCat.isoOfHomeo (realizationHomeomorphPolyhedron hP)).hom ≫
        (TopCat.ofHom ⟨Subtype.map id fun _ hx ↦ h hx, continuous_id.subtype_map _⟩ :
          TopCat.of {x : Realization K // x.val.support ∈ P} ⟶
            TopCat.of {x : Realization K // x.val.support ∈ Q}) := by
    ext x : 2
    refine Subtype.ext ?_
    simp only [TopCat.hom_comp, TopCat.isoOfHomeo_hom, TopCat.hom_ofHom, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Homeomorph.coe_toContinuousMap, Subtype.map_coe, id_eq,
      coe_realizationHomeomorphPolyhedron_apply]
    rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp,
      verticesInclusion_comp_toComplexOnVerticesInclusion hP]
  rw [orderedSimplicialHomologyOnIsoSingularHomology_hom,
    orderedSimplicialHomologyOnIsoSingularHomology_hom, ← HomologicalComplex.homologyMap_comp_assoc,
    hchain, HomologicalComplex.homologyMap_comp_assoc, reassoc_of% htop, ← Functor.map_comp,
    hhomeo, Functor.map_comp]
  simp only [Category.assoc]

end TauCeti

end
