/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.LinearAlgebra.AffineSpace.SimplexSign
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.VertexScheme
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.Analysis.Convex.Side
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Basic
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pseudomanifold
import SymplecticGeometry.Analysis.Convex.SimplicialComplex.Pure
import SymplecticGeometry.LinearAlgebra.AffineSpace.Independent

/-!
# The chain induced on a subdivision by a top-dimensional chain

Let `K` and `L` be geometric simplicial complexes in a real normed space `E`, with linear orders
on their vertices, and `L` finite. An `(n + 1)`-chain `c` of the vertex scheme of `K`, in the
sense of Tau Ceti's ordered simplicial chains on `PreAbstractSimplicialComplex.addSingletons`
(as in `PreAbstractSimplicialComplex.IsCoherentOrientation`), induces an `(n + 1)`-chain
`Geometry.SimplicialComplex.subdivisionChain K L hL c` of the vertex scheme of `L`. Its
coefficient at an `(n + 1)`-simplex `t` of `L` is `c σ * simplexSign ℝ t σ`, where `σ` is an
`(n + 1)`-simplex of `K` whose convex hull contains that of `t`, and the sign
`SymplecticGeometry.simplexSign` compares the vertices of `t` and of `σ`, each enumerated in
increasing order. Where there is no such `σ`, the coefficient is `0`.

There is at most one such `σ`, by `Geometry.SimplicialComplex.eq_of_convexHull_subset_of_card_eq`,
so the coefficient is given by this formula for every such `σ`. When `L` subdivides `K` and `K`
is pure of dimension `n + 1`, there is one for every `t`
(`Geometry.SimplicialComplex.IsSubdivision.exists_card_eq_convexHull_subset_convexHull`), so the
new chain has unit coefficients when `c` does: this is the first condition of a coherent
orientation.

The boundary of the new chain is read off that of `c` at an `n`-simplex `τ` of `L` whose convex
hull lies in that of an `n`-simplex `ρ` of `K`. The cofacets of `τ` in `L` correspond one to one
to those of `ρ` in `K`, each lying in the convex hull of its partner
(`Geometry.SimplicialComplex.IsSubdivision.existsUnique_mem_cofacets_convexHull_subset` and
`Geometry.SimplicialComplex.IsSubdivision.exists_mem_cofacets_convexHull_subset`). For partners
`t ⊇ τ` and `σ ⊇ ρ`, the vertex of `t` off `τ` lies strictly on the same side of the affine span
of `ρ` as the vertex of `σ` off `ρ` (`AffineSubspace.sSameSide_of_mem_convexHull_insert`), so
`SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq` turns the term of `t` in the
boundary into the term of `σ`, times the sign of `τ` against `ρ`.

It vanishes, whatever `c` is, at an `n`-simplex `τ` of `L` whose convex hull lies in that of no
`n`-simplex of `K`. Such a `τ` is a face of exactly two `(n + 1)`-simplices `t` and `t'` of `L`
(`Geometry.SimplicialComplex.IsSubdivision.ncard_cofacets_eq_two`), both in
the convex hull of one `(n + 1)`-simplex `σ` of `K`, and their vertices off `τ` lie strictly on
opposite sides of the affine span of `τ`
(`Geometry.SimplicialComplex.IsSubdivision.sOppSide_affineSpan_of_mem_cofacets`). Both terms of
the boundary at `τ` carry the factor `c σ`, and
`SymplecticGeometry.neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide` shows that their
signs are opposite.

Together these show that the induced chain of a relative top cycle of the vertex scheme of `K` is
a relative top cycle of the vertex scheme of `L`, and that the induced chain of a coherent
orientation is a coherent orientation, its coefficients being units. If the boundary of the
induced chain is nonzero at an `n`-simplex `τ` of `L`, then `τ` lies in an `n`-simplex `ρ` of `K`
at which the boundary of `c` is nonzero, so `ρ` is in the boundary subcomplex of `K`, and then `τ`
is in that of `L`
(`Geometry.SimplicialComplex.IsSubdivision.mem_pseudomanifoldBoundary_vertexScheme_iff`).

This is the orientation of a subdivision used in the proof of [Pardon2016], Lemma 8.7.7.

## Main definitions

* `Geometry.SimplicialComplex.subdivisionChain`: the induced chain, as a `ℤ`-linear map in `c`,
  so that it is additive and `ℤ`-linear by `map_add` and `map_smul`.

## Main results

* `Geometry.SimplicialComplex.subdivisionChain_apply_of_convexHull_subset`: its coefficient at
  `t` for any `(n + 1)`-simplex `σ` of `K` whose convex hull contains that of `t`;
  `Geometry.SimplicialComplex.subdivisionChain_apply_of_forall_not_subset`: it is `0` where there
  is none.
* `Geometry.SimplicialComplex.exists_mem_support_convexHull_subset_of_mem_support_subdivisionChain`:
  each simplex of its support lies in the convex hull of a simplex of the support of `c`;
  `Geometry.SimplicialComplex.convexHull_subset_of_mem_support_subdivisionChain_single`: for
  `c = single σ a`, it lies in the convex hull of `σ`.
* `Geometry.SimplicialComplex.isUnit_subdivisionChain_apply`: on a finite subdivision of a pure
  complex, its coefficients are units when those of `c` are.
* `Geometry.SimplicialComplex.boundary_subdivisionChain_apply_of_convexHull_subset`: its boundary
  at an `n`-simplex whose convex hull lies in that of an `n`-simplex `ρ` of `K` is the boundary of
  `c` at `ρ`, times the sign comparing the two.
* `Geometry.SimplicialComplex.boundary_subdivisionChain_apply_eq_zero`: on a finite subdivision of
  a pure complex, its boundary vanishes at the `n`-simplices lying in no `n`-simplex of `K`.
* `Geometry.SimplicialComplex.subdivisionChain_mem_relativeTopCycles`: on a finite subdivision
  of a pure complex, the induced chain of a relative top cycle is a relative top cycle.
* `Geometry.SimplicialComplex.isCoherentOrientation_subdivisionChain`: on a finite subdivision of
  a pure complex, the induced chain of a coherent orientation is a coherent orientation, and
  `Geometry.SimplicialComplex.IsSubdivision.exists_isCoherentOrientation`: such a subdivision of a
  coherently oriented complex is coherently oriented.
* `Geometry.SimplicialComplex.exists_realizationCell_map_subtype_eq`: every face of a complex is,
  read as points, the vertex set of a cell of its vertex scheme, the cell
  `Geometry.SimplicialComplex.realizationCellOfMemFaces`.
* `Geometry.SimplicialComplex.map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq`,
  `Geometry.SimplicialComplex.map_addSingletonsMap_vertexSchemeInclusion_apply_eq_zero`: the
  coefficients of the image of a chain under the chain map of the inclusion of a subcomplex. The
  first needs a vertex order that makes the inclusion of vertices strictly monotone, such as
  `Geometry.SimplicialComplex.subcomplexLinearOrder`; the second holds for any order.
* `Geometry.SimplicialComplex.affineIndependent_vertexEmbedding_of_realizationCell`: the vertices
  of a cell of the vertex scheme, read as points, are affinely independent.
* `Geometry.SimplicialComplex.map_subtype_mem_cofacets_of_realizationCell`: a cell of the vertex
  scheme containing a cell with one vertex fewer is, read as points, a cofacet of it.
* `Geometry.SimplicialComplex.realizationCell_eq_of_convexHull_subset`: a cell of the vertex
  scheme of `L` has its convex hull in that of at most one cell of that of `K` of the same size.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6).
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex SymplecticGeometry

namespace Geometry.SimplicialComplex

/-- The vertices of a cell of the vertex scheme of a geometric complex `L`, read as points, form
a face of `L`. -/
theorem map_subtype_mem_faces_of_realizationCell {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {k : ℕ}
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k) :
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈ L.faces :=
  mem_vertexScheme_iff.1 (addSingletons_le_iff.2 le_rfl t.val.property)

/-- A face `ρ` of a geometric complex `L` with `k + 1` vertices, as a `k`-cell of the vertex
scheme of `L`. -/
noncomputable def realizationCellOfMemFaces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {k : ℕ} {ρ : Finset E}
    (hρ : ρ ∈ L.faces) (hρk : ρ.card = k + 1) :
    RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) k :=
  addSingletonsCell (mem_toPreAbstractSimplicialComplex.2
    (L.vertexSchemeFaceEquiv.symm ⟨ρ, hρ⟩).property)
    (by rw [← Finset.card_map, map_vertexSchemeFaceEquiv_symm_apply_coe, hρk])

/-- The cell `realizationCellOfMemFaces hρ hρk` has, read as points, the vertices of `ρ`. -/
@[simp]
theorem map_subtype_realizationCellOfMemFaces {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {k : ℕ} {ρ : Finset E}
    (hρ : ρ ∈ L.faces) (hρk : ρ.card = k + 1) :
    (realizationCellOfMemFaces hρ hρk).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) =
      ρ := by
  rw [realizationCellOfMemFaces, addSingletonsCell_val_val,
    map_vertexSchemeFaceEquiv_symm_apply_coe]

/-- Every face of a geometric complex `L` with `k + 1` vertices is, read as points, the vertex
set of a `k`-cell of the vertex scheme of `L`. -/
theorem exists_realizationCell_map_subtype_eq {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {k : ℕ} {ρ : Finset E}
    (hρ : ρ ∈ L.faces) (hρk : ρ.card = k + 1) :
    ∃ t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k, t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) = ρ :=
  ⟨_, map_subtype_realizationCellOfMemFaces hρ hρk⟩

section Subcomplex

/-! ### Subcomplexes and their vertex schemes -/

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {L M : SimplicialComplex 𝕜 E}

/-- The linear order on the vertices of a subcomplex `M ≤ L` pulled back from that of `L`, so that
the inclusion of vertices is strictly monotone (`strictMono_inclusion_subcomplexLinearOrder`). -/
noncomputable abbrev subcomplexLinearOrder [LinearOrder L.vertices] (hML : M ≤ L) :
    LinearOrder M.vertices :=
  LinearOrder.lift' (Set.inclusion (vertices_mono hML)) (Set.inclusion_injective _)

/-- For the order `subcomplexLinearOrder hML` on the vertices of `M`, the inclusion of vertices
of `M ≤ L` is strictly monotone. -/
theorem strictMono_inclusion_subcomplexLinearOrder [LinearOrder L.vertices] (hML : M ≤ L) :
    letI := subcomplexLinearOrder hML
    StrictMono (Set.inclusion (vertices_mono hML)) :=
  fun _ _ h => h

/-- The image of a finite set of vertices of a subcomplex `M ≤ L` under the inclusion of vertex
schemes has the same points. -/
theorem map_subtype_image_addSingletonsMap_vertexSchemeInclusion [DecidableEq L.vertices]
    (hML : M ≤ L) (s : Finset M.vertices) :
    (s.image (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le)).map (Function.Embedding.subtype (· ∈ L.vertices)) =
        s.map (Function.Embedding.subtype (· ∈ M.vertices)) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_image, coe_addSingletonsMap, coe_vertexSchemeInclusion,
    Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩

/-- The image of a cell under the inclusion of vertex schemes of a subcomplex `M ≤ L` has the same
points. -/
theorem map_subtype_map_addSingletonsMap_vertexSchemeInclusion [DecidableEq L.vertices]
    (hML : M ≤ L) {k : ℕ}
    (s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (hs : Set.InjOn (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) (s.val.val : Set M.vertices)) :
    (s.map (addSingletonsMap (vertexSchemeInclusion hML) (vertexSchemeInclusion hML).map_le)
      hs).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) =
        s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) := by
  rw [RealizationCell.val_val_map, map_subtype_image_addSingletonsMap_vertexSchemeInclusion]

variable [LinearOrder L.vertices] [LinearOrder M.vertices]

/-- Let `M ≤ L` be a subcomplex whose vertex order makes the inclusion of vertices strictly
monotone. A cell `s` of the vertex scheme of `M` and a cell `t` of that of `L` with the same points
have the same vertices, read as points, in the same order. -/
theorem coe_vertexEmbedding_eq_of_strictMono (hML : M ≤ L)
    (hmono : StrictMono (Set.inclusion (vertices_mono hML))) {k : ℕ}
    (s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    (hst : s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) =
      t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) (i : Fin (k + 1)) :
    (s.vertexEmbedding i : E) = (t.vertexEmbedding i : E) := by
  have hf := strictMono_addSingletonsMap (by rwa [coe_vertexSchemeInclusion])
    (vertexSchemeInclusion hML).map_le
  obtain rfl : t = s.map _ hf.injective.injOn := RealizationCell.ext
    (Finset.map_injective (Function.Embedding.subtype _)
      (by rw [map_subtype_map_addSingletonsMap_vertexSchemeInclusion, hst]))
  rw [RealizationCell.vertexEmbedding_map s _ (hf.strictMonoOn _), Function.comp_apply,
    coe_addSingletonsMap, coe_vertexSchemeInclusion]

/-- Let `M ≤ L` be a subcomplex whose vertex order makes the inclusion of vertices strictly
monotone. The chain map of the inclusion sends a chain `c` of the vertex scheme of `M` to a chain
whose coefficient at a cell `t` is that of `c` at the cell `s` with the same points. -/
theorem map_addSingletonsMap_vertexSchemeInclusion_apply_of_map_subtype_eq {R : Type*} [Ring R]
    (hML : M ≤ L) (hmono : StrictMono (Set.inclusion (vertices_mono hML))) {k : ℕ}
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex) R k)
    {s : RealizationCell (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    (hst : s.val.val.map (Function.Embedding.subtype (· ∈ M.vertices)) =
      t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :
    TauCeti.OrderedSimplicialChain.map R (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) k c t = c s := by
  have hf := strictMono_addSingletonsMap (by rwa [coe_vertexSchemeInclusion])
    (vertexSchemeInclusion hML).map_le
  have ht : t = s.map _ hf.injective.injOn := RealizationCell.ext
    (Finset.map_injective (Function.Embedding.subtype _)
      (by rw [map_subtype_map_addSingletonsMap_vertexSchemeInclusion, hst]))
  rw [TauCeti.OrderedSimplicialChain.map_eq_lmapDomain_of_strictMonoOn R _
    (fun _ _ => hf.strictMonoOn _), Finsupp.lmapDomain_apply, ht]
  exact Finsupp.mapDomain_apply_of_injective (RealizationCell.map_injective hf.injective) _ s

/-- The chain map of the inclusion of vertex schemes of a subcomplex `M ≤ L` has coefficient `0`
at a cell of the vertex scheme of `L` whose points do not form a face of `M`. -/
theorem map_addSingletonsMap_vertexSchemeInclusion_apply_eq_zero {R : Type*} [Ring R]
    (hML : M ≤ L) {k : ℕ}
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons M.vertices M.vertexScheme.toPreAbstractSimplicialComplex) R k)
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    (ht : t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∉ M.faces) :
    TauCeti.OrderedSimplicialChain.map R (addSingletonsMap (vertexSchemeInclusion hML)
      (vertexSchemeInclusion hML).map_le) k c t = 0 := by
  by_contra hne
  obtain ⟨s, -, hs⟩ :=
    TauCeti.OrderedSimplicialChain.exists_mem_support_val_eq_image_of_mem_support_map
      (Finsupp.mem_support_iff.2 hne)
  refine ht ?_
  rw [hs, map_subtype_image_addSingletonsMap_vertexSchemeInclusion]
  exact map_subtype_mem_faces_of_realizationCell s

end Subcomplex

/-- The vertices of a cell of the vertex scheme of a geometric complex `L`, listed in increasing
order and read as points, are affinely independent. -/
theorem affineIndependent_vertexEmbedding_of_realizationCell {𝕜 E : Type*} [Ring 𝕜]
    [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E}
    [LinearOrder L.vertices] {k : ℕ}
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k) :
    AffineIndependent 𝕜 (fun i => (t.vertexEmbedding i : E)) := by
  have hf : Function.Injective fun i => (⟨t.vertexEmbedding i,
      Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i)⟩ :
        t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :=
    fun a b hab => by
      have := congrArg Subtype.val hab
      exact t.vertexEmbedding.injective (Subtype.val_injective this)
  exact (L.indep (map_subtype_mem_faces_of_realizationCell t)).comp_embedding ⟨_, hf⟩

/-- If a cell `τ` of the vertex scheme of a geometric complex `L` lies in a cell `t` with one
more vertex, then the vertices of `t`, read as points, form a cofacet in `L` of the face that
the vertices of `τ` form. -/
theorem map_subtype_mem_cofacets_of_realizationCell {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} {n : ℕ}
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hτt : τ.val.val ⊆ t.val.val) :
    t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) ∈
      L.cofacets (n + 1) (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))) :=
  mem_cofacets.2 ⟨map_subtype_mem_faces_of_realizationCell t,
    by rw [Finset.card_map, t.property], Finset.map_subset_map.2 hτt⟩

/-- Vertex `j` of a cell `s` of the vertex scheme of a geometric complex `L`, read as a point, is
not among the points of the face of `s` opposite to it. -/
theorem vertexEmbedding_notMem_map_subtype_face {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {L : SimplicialComplex 𝕜 E} [LinearOrder L.vertices] {n : ℕ}
    (s : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) (j : Fin (n + 2)) :
    (s.vertexEmbedding j : E) ∉
      (s.face j).val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) := fun hm => by
  obtain ⟨v, hv, hve⟩ := Finset.mem_map.1 hm
  rw [Function.Embedding.coe_subtype, Subtype.val_inj] at hve
  rw [hve, RealizationCell.face_val] at hv
  exact Finset.notMem_erase _ _ hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K L : SimplicialComplex ℝ E)
  [LinearOrder K.vertices] [LinearOrder L.vertices] {n : ℕ}

open scoped Classical in
/-- The `(n + 1)`-chain of the vertex scheme of a finite geometric complex `L` induced by an
`(n + 1)`-chain `c` of the vertex scheme of a geometric complex `K`, as a `ℤ`-linear map in `c`.
Its coefficient at an `(n + 1)`-simplex `t` of `L` is `c σ` times the sign comparing the vertices
of `t` with those of `σ`, each in increasing order, for an `(n + 1)`-simplex `σ` of `K` whose
convex hull contains that of `t`; it is `0` if there is no such `σ`. When `L` subdivides `K` and
`K` is pure of dimension `n + 1`, this `σ` exists and is unique. -/
noncomputable def subdivisionChain (hL : L.faces.Finite) :
    TauCeti.OrderedSimplicialChain
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1) →ₗ[ℤ]
      TauCeti.OrderedSimplicialChain
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1) :=
  haveI : Finite L.vertices := (finite_vertices hL).to_subtype
  { toFun := fun c => Finsupp.equivFunOnFinite.symm fun t =>
      if h : ∃ σ : RealizationCell
          (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
          convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
            convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) then
        c h.choose * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
          (fun i => (h.choose.vertexEmbedding i : E))
      else 0
    map_add' := fun c c' => by
      ext t
      rw [add_apply, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm]
      split_ifs
      · rw [add_apply, add_mul]
      · rw [add_zero]
    map_smul' := fun a c => by
      ext t
      rw [RingHom.id_apply, smul_apply, Finsupp.coe_equivFunOnFinite_symm,
        Finsupp.coe_equivFunOnFinite_symm]
      split_ifs
      · rw [smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
      · rw [smul_zero] }

open scoped Classical in
/-- The coefficient of `subdivisionChain K L hL c` at an `(n + 1)`-simplex `t` of `L`, as the
definition gives it. -/
theorem subdivisionChain_def (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    subdivisionChain K L hL c t =
      if h : ∃ σ : RealizationCell
          (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
          convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
            convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) then
        c h.choose * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
          (fun i => (h.choose.vertexEmbedding i : E))
      else 0 := (rfl)

variable {K L}

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- Two cells of the vertex scheme of `K` with `k + 1` vertices whose convex hulls both contain
that of a cell of the vertex scheme of `L` with `k + 1` vertices are equal. -/
theorem realizationCell_eq_of_convexHull_subset {k : ℕ}
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      k)
    {σ σ' : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      k}
    (hσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (hσ' : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ'.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    σ = σ' :=
  RealizationCell.ext <| Finset.map_injective _ <| eq_of_convexHull_subset_of_card_eq
    (map_subtype_mem_faces_of_realizationCell t) (map_subtype_mem_faces_of_realizationCell σ)
    (map_subtype_mem_faces_of_realizationCell σ')
    (by rw [Finset.card_map, Finset.card_map, t.property, σ.property])
    (by rw [Finset.card_map, Finset.card_map, t.property, σ'.property]) hσ hσ'

/-- **The coefficients of the induced chain.** The coefficient of `subdivisionChain K L hL c` at
an `(n + 1)`-simplex `t` of `L` is `c σ` times the sign comparing the vertices of `t` with those of
`σ`, each in increasing order, for any `(n + 1)`-simplex `σ` of `K` whose convex hull contains that
of `t`. -/
theorem subdivisionChain_apply_of_convexHull_subset (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (hσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    subdivisionChain K L hL c t = c σ * simplexSign ℝ (fun i => (t.vertexEmbedding i : E))
      (fun i => (σ.vertexEmbedding i : E)) := by
  have h : ∃ σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) :=
    ⟨σ, hσ⟩
  rw [subdivisionChain_def, dite_eq_left h,
    realizationCell_eq_of_convexHull_subset t h.choose_spec hσ]

/-- The coefficient of `subdivisionChain K L hL c` at an `(n + 1)`-simplex `t` of `L` is `0` when
the convex hull of `t` lies in that of no `(n + 1)`-simplex of `K`. -/
theorem subdivisionChain_apply_of_forall_not_subset (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (ht : ∀ σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      ¬convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    subdivisionChain K L hL c t = 0 := by
  rw [subdivisionChain_def, dite_eq_right_of_eq_false (eq_false fun h => ht _ h.choose_spec)]

/-- Each `(n + 1)`-simplex `t` of `L` in the support of `subdivisionChain K L hL c` has its convex
hull in that of an `(n + 1)`-simplex of `K` in the support of `c`. -/
theorem exists_mem_support_convexHull_subset_of_mem_support_subdivisionChain
    (hL : L.faces.Finite)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    (ht : t ∈ (subdivisionChain K L hL c).support) :
    ∃ σ ∈ c.support,
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  rw [Finsupp.mem_support_iff, subdivisionChain_def] at ht
  split_ifs at ht with h
  · exact ⟨h.choose, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul ht), h.choose_spec⟩
  · exact absurd rfl ht

/-- Each simplex of the support of the chain induced by a single simplex `σ` of `K`, with any
coefficient, lies in the convex hull of `σ`. -/
theorem convexHull_subset_of_mem_support_subdivisionChain_single (hL : L.faces.Finite)
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} {a : ℤ}
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    (ht : t ∈ (subdivisionChain K L hL (Finsupp.single σ a)).support) :
    convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  obtain ⟨σ', hσ', htσ⟩ :=
    exists_mem_support_convexHull_subset_of_mem_support_subdivisionChain hL ht
  rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hσ')] at htσ

/-- **The induced chain has unit coefficients.** Let `L` be a finite subdivision of a geometric
complex `K` that is pure of dimension `n + 1`. If every coefficient of an `(n + 1)`-chain `c` of
the vertex scheme of `K` is a unit, so is every coefficient of `subdivisionChain K L hL c`. -/
theorem isUnit_subdivisionChain_apply (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hc : ∀ σ, IsUnit (c σ))
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)) :
    IsUnit (subdivisionChain K L hL c t) := by
  obtain ⟨σ, hσ, hσn, htσ⟩ :=
    h.exists_card_eq_convexHull_subset_convexHull hK (map_subtype_mem_faces_of_realizationCell t)
  obtain ⟨σ', rfl⟩ := exists_realizationCell_map_subtype_eq hσ hσn
  rw [subdivisionChain_apply_of_convexHull_subset hL c t σ' htσ]
  exact (hc _).mul (Units.isUnit _)

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- The sign that relates the boundary coefficients of an `(n + 1)`-simplex `t` of `L` at its
facet `τ` and of an `(n + 1)`-simplex `σ` of `K` at its facet `ρ`, when the convex hull of `t`
lies in that of `σ` and the convex hull of `τ` in that of `ρ`. -/
private theorem simplexSign_mul_boundaryCell_eq
    (t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτt : τ.val.val ⊆ t.val.val) (hρσ : ρ.val.val ⊆ σ.val.val)
    (htσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    (simplexSign ℝ (fun i => (t.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) :
      ℤ) * boundaryCell ℤ t τ =
      boundaryCell ℤ σ ρ *
        simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
          (fun i => (ρ.vertexEmbedding i : E)) := by
  obtain ⟨i, rfl⟩ := (t.exists_face_eq_iff_subset τ).2 hτt
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).2 hρσ
  rw [boundaryCell_apply_face, boundaryCell_apply_face]
  have hpts : ∀ {V : Set E} (s : Finset V),
      ((s.map (Function.Embedding.subtype (· ∈ V)) : Finset E) : Set E) =
        Subtype.val '' (s : Set V) :=
    fun s => by rw [Finset.coe_map, Function.Embedding.coe_subtype]
  have hfacet := affineSpan_eq_of_convexHull_subset
    (map_subtype_mem_faces_of_realizationCell (t.face i))
    (map_subtype_mem_faces_of_realizationCell (σ.face j))
    (by rw [Finset.card_map, Finset.card_map, (t.face i).property, (σ.face j).property]) hτρ
  -- The vertex of `t` off `τ` lies strictly on the side of `ρ` of the vertex of `σ` off `ρ`.
  have hside : (affineSpan ℝ (((σ.face j).val.val.map
      (Function.Embedding.subtype (· ∈ K.vertices)) : Finset E) : Set E)).SSameSide
      (t.vertexEmbedding i : E) (σ.vertexEmbedding j : E) := by
    have hσins : (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) =
        insert (σ.vertexEmbedding j : E)
          ((σ.face j).val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
      conv_lhs => rw [← Finset.insert_erase (σ.vertexEmbedding_mem j), ← face_val]
      rw [Finset.coe_map, Finset.coe_insert, Set.image_insert_eq, ← Finset.coe_map,
        Function.Embedding.coe_subtype]
    refine AffineSubspace.sSameSide_of_mem_convexHull_insert (subset_affineSpan ℝ _)
      (Finset.coe_nonempty.2 (Finset.card_pos.1
        (by rw [Finset.card_map, (σ.face j).property]; omega)))
      (hσins ▸ htσ (subset_convexHull ℝ _
        (Finset.mem_coe.2 (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i))))) ?_
    rw [← hfacet]
    refine AffineIndependent.notMem_affineSpan_of_subset
      (L.indep (map_subtype_mem_faces_of_realizationCell t))
      (Finset.map_subset_map.2 hτt)
      (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i))
      (vertexEmbedding_notMem_map_subtype_face t i)
  have key := neg_one_pow_mul_simplexSign_orderEmbOfFin_eq (k := ℝ) (v := Subtype.val)
    (w := Subtype.val) t.property σ.property i j
    (by have := affineIndependent_vertexEmbedding_of_realizationCell t
        rw [coe_vertexEmbedding] at this
        exact this)
    (by rw [← coe_vertexEmbedding t, ← coe_vertexEmbedding σ, ← face_val,
      ← face_val, ← hpts, ← hpts]; exact hfacet)
    (by rw [← coe_vertexEmbedding t, ← coe_vertexEmbedding σ, ← face_val, ← hpts,
      hfacet]; exact hside)
  simp only [← coe_vertexEmbedding, ← face_val] at key
  have := congrArg Units.val key
  push_cast at this
  rw [mul_comm]
  exact this

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- The matching of `IsSubdivision.existsUnique_mem_cofacets_convexHull_subset`, read on the
cells of the vertex schemes. -/
private theorem existsUnique_realizationCell_convexHull_subset (h : L.IsSubdivision K)
    (hL : LocallyFinite fun f : L.faces => convexHull ℝ (f : Set E)) (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hρσ : ρ.val.val ⊆ σ.val.val) :
    ∃! t : RealizationCell
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      τ.val.val ⊆ t.val.val ∧
        convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  have hu := h.existsUnique_mem_cofacets_convexHull_subset hL hK
    (map_subtype_mem_faces_of_realizationCell τ) (by rw [Finset.card_map, τ.property])
    (by rw [Finset.card_map, ρ.property]) hτρ (map_subtype_mem_cofacets_of_realizationCell hρσ)
  obtain ⟨t', ht', ht'σ⟩ := hu.exists
  obtain ⟨ht'L, ht'k, hτt'⟩ := mem_cofacets.1 ht'
  obtain ⟨t, rfl⟩ := exists_realizationCell_map_subtype_eq ht'L ht'k
  refine ⟨t, ⟨Finset.map_subset_map.1 hτt', ht'σ⟩, fun s ⟨hτs, hsσ⟩ => ?_⟩
  refine RealizationCell.ext (Finset.map_injective (Function.Embedding.subtype _) ?_)
  exact hu.unique ⟨map_subtype_mem_cofacets_of_realizationCell hτs, hsσ⟩ ⟨ht', ht'σ⟩

omit [LinearOrder K.vertices] [LinearOrder L.vertices] in
/-- The other half of the matching, read on the cells of the vertex schemes: the convex hull of
each cofacet of `τ` lies in that of a cofacet of `ρ`. -/
private theorem exists_cofacet_realizationCell_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    {ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E))
    {t : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)} (hτt : τ.val.val ⊆ t.val.val) :
    ∃ σ : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      ρ.val.val ⊆ σ.val.val ∧
        convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
          convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) := by
  obtain ⟨σ', hσ', htσ'⟩ := h.exists_mem_cofacets_convexHull_subset hK
    (map_subtype_mem_faces_of_realizationCell τ) (by rw [Finset.card_map, τ.property])
    (map_subtype_mem_faces_of_realizationCell ρ) (by rw [Finset.card_map, ρ.property]) hτρ
    (map_subtype_mem_cofacets_of_realizationCell hτt)
  obtain ⟨hσ'K, hσ'k, hρσ'⟩ := mem_cofacets.1 hσ'
  obtain ⟨σ, rfl⟩ := exists_realizationCell_map_subtype_eq hσ'K hσ'k
  exact ⟨σ, Finset.map_subset_map.1 hρσ', htσ'⟩

open TauCeti.OrderedSimplicialChain in
/-- **The boundary of the induced chain over a codimension-one simplex.** Let `L` be a finite
subdivision of a geometric complex `K` that is pure of dimension `n + 1`, and `c` an
`(n + 1)`-chain of the vertex scheme of `K`. Let `τ` be an `n`-simplex of `L` whose convex hull
lies in that of an `n`-simplex `ρ` of `K`. Then the coefficient of `τ` in the boundary of
`subdivisionChain K L hL c` is the coefficient of `ρ` in the boundary of `c`, times the sign
comparing the vertices of `τ` with those of `ρ`, each in increasing order. -/
theorem boundary_subdivisionChain_apply_of_convexHull_subset (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (ρ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτρ : convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (ρ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    boundary ℤ n (subdivisionChain K L hL c) τ = boundary ℤ n c ρ *
      simplexSign ℝ (fun i => (τ.vertexEmbedding i : E)) (fun i => (ρ.vertexEmbedding i : E)) := by
  classical
  have hLf := locallyFinite_convexHull_of_finite hL
  -- Each `(n + 1)`-simplex `σ ⊇ ρ` of `K` receives exactly one cofacet of `τ`; each cofacet of `τ`
  -- lies in only one `(n + 1)`-simplex of `K` (`realizationCell_eq_of_convexHull_subset`).
  have hex := fun (σ : RealizationCell
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1))
      (hρσ : ρ.val.val ⊆ σ.val.val) =>
    (existsUnique_realizationCell_convexHull_subset h hLf hK hτρ hρσ).exists
  -- Matched simplices contribute the same term.
  have hterm : ∀ (t : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1))
      (σ : RealizationCell
        (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)),
      τ.val.val ⊆ t.val.val → ρ.val.val ⊆ σ.val.val →
      convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) →
      subdivisionChain K L hL c t * boundaryCell ℤ t τ =
        c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
          (fun i => (ρ.vertexEmbedding i : E)) := fun t σ hτt hρσ htσ => by
    rw [subdivisionChain_apply_of_convexHull_subset hL c t σ htσ, mul_assoc, mul_assoc,
      simplexSign_mul_boundaryCell_eq t σ τ ρ hτt hρσ htσ hτρ]
  have hτt : ∀ t, subdivisionChain K L hL c t * boundaryCell ℤ t τ ≠ 0 →
      τ.val.val ⊆ t.val.val := fun t ht => by
    by_contra hτt
    exact ht (by rw [boundaryCell_apply_eq_zero_of_not_subset ℤ t τ hτt, mul_zero])
  have hρσ : ∀ σ, c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
      (fun i => (ρ.vertexEmbedding i : E)) ≠ 0 → ρ.val.val ⊆ σ.val.val := fun σ hσ => by
    by_contra hρσ
    exact hσ (by rw [boundaryCell_apply_eq_zero_of_not_subset ℤ σ ρ hρσ, mul_zero, zero_mul])
  rw [boundary_apply, boundary_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  symm
  refine Finset.sum_bij_ne_zero (fun σ _ hσ => (hex σ (hρσ σ hσ)).choose)
    (fun σ _ hσ => ?_) (fun σ _ hσ σ' _ hσ' he => ?_) (fun t _ ht => ?_)
    (fun σ _ hσ => ?_)
  · obtain ⟨hτt, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    rw [← hterm _ σ hτt (hρσ σ hσ) htσ] at hσ
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hσ)
  · obtain ⟨-, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    obtain ⟨-, htσ'⟩ := (hex σ' (hρσ σ' hσ')).choose_spec
    rw [he] at htσ
    exact realizationCell_eq_of_convexHull_subset _ htσ htσ'
  · have hτt₀ := hτt t ht
    obtain ⟨σ, hρσ', htσ⟩ := exists_cofacet_realizationCell_convexHull_subset h hK hτρ hτt₀
    have hσ : c σ * boundaryCell ℤ σ ρ * simplexSign ℝ (fun i => (τ.vertexEmbedding i : E))
        (fun i => (ρ.vertexEmbedding i : E)) ≠ 0 := by
      rwa [← hterm t σ hτt₀ hρσ' htσ]
    obtain ⟨hτt', htσ'⟩ := (hex σ (hρσ σ hσ)).choose_spec
    exact ⟨σ, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul hσ)), hσ,
      (existsUnique_realizationCell_convexHull_subset h hLf hK hτρ (hρσ σ hσ)).unique
        ⟨hτt', htσ'⟩ ⟨hτt₀, htσ⟩⟩
  · obtain ⟨hτt, htσ⟩ := (hex σ (hρσ σ hσ)).choose_spec
    exact (hterm _ σ hτt (hρσ σ hσ) htσ).symm

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- The two terms of the boundary of the induced chain at an `n`-simplex `τ` of `L` lying in no
`n`-simplex of `K` cancel: if `t ≠ t'` are `(n + 1)`-simplices of `L` containing `τ`, and the
convex hull of `t` lies in that of an `(n + 1)`-simplex `σ` of `K`, their signs against `σ`,
weighted by their boundary coefficients at `τ`, add up to `0`. -/
theorem simplexSign_mul_boundaryCell_add_eq_zero (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1))
    {τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n}
    (hτ : ∀ ρ ∈ K.faces, ρ.card = n + 1 →
      ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E))
    {t t' : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1)}
    (htt' : t ≠ t') (hτt : τ.val.val ⊆ t.val.val) (hτt' : τ.val.val ⊆ t'.val.val)
    {σ : RealizationCell (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex)
      (n + 1)}
    (htσ : convexHull ℝ (t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
      convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) :
    (simplexSign ℝ (fun i => (t.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) :
      ℤ) * boundaryCell ℤ t τ +
      simplexSign ℝ (fun i => (t'.vertexEmbedding i : E)) (fun i => (σ.vertexEmbedding i : E)) *
        boundaryCell ℤ t' τ = 0 := by
  obtain ⟨i, rfl⟩ := (t.exists_face_eq_iff_subset τ).2 hτt
  obtain ⟨i', hi'⟩ := (t'.exists_face_eq_iff_subset (t.face i)).2 hτt'
  rw [boundaryCell_apply_face, ← hi', boundaryCell_apply_face]
  have hrange : ∀ {V : Set E} [LinearOrder V] (A : Finset V) (hA : A.card = n + 2),
      Set.range (Subtype.val ∘ A.orderEmbOfFin hA) =
        ((A.map (Function.Embedding.subtype (· ∈ V)) : Finset E) : Set E) := fun A hA => by
    rw [Set.range_comp, Finset.range_orderEmbOfFin, Finset.coe_map,
      Function.Embedding.coe_subtype]
  -- `t` has the affine span of `σ`, and the outer vertices of `t` and `t'` lie strictly on
  -- opposite sides of the affine span of `τ`.
  have hspan : affineSpan ℝ (Set.range (Subtype.val ∘ t.val.val.orderEmbOfFin t.property)) =
      affineSpan ℝ (Set.range (Subtype.val ∘ σ.val.val.orderEmbOfFin σ.property)) := by
    rw [hrange, hrange]
    exact affineSpan_eq_of_convexHull_subset (map_subtype_mem_faces_of_realizationCell t)
      (map_subtype_mem_faces_of_realizationCell σ)
      (by rw [Finset.card_map, Finset.card_map, t.property, σ.property]) htσ
  have hside := h.sOppSide_affineSpan_of_mem_cofacets hK
    (map_subtype_mem_faces_of_realizationCell (t.face i))
    (by rw [Finset.card_map, (t.face i).property]) hτ
    (map_subtype_mem_cofacets_of_realizationCell hτt)
    (map_subtype_mem_cofacets_of_realizationCell hτt')
    (fun he => htt' (RealizationCell.ext (Finset.map_injective _ he)))
    (Finset.mem_map_of_mem _ (t.vertexEmbedding_mem i))
    (vertexEmbedding_notMem_map_subtype_face t i)
    (Finset.mem_map_of_mem _ (t'.vertexEmbedding_mem i'))
    (hi' ▸ vertexEmbedding_notMem_map_subtype_face t' i')
  rw [Finset.coe_map, Function.Embedding.coe_subtype, face_val, coe_vertexEmbedding t,
    coe_vertexEmbedding t'] at hside
  have ht := affineIndependent_vertexEmbedding_of_realizationCell (𝕜 := ℝ) t
  have hσ := affineIndependent_vertexEmbedding_of_realizationCell (𝕜 := ℝ) σ
  rw [coe_vertexEmbedding] at ht hσ
  have key := congrArg Units.val
    (neg_one_pow_mul_simplexSign_orderEmbOfFin_eq_neg_of_sOppSide t.property t'.property ht hσ
      hspan
      (by rw [← coe_vertexEmbedding, ← coe_vertexEmbedding, ← face_val, ← face_val, hi'])
      hside)
  push_cast [Function.comp_def] at key
  rw [coe_vertexEmbedding t, coe_vertexEmbedding t', coe_vertexEmbedding σ]
  linear_combination key

open TauCeti.OrderedSimplicialChain RealizationCell in
/-- **The boundary of the induced chain away from the codimension-one simplices.** Let `L` be a
finite subdivision of a geometric complex `K` that is pure of dimension `n + 1`, and `c` an
`(n + 1)`-chain of the vertex scheme of `K`. If the convex hull of an `n`-simplex `τ` of `L` lies
in the convex hull of no face of `K` with `n + 1` vertices, then the coefficient of `τ` in the
boundary of `subdivisionChain K L hL c` is `0`. -/
theorem boundary_subdivisionChain_apply_eq_zero (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    (c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1))
    (τ : RealizationCell (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex)
      n)
    (hτ : ∀ ρ ∈ K.faces, ρ.card = n + 1 →
      ¬convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E)) :
    boundary ℤ n (subdivisionChain K L hL c) τ = 0 := by
  have hLf := locallyFinite_convexHull_of_finite hL
  have hτL := map_subtype_mem_faces_of_realizationCell τ
  have hτk : (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))).card = n + 1 := by
    rw [Finset.card_map, τ.property]
  have hlift : ∀ x ∈ L.cofacets (n + 1)
      (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices))),
      ∃ t : RealizationCell
        (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
        τ.val.val ⊆ t.val.val ∧ t.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) = x :=
    fun x hx => by
      obtain ⟨hxL, hxk, hτx⟩ := mem_cofacets.1 hx
      obtain ⟨t, rfl⟩ := exists_realizationCell_map_subtype_eq hxL hxk
      exact ⟨t, Finset.map_subset_map.1 hτx, rfl⟩
  -- There are two such cells, `t` and `t'`, both inside one `(n + 1)`-simplex `σ` of `K`.
  obtain ⟨σ, hσ, hσk, -, hset⟩ := h.exists_cofacets_eq_setOf_convexHull_subset hK hτL hτk hτ
  have h2 := h.ncard_cofacets_eq_two hLf hK hτL hτk hτ
  obtain ⟨x, y, hxy, hxy'⟩ := Set.ncard_eq_two.1 h2
  obtain ⟨t, hτt, rfl⟩ := hlift x (hxy' ▸ Set.mem_insert _ _)
  obtain ⟨t', hτt', rfl⟩ := hlift y (hxy' ▸ Set.mem_insert_of_mem _ rfl)
  have htt' : t ≠ t' := fun he => hxy (by rw [he])
  obtain ⟨σ, rfl⟩ := exists_realizationCell_map_subtype_eq hσ hσk
  have hsub : ∀ s : RealizationCell
      (addSingletons L.vertices L.vertexScheme.toPreAbstractSimplicialComplex) (n + 1),
      τ.val.val ⊆ s.val.val →
      convexHull ℝ (s.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (σ.val.val.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E) :=
    fun s hs => by
      have := map_subtype_mem_cofacets_of_realizationCell hs
      rw [hset] at this
      exact this.2.2.2
  rw [boundary_apply_eq_add_of_ncard_cofacets_eq_two _ htt' hτt hτt'
      ((ncard_cofacets_vertexScheme L (n + 1) τ.val.val).trans h2),
    subdivisionChain_apply_of_convexHull_subset hL c t _ (hsub t hτt),
    subdivisionChain_apply_of_convexHull_subset hL c t' _ (hsub t' hτt'), mul_assoc, mul_assoc,
    ← mul_add, simplexSign_mul_boundaryCell_add_eq_zero h hK hτ htt' hτt hτt' (hsub t hτt),
    mul_zero]

open TauCeti.OrderedSimplicialChain in
/-- **The induced chain of a relative top cycle is a relative top cycle.** Let `L` be a finite
subdivision of a geometric complex `K` that is pure of dimension `n + 1`. If the boundary of an
`(n + 1)`-chain `c` of the vertex scheme of `K` is supported on its pseudomanifold boundary, the
boundary of `subdivisionChain K L hL c` is supported on the pseudomanifold boundary of the vertex
scheme of `L`. -/
theorem subdivisionChain_mem_relativeTopCycles (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hc : c ∈ K.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ (n + 1)) :
    subdivisionChain K L hL c ∈
      L.vertexScheme.toPreAbstractSimplicialComplex.relativeTopCycles ℤ (n + 1) := by
  have hLf := locallyFinite_convexHull_of_finite hL
  rw [relativeTopCycles_succ_eq_comap, Submodule.mem_comap, mem_supportedOn_iff] at hc ⊢
  intro τ hτ
  have hτ0 := Finsupp.mem_support_iff.1 hτ
  -- `τ` lies in the convex hull of an `n`-simplex `ρ` of `K`, or the boundary vanishes at `τ`.
  by_cases hρ : ∃ ρ ∈ K.faces, ρ.card = n + 1 ∧
      convexHull ℝ (τ.val.val.map (Function.Embedding.subtype (· ∈ L.vertices)) : Set E) ⊆
        convexHull ℝ (ρ : Set E)
  · obtain ⟨ρ, hρK, hρk, hτρ⟩ := hρ
    obtain ⟨ρ', rfl⟩ := exists_realizationCell_map_subtype_eq hρK hρk
    rw [boundary_subdivisionChain_apply_of_convexHull_subset h hK hL c τ ρ' hτρ] at hτ0
    -- `ρ` lies in the boundary subcomplex of `K`, so `τ` lies in that of `L`.
    have hρb := hc ρ' (Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hτ0))
    rw [h.mem_pseudomanifoldBoundary_vertexScheme_iff hLf hK
      (addSingletons_le_iff.2 le_rfl τ.val.property)]
    exact hτρ.trans (Set.subset_biUnion_of_mem
      (u := fun ρ : Finset K.vertices =>
        convexHull ℝ (ρ.map (Function.Embedding.subtype (· ∈ K.vertices)) : Set E)) hρb)
  · push Not at hρ
    exact absurd (boundary_subdivisionChain_apply_eq_zero h hK hL c τ hρ) hτ0

/-- **The induced chain of a coherent orientation is coherent.** Let `L` be a finite subdivision
of a geometric complex `K` that is pure of dimension `n + 1`. If `c` is a coherent orientation of
the vertex scheme of `K`, then `subdivisionChain K L hL c` is a coherent orientation of the vertex
scheme of `L`. -/
theorem isCoherentOrientation_subdivisionChain (h : L.IsSubdivision K) (hK : K.IsPure (n + 1))
    (hL : L.faces.Finite)
    {c : TauCeti.OrderedSimplicialChain
      (addSingletons K.vertices K.vertexScheme.toPreAbstractSimplicialComplex) ℤ (n + 1)}
    (hc : K.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n c) :
    L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n
      (subdivisionChain K L hL c) := by
  rw [isCoherentOrientation_iff_mem_relativeTopCycles] at hc ⊢
  exact ⟨isUnit_subdivisionChain_apply h hK hL hc.1,
    subdivisionChain_mem_relativeTopCycles h hK hL hc.2⟩

/-- **A subdivision of a coherently oriented complex is coherently oriented.** Let `L` be a finite
subdivision of a geometric complex `K` that is pure of dimension `n + 1`. If the vertex scheme of
`K` has a coherent orientation, so does the vertex scheme of `L`. -/
theorem IsSubdivision.exists_isCoherentOrientation (h : L.IsSubdivision K)
    (hK : K.IsPure (n + 1)) (hL : L.faces.Finite)
    (hc : ∃ c, K.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n c) :
    ∃ c, L.vertexScheme.toPreAbstractSimplicialComplex.IsCoherentOrientation n c :=
  let ⟨_, hc⟩ := hc
  ⟨_, isCoherentOrientation_subdivisionChain h hK hL hc⟩

end Geometry.SimplicialComplex

end
