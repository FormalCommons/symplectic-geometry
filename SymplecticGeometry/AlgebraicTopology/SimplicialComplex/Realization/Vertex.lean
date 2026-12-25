/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.Data.Finsupp.Basic

/-!
# The vertices of a geometric complex as a type

For a geometric simplicial complex `L` in a module `E` over an ordered ring `𝕜`, the subtype
`L.vertices` inherits whatever order `E` carries: in a coordinate space `ι → ℝ`, the motivating
case, this is the pointwise order of functions. To order the vertices of `L` in another way, as an
ordered triangulation by the vertex scheme of `L` asks, this file gives them a type of their own,
`Geometry.SimplicialComplex.Vertex L`, which carries no order, and transports Tau Ceti's vertex
scheme `Geometry.SimplicialComplex.vertexScheme` and its realization onto it.

## Main definitions

* `Geometry.SimplicialComplex.Vertex`: the vertices of `L`, as a type of their own.
* `Geometry.SimplicialComplex.Vertex.equivVertices`: its identification with the subtype
  `L.vertices`.
* `Geometry.SimplicialComplex.Vertex.vertexScheme`: the vertex scheme of `L`, relabelled onto
  `Vertex L`.
* `Geometry.SimplicialComplex.Vertex.realizationHomeomorph`: the homeomorphism between its
  realization and that of Tau Ceti's vertex scheme of `L`.

## Main results

* `Geometry.SimplicialComplex.Vertex.mem_vertexScheme_iff`: the faces of the relabelled vertex
  scheme are the finite sets of vertices whose points span a simplex of `L`.
* `Geometry.SimplicialComplex.Vertex.exists_map_val_eq_of_mem_faces`: every simplex of `L` is
  the set of points of a finite set of vertices.
* `Geometry.SimplicialComplex.Vertex.realizationToAmbient_realizationHomeomorph`: the point of
  the ambient space that a point of the relabelled realization represents.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

/-- The vertices of a geometric simplicial complex `L` in a module `E`, as a type of their own: a
point of `E` together with the fact that it is a vertex of `L`. The subtype `L.vertices` of `E`
carries the order of `E`, if it has one, such as the pointwise order of functions when `E` is
`ι → ℝ`; this type has no order of its own, so that another order of the vertices can be put on it
without a second order on the same type. -/
@[ext]
structure Vertex {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (L : SimplicialComplex 𝕜 E) where
  /-- The vertex, as a point of the ambient module. -/
  val : E
  /-- The point is a vertex of `L`. -/
  property : val ∈ L.vertices

namespace Vertex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  (L : SimplicialComplex 𝕜 E)

/-- The vertices of `L`, as a type of their own, are the elements of the subtype `L.vertices`. -/
def equivVertices : Vertex L ≃ L.vertices where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivVertices_apply (v : Vertex L) : (equivVertices L v : E) = v.val :=
  (rfl)

@[simp]
theorem equivVertices_symm_apply_val (v : L.vertices) :
    ((equivVertices L).symm v).val = v :=
  (rfl)

variable {L} in
/-- A vertex of `L` is determined by its point of the ambient module. -/
theorem val_injective : Function.Injective (Vertex.val : Vertex L → E) :=
  fun _ _ => Vertex.ext

/-- Followed by the inclusion of the subtype `L.vertices`, the relabelling `equivVertices` is the
point of the ambient module of a vertex. -/
theorem equivVertices_toEmbedding_trans_subtype :
    (equivVertices L).toEmbedding.trans (Function.Embedding.subtype (· ∈ L.vertices)) =
      ⟨Vertex.val, val_injective⟩ :=
  Function.Embedding.ext fun v => by
    rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype,
      coe_equivVertices_apply, Function.Embedding.coeFn_mk]

instance [Finite L.vertices] : Finite (Vertex L) :=
  (equivVertices L).finite_iff.2 ‹_›

/-- The vertex scheme of `L` on `Vertex L`: Tau Ceti's `Geometry.SimplicialComplex.vertexScheme`,
on the subtype `L.vertices`, relabelled along `equivVertices`. Its faces are the finite sets of
vertices that span a simplex of `L` (`Geometry.SimplicialComplex.Vertex.mem_vertexScheme_iff`). -/
def vertexScheme : AbstractSimplicialComplex (Vertex L) :=
  open Classical in
  L.vertexScheme.mapEquiv (equivVertices L).symm

open Classical in
/-- The vertex scheme on `Vertex L` is the image of Tau Ceti's vertex scheme of `L` under the
inverse of `equivVertices`. -/
theorem vertexScheme_def : vertexScheme L = L.vertexScheme.mapEquiv (equivVertices L).symm :=
  (rfl)

theorem vertexScheme_toPreAbstractSimplicialComplex [DecidableEq (Vertex L)] :
    (vertexScheme L).toPreAbstractSimplicialComplex =
      L.vertexScheme.toPreAbstractSimplicialComplex.map (equivVertices L).symm := by
  -- The definition relabels with classical decidable equality; any other instance gives the
  -- same family of faces.
  rw [vertexScheme_def]
  convert AbstractSimplicialComplex.toPreAbstractSimplicialComplex_mapEquiv _ _

variable {L} in
/-- A finite set of vertices of `L` is a face of the vertex scheme on `Vertex L` exactly when its
points span a simplex of `L`. -/
@[simp]
theorem mem_vertexScheme_iff {σ : Finset (Vertex L)} :
    σ ∈ vertexScheme L ↔ σ.map ⟨Vertex.val, val_injective⟩ ∈ L.faces := by
  classical
  rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    vertexScheme_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_map_equiv_symm_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    SimplicialComplex.mem_vertexScheme_iff, Finset.map_map,
    equivVertices_toEmbedding_trans_subtype]

variable {L} in
/-- Every simplex of `L` is the set of points of a finite set of vertices of `L`. -/
theorem exists_map_val_eq_of_mem_faces {t : Finset E} (ht : t ∈ L.faces) :
    ∃ σ : Finset (Vertex L), σ.map ⟨Vertex.val, val_injective⟩ = t := by
  obtain ⟨ρ, -, rfl⟩ := mem_faces_iff_exists_mem_vertexScheme.1 ht
  refine ⟨ρ.map (equivVertices L).symm.toEmbedding, ?_⟩
  rw [Finset.map_map, ← equivVertices_toEmbedding_trans_subtype, ← Function.Embedding.trans_assoc]
  exact congrArg (Finset.map · ρ) (Function.Embedding.ext fun v => by simp)

open Classical in
/-- The relabelling `equivVertices`, as a simplicial map from the vertex scheme on `Vertex L` to
Tau Ceti's vertex scheme of `L`. -/
def toVertexScheme : PreAbstractSimplicialComplex.SimplicialMap
    (vertexScheme L).toPreAbstractSimplicialComplex
    L.vertexScheme.toPreAbstractSimplicialComplex :=
  L.vertexScheme.ofMapEquiv (equivVertices L).symm

open Classical in
@[simp]
theorem coe_toVertexScheme : ⇑(toVertexScheme L) = equivVertices L :=
  (AbstractSimplicialComplex.coe_ofMapEquiv _ _).trans (congrArg _ (Equiv.symm_symm _))

open Classical in
/-- The homeomorphism between the realization of the vertex scheme on `Vertex L` and that of Tau
Ceti's vertex scheme of `L`, which relabels barycentric coordinates along `equivVertices`
(`Geometry.SimplicialComplex.Vertex.realizationHomeomorph_apply_val`): the identification along
`Geometry.SimplicialComplex.Vertex.vertexScheme_def`, then the inverse of
`AbstractSimplicialComplex.realizationMapEquiv` along the inverse relabelling. -/
noncomputable def realizationHomeomorph :
    Realization (vertexScheme L) ≃ₜ Realization L.vertexScheme :=
  (Homeomorph.cast (fun K => Realization K) (vertexScheme_def L)).trans
    (L.vertexScheme.realizationMapEquiv (equivVertices L).symm).symm

@[simp]
theorem realizationHomeomorph_apply_val (y : Realization (vertexScheme L)) :
    (realizationHomeomorph L y).val = Finsupp.mapDomain (equivVertices L) y.val := by
  simp [realizationHomeomorph]

open Classical in
/-- `realizationHomeomorph` is the realization of the simplicial map `toVertexScheme`. -/
theorem realizationHomeomorph_apply (y : Realization (vertexScheme L)) :
    realizationHomeomorph L y = (toVertexScheme L).realizationMap y :=
  Subtype.ext <| by
    rw [realizationHomeomorph_apply_val,
      PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_toVertexScheme]

/-- For a real complex `K`, the point of the ambient space represented by a point `y` of the
realization of the vertex scheme on `Vertex K`, through `realizationHomeomorph`, is the
combination of the vertices with the barycentric coordinates of `y`. -/
theorem realizationToAmbient_realizationHomeomorph {F : Type*} [AddCommGroup F] [Module ℝ F]
    (K : SimplicialComplex ℝ F) (y : Realization (vertexScheme K)) :
    K.realizationToAmbient (realizationHomeomorph K y) =
      Finsupp.linearCombination ℝ Vertex.val y.val := by
  have h : Subtype.val ∘ equivVertices K = Vertex.val := funext (coe_equivVertices_apply K)
  rw [realizationToAmbient_apply, realizationHomeomorph_apply_val,
    Finsupp.linearCombination_mapDomain, h]

end Vertex

end Geometry.SimplicialComplex
