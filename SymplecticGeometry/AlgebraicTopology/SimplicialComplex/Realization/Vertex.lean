/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Geometric
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Convex
import SymplecticGeometry.Data.Finsupp.Basic
import SymplecticGeometry.Order.Extension.Common
import SymplecticGeometry.Order.Hom.Lift

/-!
# The vertices of a geometric complex as a type

For a geometric simplicial complex `L` in a module `E` over an ordered ring `𝕜`, the subtype
`L.vertices` inherits whatever order `E` carries: in a coordinate space `ι → ℝ`, the motivating
case, this is the pointwise order of functions. To order the vertices of `L` in another way, as an
ordered triangulation by the vertex scheme of `L` asks, this file gives them a type of their own,
`Geometry.SimplicialComplex.Vertex L`, which carries no order, and transports Tau Ceti's vertex
scheme `Geometry.SimplicialComplex.vertexScheme` and its realization onto it.

A map `f` that is injective on the space of `L` and affine on each closed simplex carries `L` to
Tau Ceti's image complex `L.map f hf haff`. It then identifies the vertex types of the two
complexes, as a simplicial isomorphism of their vertex schemes, and takes a point with given
barycentric coordinates to the point with the same coordinates on the image vertices, since on
each simplex `f` agrees with an affine map (`AbstractSimplicialComplex.apply_linearExtension`).
A linear order on the vertices of `L` is carried along this identification to the vertices of the
image, which have no order of their own.

For a subcomplex `N ≤ R`, the vertices of `N` are vertices of `R`
(`Geometry.SimplicialComplex.Vertex.inclusion`, which is injective). So an order on the vertices
of `N` extends to a linear order on the vertices of `R`
(`Geometry.SimplicialComplex.Vertex.extendLinearOrder`, chosen by
`exists_linearOrder_strictMono_of_injective`), for which `inclusion` is strictly monotone.
Carried along this inclusion, the vertex scheme of `N` is a subcomplex of that of `R`; when `N`
is the restriction `R.restrict B` to a set `B`, it is made of the faces of the vertex scheme of
`R` whose vertices lie in `B`. For an order of `R` that extends that of `N`,
`AbstractSimplicialComplex.orderIsoVerticesMap` then identifies `Vertex N`, with its order, with
the vertices of that subcomplex, and carries the faces of the one onto those of the other
(`AbstractSimplicialComplex.map_orderIsoVerticesMap`).

## Main definitions

* `Geometry.SimplicialComplex.Vertex`: the vertices of `L`, as a type of their own.
* `Geometry.SimplicialComplex.Vertex.equivVertices`: its identification with the subtype
  `L.vertices`.
* `Geometry.SimplicialComplex.Vertex.equivOfEq`: the identification of the vertex types of equal
  complexes.
* `Geometry.SimplicialComplex.Vertex.vertexScheme`: the vertex scheme of `L`, relabelled onto
  `Vertex L`.
* `Geometry.SimplicialComplex.Vertex.realizationHomeomorph`: the homeomorphism between its
  realization and that of Tau Ceti's vertex scheme of `L`.
* `Geometry.SimplicialComplex.Vertex.equivMap`: the bijection `v ↦ f v` from the vertices of `L`
  onto those of its image under a simplexwise affine injection `f`.
* `Geometry.SimplicialComplex.Vertex.mapLinearOrder`,
  `Geometry.SimplicialComplex.Vertex.orderIsoMap`: for a linear order on the vertices of `L`, the
  order that `equivMap` carries to the vertices of the image, and `equivMap` as an order
  isomorphism for it.
* `Geometry.SimplicialComplex.Vertex.inclusion`: for a subcomplex `N ≤ R`, the inclusion of the
  vertices of `N` into those of `R`.
* `Geometry.SimplicialComplex.Vertex.extendLinearOrder`: for a subcomplex `N ≤ R`, a linear order
  on the vertices of `R` that extends one on the vertices of `N` along `inclusion`.

## Main results

* `Geometry.SimplicialComplex.Vertex.mem_vertexScheme_iff`: the faces of the relabelled vertex
  scheme are the finite sets of vertices whose points span a simplex of `L`.
* `Geometry.SimplicialComplex.Vertex.exists_map_val_eq_of_mem_faces`: every simplex of `L` is
  the set of points of a finite set of vertices.
* `Geometry.SimplicialComplex.Vertex.realizationToAmbient_realizationHomeomorph`: the point of
  the ambient space that a point of the relabelled realization represents.
* `Geometry.SimplicialComplex.Vertex.map_equivMap`: `equivMap` carries the faces of the vertex
  scheme of `L` onto those of the vertex scheme of the image.
* `Geometry.SimplicialComplex.Vertex.apply_linearCombination_val`: `f` keeps the barycentric
  coordinates of a point, read on the vertices along `equivMap`.
* `Geometry.SimplicialComplex.Vertex.mem_map_inclusion_iff_of_restrict_eq`: for
  `R.restrict B = N`, the vertex scheme of `N`, carried along `inclusion`, is made of the faces of
  the vertex scheme of `R` whose vertices lie in `B`.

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

variable {L} in
/-- Equal complexes have the same vertices: the bijection `Vertex L ≃ Vertex L'` along an equality
`L = L'`, which keeps the point of each vertex. -/
def equivOfEq {L' : SimplicialComplex 𝕜 E} (h : L = L') : Vertex L ≃ Vertex L' where
  toFun v := ⟨v.val, h ▸ v.property⟩
  invFun v := ⟨v.val, h ▸ v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {L} in
@[simp]
theorem equivOfEq_apply_val {L' : SimplicialComplex 𝕜 E} (h : L = L') (v : Vertex L) :
    (equivOfEq h v).val = v.val :=
  (rfl)

variable {L} in
@[simp]
theorem equivOfEq_symm {L' : SimplicialComplex 𝕜 E} (h : L = L') :
    (equivOfEq h).symm = equivOfEq h.symm :=
  (rfl)

@[simp]
theorem equivOfEq_rfl : equivOfEq (rfl : L = L) = Equiv.refl (Vertex L) :=
  (rfl)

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
/-- The relabelling `equivOfEq h` along an equality `L = L'` carries the vertex scheme of `L` onto
that of `L'`. -/
theorem map_equivOfEq {L' : SimplicialComplex 𝕜 E} [DecidableEq (Vertex L')] (h : L = L') :
    (vertexScheme L).toPreAbstractSimplicialComplex.map (equivOfEq h).toEmbedding =
      (vertexScheme L').toPreAbstractSimplicialComplex := by
  subst h
  rw [equivOfEq_rfl, Equiv.coe_toEmbedding, Equiv.coe_refl, PreAbstractSimplicialComplex.map_id]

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

/-! ### The vertices of the image under a simplexwise affine injection -/

namespace Vertex

section Map

variable {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] (L : SimplicialComplex 𝕜 E) {f : E → F}
  (hf : Set.InjOn f L.space)
  (haff : ∀ s ∈ L.faces, ∃ g : E →ᵃ[𝕜] F, Set.EqOn f g (convexHull 𝕜 (s : Set E)))

/-- Let `f` be injective on the space of `L` and affine on each of its closed simplices. Then `f`
maps the vertices of `L` bijectively onto those of the image complex `L.map f hf haff`
(Tau Ceti's `Geometry.SimplicialComplex.map`). -/
def equivMap : Vertex L ≃ Vertex (L.map f hf haff) :=
  Equiv.ofBijective
    (fun v => ⟨f v.val, by rw [vertices_map]; exact Set.mem_image_of_mem f v.property⟩)
    ⟨fun v w h => Vertex.ext <| hf (L.vertices_subset_space v.property)
      (L.vertices_subset_space w.property) (congrArg Vertex.val h), fun w => by
      obtain ⟨x, hx, hxw⟩ := (Set.ext_iff.1 (vertices_map (hf := hf) (haff := haff)) w.val).1
        w.property
      exact ⟨⟨x, hx⟩, Vertex.ext hxw⟩⟩

@[simp]
theorem equivMap_apply_val (v : Vertex L) : (equivMap L hf haff v).val = f v.val :=
  (rfl)

/-- The inverse of `equivMap` sends a vertex of the image to its preimage under `f` in the space
of `L`. -/
theorem equivMap_symm_apply_val (w : Vertex (L.map f hf haff)) :
    ((equivMap L hf haff).symm w).val = Function.invFunOn f L.space w.val := by
  conv_rhs => rw [← Equiv.apply_symm_apply (equivMap L hf haff) w, equivMap_apply_val]
  exact (hf.leftInvOn_invFunOn (L.vertices_subset_space (Vertex.property _))).symm

/-- The inverse of `equivMap` sends the image `f v` of a vertex `v` of `L` back to `v`. -/
@[simp]
theorem equivMap_symm_mk_apply (v : Vertex L) (h) :
    (equivMap L hf haff).symm ⟨f v.val, h⟩ = v :=
  (equivMap L hf haff).symm_apply_eq.2 (Vertex.ext (equivMap_apply_val L hf haff v))

-- Not `@[simp]`: the head of its left side is the variable `f` (`warning.simp.varHead`).
/-- The map `f` sends the preimage under `equivMap` of a vertex `w` of the image to `w`. -/
theorem apply_equivMap_symm_apply_val (w : Vertex (L.map f hf haff)) :
    f ((equivMap L hf haff).symm w).val = w.val := by
  rw [← equivMap_apply_val L hf haff, Equiv.apply_symm_apply]

variable {L hf haff} in
/-- The points of the image of a finite set of vertices under `equivMap` are the images under `f`
of their points. -/
theorem map_val_image_equivMap [DecidableEq (Vertex (L.map f hf haff))] [DecidableEq F]
    (σ : Finset (Vertex L)) :
    (σ.image (equivMap L hf haff)).map ⟨Vertex.val, val_injective⟩ =
      (σ.map ⟨Vertex.val, val_injective⟩).image f := by
  ext x
  simp

/-- The bijection of vertices `equivMap` carries the faces of the vertex scheme of `L` onto those
of the vertex scheme of the image `L.map f hf haff`. -/
theorem map_equivMap [DecidableEq (Vertex (L.map f hf haff))] :
    (vertexScheme L).toPreAbstractSimplicialComplex.map (equivMap L hf haff).toEmbedding =
      (vertexScheme (L.map f hf haff)).toPreAbstractSimplicialComplex := by
  classical
  refine SetLike.ext fun τ => ?_
  simp only [PreAbstractSimplicialComplex.mem_map_iff, mem_toPreAbstractSimplicialComplex,
    Equiv.coe_toEmbedding, mem_vertexScheme_iff, mem_map_faces]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, hσ, by rw [map_val_image_equivMap, Finset.coe_image]⟩
  · rintro ⟨s, hs, hsτ⟩
    obtain ⟨σ, rfl⟩ := exists_map_val_eq_of_mem_faces hs
    refine ⟨σ, hs, Finset.map_injective
      (⟨Vertex.val, val_injective⟩ : Vertex (L.map f hf haff) ↪ F) ?_⟩
    rw [map_val_image_equivMap, ← Finset.coe_inj, Finset.coe_image, hsτ]

variable {hf haff} {N : SimplicialComplex 𝕜 F} [LinearOrder (Vertex L)]

/-- Let `f` be injective on the space of `L` and affine on each of its closed simplices, and let
`N` be the image complex `L.map f hf haff`. This is the order of the vertices of `L`, carried to
the vertices of `N` along `v ↦ f v` (`equivMap`). It is not an instance, since `Vertex N` may
carry other orders. -/
@[implicit_reducible]
def mapLinearOrder (hN : L.map f hf haff = N) : LinearOrder (Vertex N) :=
  LinearOrder.lift' ((equivMap L hf haff).trans (Equiv.cast (congrArg Vertex hN))).symm
    (Equiv.injective _)

/-- The bijection `v ↦ f v` from the vertices of `L` onto those of the image complex
`N = L.map f hf haff`, as an order isomorphism for the order of `Vertex L` and the order
`mapLinearOrder` that it carries to `N`. -/
def orderIsoMap (hN : L.map f hf haff = N) :
    @OrderIso (Vertex L) (Vertex N) _ (mapLinearOrder L hN).toLE :=
  -- `mapLinearOrder` is the order that this bijection carries from `Vertex L`.
  ((equivMap L hf haff).trans (Equiv.cast (congrArg Vertex hN))).toOrderIsoLift

/-- The bijection underlying `orderIsoMap` is `equivMap`, read in `Vertex N` along
`L.map f hf haff = N`. -/
theorem orderIsoMap_toEquiv (hN : L.map f hf haff = N) :
    (orderIsoMap L hN).toEquiv = (equivMap L hf haff).trans (Equiv.cast (congrArg Vertex hN)) :=
  Equiv.toOrderIsoLift_toEquiv _

/-- The order isomorphism `orderIsoMap` sends a vertex `v` of `L` to `f v`. -/
@[simp]
theorem orderIsoMap_apply_val (hN : L.map f hf haff = N) (v : Vertex L) :
    (orderIsoMap L hN v).val = f v.val := by
  let _ := mapLinearOrder L hN
  rw [← OrderIso.coe_toEquiv, orderIsoMap_toEquiv]
  subst hN
  rw [Equiv.trans_apply, Equiv.cast_apply, cast_eq, equivMap_apply_val]

/-- **The order of the vertices of the image.** Two vertices `f v` and `f w` of the image complex
`N = L.map f hf haff` compare, for `mapLinearOrder`, as the vertices `v` and `w` of `L`. -/
theorem mapLinearOrder_le_iff (hN : L.map f hf haff = N) (v w : Vertex L) :
    (mapLinearOrder L hN).le (orderIsoMap L hN v) (orderIsoMap L hN w) ↔ v ≤ w :=
  letI := mapLinearOrder L hN
  (orderIsoMap L hN).le_iff_le

end Map

/-- Let `f` be injective on the space of a real complex `L` and affine on each of its closed
simplices. For a point `y` of the realization of the vertex scheme of `L`, `f` sends the point of
the ambient space with barycentric coordinates `y` to the point with the same barycentric
coordinates on the image vertices, carried along `equivMap`. -/
theorem apply_linearCombination_val {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] {L : SimplicialComplex ℝ E} {f : E → F} {hf : Set.InjOn f L.space}
    {haff : ∀ s ∈ L.faces, ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g (convexHull ℝ (s : Set E))}
    (y : Realization (vertexScheme L)) :
    f (Finsupp.linearCombination ℝ Vertex.val y.val) =
      Finsupp.linearCombination ℝ Vertex.val (Finsupp.mapDomain (equivMap L hf haff) y.val) := by
  have h (σ : Finset (Vertex L)) (hσ : σ ∈ vertexScheme L) :
      ∃ g : E →ᵃ[ℝ] F, Set.EqOn f g (convexHull ℝ (Vertex.val '' (σ : Set (Vertex L)))) := by
    simpa using haff _ (mem_vertexScheme_iff.1 hσ)
  have hy := apply_linearExtension h y
  rw [linearExtension_apply, linearExtension_apply] at hy
  have hval : Vertex.val ∘ equivMap L hf haff = f ∘ Vertex.val :=
    funext (equivMap_apply_val L hf haff)
  rw [hy, Finsupp.linearCombination_mapDomain, hval]

end Vertex

/-! ### The vertices of a subcomplex -/

namespace Vertex

section Inclusion

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {N R : SimplicialComplex 𝕜 E}

/-- For a subcomplex `N ≤ R`, the inclusion of the vertices of `N` into those of `R`, which keeps
the point of each vertex. -/
def inclusion (h : N ≤ R) (v : Vertex N) : Vertex R :=
  ⟨v.val, vertices_mono h v.property⟩

@[simp]
theorem inclusion_val (h : N ≤ R) (v : Vertex N) : (inclusion h v).val = v.val :=
  (rfl)

theorem inclusion_injective (h : N ≤ R) : Function.Injective (inclusion h) :=
  fun v w hvw => Vertex.ext <| by
    rw [← inclusion_val h v, ← inclusion_val h w, hvw]

/-- For a subcomplex `N ≤ R` and a linear order on the vertices of `N`, a linear order on the
vertices of `R` for which `inclusion` is strictly monotone
(`strictMono_inclusion_extendLinearOrder`). It is chosen, and is not an instance. -/
@[implicit_reducible]
def extendLinearOrder (h : N ≤ R) [LinearOrder (Vertex N)] : LinearOrder (Vertex R) :=
  (exists_linearOrder_strictMono_of_injective (inclusion_injective h)).choose

/-- The inclusion of the vertices of a subcomplex `N ≤ R` is strictly monotone for a linear order
on the vertices of `N` and the order `extendLinearOrder` that extends it to those of `R`. -/
theorem strictMono_inclusion_extendLinearOrder (h : N ≤ R) [LinearOrder (Vertex N)] :
    letI := extendLinearOrder h
    StrictMono (inclusion h) :=
  (exists_linearOrder_strictMono_of_injective (inclusion_injective h)).choose_spec

variable [DecidableEq (Vertex R)]

/-- The points of the image of a finite set of vertices of `N` under `inclusion` are those of the
set. -/
theorem map_val_image_inclusion (h : N ≤ R) (σ : Finset (Vertex N)) :
    (σ.image (inclusion h)).map ⟨Vertex.val, val_injective⟩ =
      σ.map ⟨Vertex.val, val_injective⟩ := by
  ext x
  simp

/-- For a subcomplex `N ≤ R`, a finite set of vertices of `R` is a face of the vertex scheme of
`N`, carried to the vertices of `R` along `inclusion`, exactly when its points span a simplex
of `N`. -/
theorem mem_map_inclusion_iff (h : N ≤ R) {σ : Finset (Vertex R)} :
    σ ∈ (vertexScheme N).toPreAbstractSimplicialComplex.map (inclusion h) ↔
      σ.map ⟨Vertex.val, val_injective⟩ ∈ N.faces := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    rw [map_val_image_inclusion]
    exact mem_vertexScheme_iff.1 hτ
  · intro hσ
    obtain ⟨τ, hτ⟩ := exists_map_val_eq_of_mem_faces hσ
    refine ⟨τ, mem_vertexScheme_iff.2 (hτ ▸ hσ), Finset.map_injective
      (⟨Vertex.val, val_injective⟩ : Vertex R ↪ E) ?_⟩
    rw [map_val_image_inclusion, hτ]

/-- For a subcomplex `N ≤ R`, the vertex scheme of `N`, carried to the vertices of `R` along
`inclusion`, is a subcomplex of the vertex scheme of `R`. -/
theorem map_inclusion_le (h : N ≤ R) :
    (vertexScheme N).toPreAbstractSimplicialComplex.map (inclusion h) ≤
      (vertexScheme R).toPreAbstractSimplicialComplex := fun _ hσ =>
  mem_vertexScheme_iff.2 (h ((mem_map_inclusion_iff h).1 hσ))

/-- **The faces of a restriction.** If `N` is the restriction `R.restrict B` of `R` to a set `B`,
the vertex scheme of `N`, carried to the vertices of `R` along `inclusion`, is made of the faces of
the vertex scheme of `R` all of whose vertices lie in `B`. -/
theorem mem_map_inclusion_iff_of_restrict_eq {B : Set E} (h : N ≤ R) (hRN : R.restrict B = N)
    {σ : Finset (Vertex R)} :
    σ ∈ (vertexScheme N).toPreAbstractSimplicialComplex.map (inclusion h) ↔
      σ ∈ vertexScheme R ∧ ∀ v ∈ σ, v.val ∈ B := by
  rw [mem_map_inclusion_iff, ← hRN, mem_restrict_faces, mem_vertexScheme_iff, Finset.coe_map,
    Set.image_subset_iff]
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_preimage, Function.Embedding.coeFn_mk]

end Inclusion

end Vertex

end Geometry.SimplicialComplex
