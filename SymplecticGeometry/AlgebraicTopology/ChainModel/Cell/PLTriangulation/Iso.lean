/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.ToPLCell

/-!
# Transporting stratified PL triangulations along PL homeomorphisms

Let `φ : PLHomeomorph t₀ t₁` be a piecewise-linear homeomorphism between spaces with ordered
triangulations and strata `stratum : M → I`, `stratum' : N → J`, and let `e : I ≃o J` be an order
isomorphism that `φ` respects: `stratum' (φ x) = e (stratum x)`. Then each stratified PL
triangulation `T` of `(M, t₀, stratum)`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`) is carried to one of
`(N, t₁, stratum')`, `T.map φ e h`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`). Its triangulation is
that of `T` pushed forward along `φ` (`SymplecticGeometry.OrderedTriangulation.map`), so it has the
vertices and the complex of `T`, and its subcomplex at `t : J` is that of `T` at `e.symm t`. The
identity of `N` is piecewise linear from `t₁` to it, since read back in `M` it is `φ⁻¹` followed by
the identity of `M` from `t₀` to the triangulation of `T`.

Transport along the identity is the identity, transport along a composite is the composite of the
transports, and `φ`, `φ.symm` give inverse bijections
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`).

For cells, an isomorphism `f : X ⟶ Y` gives the transport of PL triangulations
`SymplecticGeometry.PLCell.PLTriangulation.map`, the specialization to `f.toPLHomeomorph` and
`f.idxIso`. The homeomorphism of `f`, with the bijection `f.idxIso` of strata, is also an
isomorphism of cells from the cell triangulated by `T` to the cell triangulated by `T.map f`
(`SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`): it is piecewise linear, from a
triangulation to its push-forward, by `SymplecticGeometry.OrderedTriangulation.PLHomeomorph.ofMap`.

Transport commutes with restriction to the boundary
(`SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_map`): restricting `T.map f` to the
boundary of `Y` gives the restriction of `T` to the boundary of `X`, carried along `f` as a map
of boundaries (`SymplecticGeometry.PLCell.BoundaryPLTriangulation.map`). Both sides have the
vertices and the complex of the boundary subcomplex of `T`, so it comes down to restriction of
an ordered triangulation commuting with its push-forward
(`SymplecticGeometry.OrderedTriangulation.map_restrict`).

## Main definitions

* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map`: the transport of a
  stratified PL triangulation along a piecewise-linear homeomorphism and an order isomorphism of
  the strata.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`: the bijection of
  stratified PL triangulations that the transport gives.
* `SymplecticGeometry.PLCell.PLTriangulation.map`: the transport of a PL triangulation of a cell
  along an isomorphism of cells.
* `SymplecticGeometry.PLCell.PLTriangulation.mapEquiv`: the bijection of PL triangulations that
  an isomorphism of cells gives.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso`: the isomorphism of the triangulated
  cells, with the map of `f`.

## Main results

* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_refl`: transport along
  the identity is the identity.
* `SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map_map`: transport along `φ`
  and then `ψ` is transport along `φ.trans ψ`.
* `SymplecticGeometry.PLCell.PLTriangulation.map_id`: transport along `𝟙 X` is the identity.
* `SymplecticGeometry.PLCell.PLTriangulation.map_comp`: transport along `f ≫ g` is transport
  along `f` and then `g`.
* `SymplecticGeometry.PLCell.PLTriangulation.map_map_inv`,
  `SymplecticGeometry.PLCell.PLTriangulation.map_inv_map`: transport along `f` and along `inv f`
  are inverse to each other.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso_apply`: the isomorphism of the
  triangulated cells maps a point as `f` does.
* `SymplecticGeometry.PLCell.PLTriangulation.toPLCellMapIso_idxIso`: it acts on strata by
  `f.idxIso`.
* `SymplecticGeometry.PLCell.PLTriangulation.isoToPLCell_comp_toPLCellMapIso`: it is the
  isomorphism that makes the square with `isoToPLCell` and `f` commute.
* `SymplecticGeometry.PLCell.PLTriangulation.restrictBoundary_map`: transport commutes with
  restriction to the boundary.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace OrderedTriangulation

universe u v

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {I J K : Type v} [Preorder I] [Preorder J] [Preorder K]
  {t₀ : OrderedTriangulation M} {t₁ : OrderedTriangulation N} {t₂ : OrderedTriangulation P}
  {stratum : M → I} {stratum' : N → J} {stratum'' : P → K}

namespace StratifiedPLTriangulation

/-- The **transport of a stratified PL triangulation** `T` along a piecewise-linear homeomorphism
`φ` and an order isomorphism `e` of the strata that `φ` respects: the triangulation of `T` pushed
forward along `φ`, with the subcomplex of `T` at `e.symm t` as the subcomplex of `t`. The body is
exposed so that its triangulation and subcomplexes are these by definition. -/
@[expose]
def map (T : t₀.StratifiedPLTriangulation stratum) (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : t₁.StratifiedPLTriangulation stratum' where
  triangulation := T.triangulation.map φ.toHomeomorph
  isPLMap_id := by
    rw [isPLMap_map_right_iff, Function.comp_id, PLHomeomorph.coe_toHomeomorph_symm]
    exact T.isPLMap_id.comp φ.symm.isPLMap
  subcomplex t := T.subcomplex (e.symm t)
  subcomplex_le _ := T.subcomplex_le _
  stratum_le_iff y t := by
    have := T.stratum_le_iff (φ.symm y) (e.symm t)
    rw [OrderIso.le_symm_apply, ← h, PLHomeomorph.apply_symm_apply] at this
    rw [map_e, Homeomorph.symm_trans_apply, PLHomeomorph.coe_toHomeomorph_symm]
    -- The complex of the push-forward is that of `T` by the definition of
    -- `OrderedTriangulation.map`, which states it in no lemma.
    exact this

variable (T : t₀.StratifiedPLTriangulation stratum)

/-- The triangulation of the transport of `T` along `φ` is that of `T`, pushed forward along
`φ`. -/
@[simp]
theorem map_triangulation (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).triangulation = T.triangulation.map φ.toHomeomorph :=
  (rfl)

/-- The subcomplex of `t` in the transport of `T` along `φ` and `e` is the subcomplex of
`e.symm t` in `T`. -/
@[simp]
theorem map_subcomplex (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (t : J) :
    (T.map φ e h).subcomplex t = T.subcomplex (e.symm t) :=
  (rfl)

/-- Transport along the identity is the identity. -/
@[simp]
theorem map_refl (h : ∀ x, stratum (PLHomeomorph.refl t₀ x) = OrderIso.refl I (stratum x)) :
    T.map (PLHomeomorph.refl t₀) (OrderIso.refl I) h = T :=
  ext <| by rw [map_triangulation, PLHomeomorph.refl_toHomeomorph, OrderedTriangulation.map_refl]

/-- Transport along `φ` and `e`, then along `ψ` and `e'`, is transport along `φ.trans ψ` and
`e.trans e'`. -/
@[simp]
theorem map_map (φ : PLHomeomorph t₀ t₁) (e : I ≃o J) (h : ∀ x, stratum' (φ x) = e (stratum x))
    (ψ : PLHomeomorph t₁ t₂) (e' : J ≃o K) (h' : ∀ y, stratum'' (ψ y) = e' (stratum' y)) :
    (T.map φ e h).map ψ e' h' = T.map (φ.trans ψ) (e.trans e') (fun x => by
      rw [PLHomeomorph.trans_apply, h', h, OrderIso.trans_apply]) :=
  ext <| by
    rw [map_triangulation, map_triangulation, map_triangulation, PLHomeomorph.trans_toHomeomorph,
      OrderedTriangulation.map_map]

/-- Transport along `φ` and `e`, then along their inverses, is the identity. -/
theorem map_symm_map (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    (T.map φ e h).map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h) = T :=
  ext <| by
    rw [map_triangulation, map_triangulation, OrderedTriangulation.map_map,
      PLHomeomorph.symm_toHomeomorph, Homeomorph.self_trans_symm, OrderedTriangulation.map_refl]

/-- Transport along the inverses of `φ` and `e`, then along `φ` and `e`, is the identity. -/
theorem map_map_symm (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (T : t₁.StratifiedPLTriangulation stratum') :
    (T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h)).map φ e h = T :=
  ext <| by
    rw [map_triangulation, map_triangulation, OrderedTriangulation.map_map,
      PLHomeomorph.symm_toHomeomorph, Homeomorph.symm_trans_self, OrderedTriangulation.map_refl]

/-- The **bijection of stratified PL triangulations** that a piecewise-linear homeomorphism `φ`
and an order isomorphism `e` of the strata that it respects give: the transport along `φ` and
`e`, with the transport along their inverses as inverse. -/
def mapEquiv (φ : PLHomeomorph t₀ t₁) (e : I ≃o J) (h : ∀ x, stratum' (φ x) = e (stratum x)) :
    t₀.StratifiedPLTriangulation stratum ≃ t₁.StratifiedPLTriangulation stratum' where
  toFun T := T.map φ e h
  invFun T := T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h)
  left_inv T := T.map_symm_map φ e h
  right_inv T := map_map_symm φ e h T

@[simp]
theorem mapEquiv_apply (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) : mapEquiv φ e h T = T.map φ e h :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (φ : PLHomeomorph t₀ t₁) (e : I ≃o J)
    (h : ∀ x, stratum' (φ x) = e (stratum x)) (T : t₁.StratifiedPLTriangulation stratum') :
    (mapEquiv φ e h).symm T = T.map φ.symm e.symm (PLHomeomorph.stratum_symm_apply h) :=
  (rfl)

end StratifiedPLTriangulation

end OrderedTriangulation

open OrderedTriangulation (PLHomeomorph StratifiedPLTriangulation)

namespace PLCell

namespace PLTriangulation

universe u

variable {X Y Z : PLCell.{u}}

/-- The **transport of a PL triangulation** `T` of a cell `X` along an isomorphism of cells
`f : X ⟶ Y`: the transport of the stratified PL triangulation `T` along the piecewise-linear
homeomorphism `f.toPLHomeomorph` and the order isomorphism `f.idxIso` of the strata. The body is
exposed so that its triangulation is the push-forward of that of `T` by definition, as the target
of `toPLCellMapIso` needs. -/
@[expose]
def map (T : X.PLTriangulation) (f : X ⟶ Y) : Y.PLTriangulation :=
  StratifiedPLTriangulation.map T f.toPLHomeomorph f.idxIso f.stratum_apply'

variable (T : X.PLTriangulation)

theorem map_def (f : X ⟶ Y) :
    T.map f = StratifiedPLTriangulation.map T f.toPLHomeomorph f.idxIso f.stratum_apply' :=
  (rfl)

/-- The triangulation of the transport of `T` along `f` is that of `T`, pushed forward along the
homeomorphism of `f`. -/
@[simp]
theorem map_triangulation (f : X ⟶ Y) :
    (T.map f).triangulation = T.triangulation.map f.toPLHomeomorph.toHomeomorph := by
  rw [map_def, StratifiedPLTriangulation.map_triangulation]

/-- The subcomplex of a stratum `t` in the transport of `T` along `f` is the subcomplex of
`f.idxIso.symm t` in `T`. -/
@[simp]
theorem map_subcomplex (f : X ⟶ Y) (t : Y.Idx) :
    (T.map f).subcomplex t = T.subcomplex (f.idxIso.symm t) :=
  (rfl)

/-- Transport along the identity of `X` is the identity. -/
@[simp]
theorem map_id : T.map (𝟙 X) = T := by
  simp only [map_def, id_toPLHomeomorph, id_idxIso, StratifiedPLTriangulation.map_refl]

/-- Transport along a composite `f ≫ g` is the transport along `f`, followed by the transport
along `g`. -/
@[simp]
theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) : T.map (f ≫ g) = (T.map f).map g := by
  simp only [map_def, comp_toPLHomeomorph, comp_idxIso, StratifiedPLTriangulation.map_map]

/-- Transport along `f` and then along `inv f` is the identity. -/
@[simp]
theorem map_map_inv (f : X ⟶ Y) : (T.map f).map (inv f) = T := by
  rw [← map_comp, IsIso.hom_inv_id, map_id]

/-- Transport along `inv f` and then along `f` is the identity. -/
@[simp]
theorem map_inv_map (f : X ⟶ Y) (T : Y.PLTriangulation) : (T.map (inv f)).map f = T := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

/-- The **bijection of PL triangulations** that an isomorphism of cells `f : X ⟶ Y` gives: the
transport along `f`, with the transport along `inv f` as inverse. -/
def mapEquiv (f : X ⟶ Y) : X.PLTriangulation ≃ Y.PLTriangulation where
  toFun T := T.map f
  invFun T := T.map (inv f)
  left_inv T := T.map_map_inv f
  right_inv T := T.map_inv_map f

@[simp]
theorem mapEquiv_apply (f : X ⟶ Y) : mapEquiv f T = T.map f :=
  (rfl)

@[simp]
theorem mapEquiv_symm_apply (f : X ⟶ Y) (T : Y.PLTriangulation) :
    (mapEquiv f).symm T = T.map (inv f) :=
  (rfl)

/-- The bijection of PL triangulations that an isomorphism of cells `f` gives is the bijection of
stratified PL triangulations that `f.toPLHomeomorph` and `f.idxIso` give. -/
theorem mapEquiv_eq (f : X ⟶ Y) :
    mapEquiv f = StratifiedPLTriangulation.mapEquiv f.toPLHomeomorph f.idxIso f.stratum_apply' :=
  Equiv.ext fun T => by
    rw [mapEquiv_apply, StratifiedPLTriangulation.mapEquiv_apply, map_def]

/-- The **isomorphism of the triangulated cells** that an isomorphism of cells `f : X ⟶ Y` gives,
from the cell triangulated by `T` to the cell triangulated by the transport of `T` along `f`: the
homeomorphism of `f`, piecewise linear from the triangulation of `T` to its push-forward, with the
bijection `f.idxIso` of strata. -/
def toPLCellMapIso (f : X ⟶ Y) : T.toPLCell ⟶ (T.map f).toPLCell where
  toPLHomeomorph := PLHomeomorph.ofMap T.triangulation f.toPLHomeomorph.toHomeomorph
  idxIso := f.idxIso
  stratum_apply' x :=
    (congrArg Y.stratum ((congrFun (PLHomeomorph.coe_ofMap _ _) x).trans
      (congrFun f.toPLHomeomorph.coe_toHomeomorph x))).trans (f.stratum_apply' x)

/-- The piecewise-linear homeomorphism underlying the isomorphism of the cells triangulated by
`T` and by its transport along `f` is the homeomorphism of `f`, from the triangulation of `T` to
its push-forward. -/
@[simp]
theorem toPLCellMapIso_toPLHomeomorph (f : X ⟶ Y) :
    (T.toPLCellMapIso f).toPLHomeomorph =
      PLHomeomorph.ofMap T.triangulation f.toPLHomeomorph.toHomeomorph :=
  (rfl)

/-- The isomorphism of the cells triangulated by `T` and by its transport along `f` maps a point
as `f` does. -/
@[simp]
theorem toPLCellMapIso_apply (f : X ⟶ Y) (x : X) :
    -- The domain of the coercion is the carrier of `X`, not that of `T.toPLCell`: `simp` reduces
    -- the latter to the former before it rewrites, so only this form matches its goals.
    @DFunLike.coe _ X _ _ (ConcreteCategory.hom (T.toPLCellMapIso f)) x = f x := by
  simp only [← Iso.coe_toPLHomeomorph, toPLCellMapIso_toPLHomeomorph]
  -- `PLHomeomorph.coe_ofMap` is used through `congrFun`: `rw` and `simp` do not see the target
  -- triangulation of `PLHomeomorph.ofMap` as that of `(T.map f).toPLCell` at reducible
  -- transparency.
  exact (congrFun (PLHomeomorph.coe_ofMap _ _) x).trans
    (congrFun f.toPLHomeomorph.coe_toHomeomorph x)

/-- The isomorphism of the cells triangulated by `T` and by its transport along `f` maps the
stratum of index `s` to that of index `f.idxIso s`. -/
@[simp]
theorem toPLCellMapIso_idxIso (f : X ⟶ Y) : (T.toPLCellMapIso f).idxIso = f.idxIso :=
  (rfl)

/-- The isomorphism of the triangulated cells completes the square with `f` and the isomorphisms
`isoToPLCell` from `X` and `Y` to the cells triangulated by `T` and by its transport along `f`;
since these are isomorphisms, the square determines it. -/
@[reassoc]
theorem isoToPLCell_comp_toPLCellMapIso (f : X ⟶ Y) :
    T.isoToPLCell ≫ T.toPLCellMapIso f = f ≫ (T.map f).isoToPLCell := by
  ext x
  simp

/-- **Transport commutes with restriction to the boundary.** The restriction to the boundary of
`Y` of the transport of `T` along `f` is the transport, along the restriction of `f` to the
boundaries, of the restriction of `T` to the boundary of `X`. -/
theorem restrictBoundary_map (f : X ⟶ Y) :
    (T.map f).restrictBoundary (T.map f).boundarySubcomplex_le (T.map f).boundary_eq_image =
      (T.restrictBoundary T.boundarySubcomplex_le T.boundary_eq_image).map f := by
  -- The boundary subcomplex of `T` is a subcomplex of the transport of `T` with the boundary of
  -- `Y` as polyhedron, since the transport has the complex of `T` and the triangulation of `T`
  -- followed by `f`, by the exposed definition of `map`, which unfolds when `hY` is passed to
  -- `restrictBoundary_eq` below.
  have hY : Y.boundary = (T.triangulation.e.trans f.toPLHomeomorph.toHomeomorph) ''
      AbstractSimplicialComplex.realizationPolyhedron T.triangulation.K T.boundarySubcomplex := by
    rw [← Iso.image_boundary f, T.boundary_eq_image, Set.image_image]
    exact congrArg (· '' _) (funext fun x => by simp)
  refine ((T.map f).restrictBoundary_eq T.boundarySubcomplex_le hY).symm.trans <|
    StratifiedPLTriangulation.ext ?_
  -- The two triangulations are a restriction and a push-forward by the exposed definitions of
  -- `restrictBoundary` and `BoundaryPLTriangulation.map`. Rewriting with
  -- `restrictBoundary_triangulation` fails, since the vertex type of `T.map f` is that of `T`
  -- only after `map` is unfolded.
  exact (T.triangulation.map_restrict T.boundarySubcomplex_le T.boundary_eq_image _ hY _
    fun x => Iso.coe_boundaryPLHomeomorph_apply f x).symm

end PLTriangulation

end PLCell

end SymplecticGeometry

end
