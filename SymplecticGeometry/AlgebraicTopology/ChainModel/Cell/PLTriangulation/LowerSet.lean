/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.UpperLower.Principal
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary

/-!
# PL triangulations of a union of closed strata of a cell

For a cell `X` and a lower set `D` of its strata, the points of `X` whose stratum lies in `D`
form the union of the closed strata of the elements of `D`, the closed set `X.stratum ⁻¹' D`.
It is triangulated by the subcomplex over `D` of the triangulation of `X`, seen as a PL
triangulation of `X` (`SymplecticGeometry.PLCell.PLTriangulation.refl`): the case of
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex` and
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.preimage_lowerSet`, which hold
for any stratified PL triangulation, with their lattice API. The restriction of the triangulation
of `X` to this subcomplex,
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetTriangulation` for
`PLTriangulation.refl X`, is the **reference triangulation** of `X.stratum ⁻¹' D`. For the lower
set of the strata below `s` the subcomplex is the pseudomanifold boundary of the subcomplex of `s`
(`SymplecticGeometry.PLCell.lowerSetSubcomplex_Iio`), and for the strata below or at `s` it is
the subcomplex of `s`
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_Iic`), the
subcomplexes to which `SymplecticGeometry.PLCell.boundaryTriangulation` and
`SymplecticGeometry.PLCell.face` restrict the triangulation of `X`.

A **PL triangulation of `X.stratum ⁻¹' D`**
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation X D`) is a stratified PL triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`) of the reference
triangulation, for the strata of `X` restricted to `X.stratum ⁻¹' D`, as PL triangulations of
the boundary (`SymplecticGeometry.PLCell.BoundaryPLTriangulation`) are for the boundary
triangulation. These are the intermediate stages of the triangulation of the boundary of a cell
that adds one closed stratum at a time, over larger and larger lower sets of strata, as in
Pardon's proof of [Pardon2016, Lemma 8.7.7].

Over the empty lower set the union is empty, and its reference triangulation, with the empty
subcomplex at every stratum, is a PL triangulation of it
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.bot`), chain-stratified since its complex
has no faces. Every PL triangulation over the empty lower set is chain-stratified, with empty
subcomplexes, by `StratifiedPLTriangulation.isChainStratified_of_isEmpty` and
`StratifiedPLTriangulation.subcomplex_eq_bot_of_isEmpty`.

The boundary of `X` is `X.stratum ⁻¹' Iio ⊤`, and its triangulation is the restriction of that of
`X` to the same subcomplex as the reference triangulation for `LowerSet.Iio ⊤`. So the restriction
of the identity of `X` (`SymplecticGeometry.OrderedTriangulation.PLHomeomorph.restrict`) is a
piecewise-linear homeomorphism between the two
(`SymplecticGeometry.PLCell.boundaryPLHomeomorphLowerSetIio`), and the transport of stratified
PL triangulations along it
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`) identifies PL
triangulations of the boundary with PL triangulations of `X.stratum ⁻¹' Iio ⊤`
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`). It keeps the
triangulating complex and the subcomplexes of the strata, and keeps chain-stratified
triangulations chain-stratified, by the lemmas on `mapEquiv`.

For lower sets `D ≤ D'`, the points of `X.stratum ⁻¹' D'` whose stratum lies in `D` form a
closed subset of it (`StratifiedPLTriangulation.isClosed_preimage_val_preimage_lowerSet` for
`PLTriangulation.refl X`). Its reference triangulation, and the piecewise-linear inclusion of
`X.stratum ⁻¹' D` onto it, are
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.restrictLowerSetTriangulation`
and `StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict` for `PLTriangulation.refl X`. For a
stratum `s ∈ D'`, the face `X.face s` is the union of the closed strata over `LowerSet.Iic s`,
and its triangulation and the reference triangulation of that union both restrict the
triangulation of `X` to the subcomplex of `s`
(`SymplecticGeometry.PLCell.facePLHomeomorphLowerSetIic`); followed by the inclusion above, this
carries the face onto the piece over `LowerSet.Iic s`
(`SymplecticGeometry.PLCell.facePLHomeomorphRestrict`).

Along these two maps, PL triangulations of `X.stratum ⁻¹' D` and of the face at `s ∈ D'` become
stratified PL triangulations of the reference triangulations of the two pieces, for the strata of
`X`. For the first, the strata are those of `X` on both sides, and the transport
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation.mapRestrict`) is
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.map` with the identity of
`X.Idx`: it keeps the subcomplex of each stratum. The strata of the face form `Iic s`, which
embeds into `X.Idx` but is not isomorphic to it, so the second transport
(`SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict`) is
`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapOrderHom` along that
embedding: the subcomplex of a stratum `u` of `X` joins those of the strata `t ≤ s` with
`t ≤ u`, and is the whole complex once `s ≤ u`. Both transports are chain-stratified exactly
when the triangulation they start from is. These are the two pieces that are glued along the
boundary of the face, in the step of Pardon's induction that adds the closed stratum of `s`.

## Main definitions

* `SymplecticGeometry.PLCell.LowerSetPLTriangulation`: PL triangulations of the union of the
  closed strata of a cell over a lower set.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.bot`: the PL triangulation of the union over
  the empty lower set.
* `SymplecticGeometry.PLCell.boundaryPLHomeomorphLowerSetIio`: the identity of points, from the
  boundary triangulation to the reference triangulation of `X.stratum ⁻¹' Iio ⊤`.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`: PL triangulations of the
  boundary are PL triangulations of `X.stratum ⁻¹' Iio ⊤`, and conversely.
* `SymplecticGeometry.PLCell.facePLHomeomorphLowerSetIic`,
  `SymplecticGeometry.PLCell.facePLHomeomorphRestrict`: the face at `s` as the union over
  `LowerSet.Iic s`, and as the piece over `LowerSet.Iic s` of the union over `D'` for `s ∈ D'`.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.mapRestrict`,
  `SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict`: the transports of a PL
  triangulation of the union over `D`, and of one of the face at `s ∈ D'`, onto their pieces of
  the union over `D'`.

## Main results

* `SymplecticGeometry.PLCell.lowerSetSubcomplex_Iio`: over the strata below `s`, the subcomplex
  of the triangulation of a cell is the pseudomanifold boundary of the subcomplex of `s`.
* `SymplecticGeometry.PLCell.stratum_facePLHomeomorphRestrict_apply`: the inclusion of the face
  at `s` onto its piece keeps the stratum of each point.
* `SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict_subcomplex`,
  `SymplecticGeometry.PLCell.PLTriangulation.mapFaceRestrict_subcomplex_of_le`: the subcomplexes
  of the transport of a PL triangulation of a face.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation.isChainStratified_mapRestrict_iff`,
  `SymplecticGeometry.PLCell.PLTriangulation.isChainStratified_mapFaceRestrict_iff`: the
  transports are chain-stratified exactly when the given triangulations are.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.isChainStratified_equivLowerSetIio_iff`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.isChainStratified_equivLowerSetIio_symm_iff`:
  `equivLowerSetIio` and its inverse keep and reflect chain-stratified triangulations.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.7, proof of Lemma 8.7.7][Pardon2016]
  (numbered as in arXiv:1309.2370v6)
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapters 1–2
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u}) (D : LowerSet X.Idx)

/-! ### The reference triangulation of a union of closed strata -/

/-- The subcomplex of the triangulation of a cell over the strata below `s` is the pseudomanifold
boundary of the subcomplex of `s`. This is not a `simp` lemma: `mem_lowerSetSubcomplex_iff`
describes the faces of the left side, and rewriting with this lemma first would hide them. -/
theorem lowerSetSubcomplex_Iio (s : X.Idx) :
    (PLTriangulation.refl X).lowerSetSubcomplex (LowerSet.Iio s) =
      (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  SetLike.ext fun σ =>
    (PLTriangulation.refl X).mem_lowerSetSubcomplex_iff.trans
      (X.mem_pseudomanifoldBoundary_iff s σ).symm

/-! ### PL triangulations of a union of closed strata -/

/-- A **PL triangulation of the union of the closed strata** of a cell `X` over a lower set `D`:
an ordered triangulation of `X.stratum ⁻¹' D` for which the identity is piecewise linear from the
reference triangulation, with, for each stratum `s`, a subcomplex of its triangulating complex
whose polyhedron is the set of points of `X.stratum ⁻¹' D` in the closed stratum of `s`; that is,
a stratified PL triangulation for the reference triangulation and the strata of `X` restricted
to `X.stratum ⁻¹' D`. -/
abbrev LowerSetPLTriangulation :=
  ((PLTriangulation.refl X).lowerSetTriangulation D).StratifiedPLTriangulation
    fun x : unionClosedStrata X.stratum D => X.stratum x

namespace LowerSetPLTriangulation

open OrderedTriangulation (StratifiedPLTriangulation)

/-- The **PL triangulation of the union of the closed strata over the empty lower set**, which is
the empty subset of the cell: the reference triangulation, with the empty subcomplex at every
stratum (`StratifiedPLTriangulation.ofIsEmpty`). It is where the triangulations over larger and
larger lower sets start. -/
def bot : X.LowerSetPLTriangulation ⊥ :=
  StratifiedPLTriangulation.ofIsEmpty _ _

/-- The PL triangulation of the union over the empty lower set is the stratified PL triangulation
of an empty space. -/
theorem bot_def : bot X = StratifiedPLTriangulation.ofIsEmpty _ _ :=
  (rfl)

/-- The triangulation of the PL triangulation of the union over the empty lower set is the
reference triangulation. -/
@[simp]
theorem bot_triangulation :
    (bot X).triangulation = (PLTriangulation.refl X).lowerSetTriangulation ⊥ :=
  StratifiedPLTriangulation.ofIsEmpty_triangulation _ _

/-- Every subcomplex of the PL triangulation of the union over the empty lower set is empty. -/
@[simp]
theorem bot_subcomplex (s : X.Idx) : (bot X).subcomplex s = ⊥ :=
  StratifiedPLTriangulation.ofIsEmpty_subcomplex _ _ s

/-- The PL triangulation of the union over the empty lower set is chain-stratified. -/
theorem isChainStratified_bot : (bot X).IsChainStratified :=
  StratifiedPLTriangulation.isChainStratified_of_isEmpty _

end LowerSetPLTriangulation

/-! ### Comparison with PL triangulations of the boundary -/

/-- The identity of points, from the boundary of a cell, with its boundary triangulation, to the
union of the closed strata below the greatest one, with its reference triangulation, as a
piecewise-linear homeomorphism: the restriction of the identity of the cell, since both
triangulations restrict the triangulation of the cell. -/
def boundaryPLHomeomorphLowerSetIio :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation
      ((PLTriangulation.refl X).lowerSetTriangulation (LowerSet.Iio ⊤)) :=
  (PLTriangulation.refl X).toPLHomeomorph.restrict X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) ((PLTriangulation.refl X).lowerSetSubcomplex_le _)
    ((PLTriangulation.refl X).preimage_lowerSet _)
    fun x => by
      rw [OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph, id,
        X.boundary_eq_preimage_lowerSet_Iio]

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    (X.boundaryPLHomeomorphLowerSetIio x : X) = x :=
  (OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
    (congrFun (OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph _) _)

/-- The inverse of the identity of points from the boundary to the union of the closed strata
below the greatest one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_symm_apply
    (x : unionClosedStrata X.stratum (LowerSet.Iio ⊤)) :
    (X.boundaryPLHomeomorphLowerSetIio.symm x : X) = x :=
  (OrderedTriangulation.PLHomeomorph.coe_restrict_symm_apply _ _ _ _ _ _ x).trans
    (congrFun (OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph_symm _) _)

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one keeps the stratum of each point. -/
theorem stratum_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    X.stratum (X.boundaryPLHomeomorphLowerSetIio x) = OrderIso.refl X.Idx (X.stratum x) :=
  congrArg X.stratum (X.coe_boundaryPLHomeomorphLowerSetIio_apply x)

/-! ### The closed pieces of a union over a larger lower set -/

section Pieces

variable {X}

open OrderedTriangulation (PLHomeomorph)

variable {D' : LowerSet X.Idx}

variable (X) in
/-- The identity of points, from the face of a cell at `s`, with its triangulation, to the union
of the closed strata below or at `s`, with its reference triangulation, as a piecewise-linear
homeomorphism: the restriction of the identity of the cell, since both triangulations restrict
the triangulation of the cell to the subcomplex of `s`
(`OrderedTriangulation.StratifiedPLTriangulation.lowerSetSubcomplex_Iic`). -/
def facePLHomeomorphLowerSetIic (s : X.Idx) :
    PLHomeomorph (X.face s).triangulation
      ((PLTriangulation.refl X).lowerSetTriangulation (LowerSet.Iic s)) :=
  (PLTriangulation.refl X).toPLHomeomorph.restrict (X.subcomplex_le s) (X.preimage_Iic s)
    ((PLTriangulation.refl X).lowerSetSubcomplex_le _)
    ((PLTriangulation.refl X).preimage_lowerSet _) fun x => by
      rw [OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph, id, LowerSet.coe_Iic]

/-- The identity of points from the face at `s` to the union of the closed strata below or at `s`
does not move points. -/
theorem coe_facePLHomeomorphLowerSetIic_apply {s : X.Idx} (x : X.face s) :
    (X.facePLHomeomorphLowerSetIic s x : X) = x.val :=
  (PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
    (congrFun (OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph _) _)

/-- The inverse of the identity of points from the face at `s` to the union of the closed strata
below or at `s` does not move points. -/
theorem coe_facePLHomeomorphLowerSetIic_symm_apply {s : X.Idx}
    (x : unionClosedStrata X.stratum (LowerSet.Iic s)) :
    ((X.facePLHomeomorphLowerSetIic s).symm x).val = x :=
  (PLHomeomorph.coe_restrict_symm_apply _ _ _ _ _ _ x).trans
    (congrFun (OrderedTriangulation.StratifiedPLTriangulation.coe_toPLHomeomorph_symm _) _)

/-- The inclusion of the face of a cell at a stratum `s` of a lower set `D'` onto the closed
piece of the union over `D'` of the points whose stratum lies below or at `s`, as a
piecewise-linear homeomorphism from the triangulation of the face to the reference triangulation
of that piece: the identity of points `facePLHomeomorphLowerSetIic` followed by
`OrderedTriangulation.StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict`. -/
def facePLHomeomorphRestrict {s : X.Idx} (hs : s ∈ D') :
    PLHomeomorph (X.face s).triangulation
      ((PLTriangulation.refl X).restrictLowerSetTriangulation (LowerSet.Iic_le.mpr hs)) :=
  (X.facePLHomeomorphLowerSetIic s).trans ((PLTriangulation.refl X).lowerSetPLHomeomorphRestrict _)

/-- The inclusion of the face at `s` onto a closed piece of the union over `D'` does not move
points of the cell. -/
theorem coe_coe_facePLHomeomorphRestrict_apply {s : X.Idx} (hs : s ∈ D') (x : X.face s) :
    ((X.facePLHomeomorphRestrict hs x : unionClosedStrata X.stratum D') : X) = x.val := by
  rw [facePLHomeomorphRestrict, PLHomeomorph.trans_apply,
    OrderedTriangulation.StratifiedPLTriangulation.coe_coe_lowerSetPLHomeomorphRestrict_apply,
    coe_facePLHomeomorphLowerSetIic_apply]

/-- The inverse of the inclusion of the face at `s` onto a closed piece of the union over `D'`
does not move points of the cell. -/
theorem coe_facePLHomeomorphRestrict_symm_apply {s : X.Idx} (hs : s ∈ D')
    (y : (Subtype.val ⁻¹' unionClosedStrata X.stratum (LowerSet.Iic s) :
      Set (unionClosedStrata X.stratum D'))) :
    ((X.facePLHomeomorphRestrict hs).symm y).val = y := by
  rw [facePLHomeomorphRestrict, PLHomeomorph.symm_trans_apply,
    coe_facePLHomeomorphLowerSetIic_symm_apply,
    OrderedTriangulation.StratifiedPLTriangulation.coe_lowerSetPLHomeomorphRestrict_symm_apply]

/-- The stratum in the cell of the image of a point of the face at `s` under the inclusion onto
a closed piece of the union over `D'` is the stratum of the point in the face. -/
theorem stratum_facePLHomeomorphRestrict_apply {s : X.Idx} (hs : s ∈ D') (x : X.face s) :
    X.stratum (X.facePLHomeomorphRestrict hs x : unionClosedStrata X.stratum D') =
      ((X.face s).stratum x).val := by
  rw [coe_coe_facePLHomeomorphRestrict_apply, face_stratum]

end Pieces

/-! ### Transport onto the closed pieces of a union over a larger lower set -/

namespace LowerSetPLTriangulation

open OrderedTriangulation (StratifiedPLTriangulation)

variable {X D} {D' : LowerSet X.Idx}

/-- The **transport of a PL triangulation of the union of the closed strata over `D`** onto the
closed piece over `D` of the union over a larger lower set `D'`: the transport of stratified PL
triangulations along the inclusion `StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict` and
the identity of the strata. It is a stratified PL triangulation of the reference triangulation of
the piece, for the strata of `X`. The body is exposed so that its triangulation and subcomplexes
are those of `StratifiedPLTriangulation.map` by definition. -/
@[expose]
def mapRestrict (h : D ≤ D') (T : X.LowerSetPLTriangulation D) :
    ((PLTriangulation.refl X).restrictLowerSetTriangulation h).StratifiedPLTriangulation
      fun x => X.stratum x.val.val :=
  StratifiedPLTriangulation.map T ((PLTriangulation.refl X).lowerSetPLHomeomorphRestrict h)
    (OrderIso.refl X.Idx) ((PLTriangulation.refl X).stratum_lowerSetPLHomeomorphRestrict_apply h)

/-- The transport of `T` onto a closed piece of the union over `D'` is its transport along
`StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict` and the identity of the strata. -/
theorem mapRestrict_def (h : D ≤ D') (T : X.LowerSetPLTriangulation D) :
    T.mapRestrict h =
      StratifiedPLTriangulation.map T ((PLTriangulation.refl X).lowerSetPLHomeomorphRestrict h)
        (OrderIso.refl X.Idx)
        ((PLTriangulation.refl X).stratum_lowerSetPLHomeomorphRestrict_apply h) :=
  (rfl)

/-- The triangulation of the transport of `T` onto a closed piece of the union over `D'` is that
of `T`, pushed forward along the inclusion
`StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict`. -/
@[simp]
theorem mapRestrict_triangulation (h : D ≤ D') (T : X.LowerSetPLTriangulation D) :
    (T.mapRestrict h).triangulation =
      T.triangulation.map ((PLTriangulation.refl X).lowerSetPLHomeomorphRestrict h).toHomeomorph :=
  T.map_triangulation _ _ _

/-- The triangulation homeomorphism of the transport of `T` onto a closed piece of the union over
`D'` sends a point of the realization to the image, under the inclusion
`StratifiedPLTriangulation.lowerSetPLHomeomorphRestrict`, of the point that `T` gives. -/
theorem mapRestrict_triangulation_e_apply (h : D ≤ D') (T : X.LowerSetPLTriangulation D)
    (x : AbstractSimplicialComplex.Realization T.triangulation.K) :
    (T.mapRestrict h).triangulation.e x =
      (PLTriangulation.refl X).lowerSetPLHomeomorphRestrict h (T.triangulation.e x) :=
  (rfl)

/-- The triangulation homeomorphism of the transport of `T` onto a closed piece of the union over
`D'` sends a point of the realization to the point of the cell that `T` gives. -/
theorem coe_coe_mapRestrict_triangulation_e_apply (h : D ≤ D') (T : X.LowerSetPLTriangulation D)
    (x : AbstractSimplicialComplex.Realization T.triangulation.K) :
    (((T.mapRestrict h).triangulation.e x : unionClosedStrata X.stratum D') : X) =
      T.triangulation.e x := by
  rw [mapRestrict_triangulation_e_apply,
    StratifiedPLTriangulation.coe_coe_lowerSetPLHomeomorphRestrict_apply]

/-- The subcomplex of a stratum `u` in the transport of `T` onto a closed piece of the union over
`D'` is the subcomplex of `u` in `T`. -/
theorem mapRestrict_subcomplex (h : D ≤ D') (T : X.LowerSetPLTriangulation D) (u : X.Idx) :
    (T.mapRestrict h).subcomplex u = T.subcomplex u :=
  (rfl)

/-- A simplex over the vertices of `T` lies in the subcomplex of a stratum `u` in the transport of
`T` onto a closed piece of the union over `D'` exactly when it lies in the subcomplex of `u` in
`T`. -/
@[simp]
theorem mem_mapRestrict_subcomplex_iff (h : D ≤ D') (T : X.LowerSetPLTriangulation D) (u : X.Idx)
    (σ : Finset T.triangulation.ι) :
    σ ∈ (T.mapRestrict h).subcomplex u ↔ σ ∈ T.subcomplex u :=
  Iff.rfl

/-- The transport of `T` onto a closed piece of the union over `D'` is chain-stratified exactly
when `T` is. -/
@[simp]
theorem isChainStratified_mapRestrict_iff (h : D ≤ D') (T : X.LowerSetPLTriangulation D) :
    (T.mapRestrict h).IsChainStratified ↔ T.IsChainStratified :=
  T.isChainStratified_map_iff _ _ _

end LowerSetPLTriangulation

namespace PLTriangulation

open OrderedTriangulation (StratifiedPLTriangulation)

variable {X} {D' : LowerSet X.Idx} {s : X.Idx}

/-- The **transport of a PL triangulation of the face at `s`** onto the closed piece over
`LowerSet.Iic s` of the union of the closed strata over a lower set `D'` that contains `s`: the
transport of stratified PL triangulations along the inclusion `facePLHomeomorphRestrict` and the
inclusion `Iic s → X.Idx` of the strata of the face into those of `X`
(`StratifiedPLTriangulation.mapOrderHom`). It is a stratified PL triangulation of the reference
triangulation of the piece, for the strata of `X`. The body is exposed so that its triangulation
and subcomplexes are those of `StratifiedPLTriangulation.mapOrderHom` by definition. -/
@[expose]
def mapFaceRestrict (hs : s ∈ D') (T : (X.face s).PLTriangulation) :
    ((PLTriangulation.refl X).restrictLowerSetTriangulation
      (LowerSet.Iic_le.mpr hs)).StratifiedPLTriangulation fun x => X.stratum x.val.val :=
  StratifiedPLTriangulation.mapOrderHom T (X.facePLHomeomorphRestrict hs)
    (OrderHom.Subtype.val _) (X.stratum_facePLHomeomorphRestrict_apply hs)

/-- The transport of `T` onto a closed piece of the union over `D'` is its transport along
`facePLHomeomorphRestrict` and the inclusion of the strata of the face into those of `X`. -/
theorem mapFaceRestrict_def (hs : s ∈ D') (T : (X.face s).PLTriangulation) :
    T.mapFaceRestrict hs = StratifiedPLTriangulation.mapOrderHom T (X.facePLHomeomorphRestrict hs)
      (OrderHom.Subtype.val _) (X.stratum_facePLHomeomorphRestrict_apply hs) :=
  (rfl)

/-- The triangulation of the transport of a PL triangulation `T` of the face at `s` onto a closed
piece of the union over `D'` is that of `T`, pushed forward along the inclusion
`facePLHomeomorphRestrict`. -/
@[simp]
theorem mapFaceRestrict_triangulation (hs : s ∈ D') (T : (X.face s).PLTriangulation) :
    (T.mapFaceRestrict hs).triangulation =
      T.triangulation.map (X.facePLHomeomorphRestrict hs).toHomeomorph :=
  T.mapOrderHom_triangulation _ _ _

/-- The triangulation homeomorphism of the transport of a PL triangulation `T` of the face at `s`
onto a closed piece of the union over `D'` sends a point of the realization to the image, under
the inclusion `facePLHomeomorphRestrict`, of the point that `T` gives. -/
theorem mapFaceRestrict_triangulation_e_apply (hs : s ∈ D') (T : (X.face s).PLTriangulation)
    (x : AbstractSimplicialComplex.Realization T.triangulation.K) :
    (T.mapFaceRestrict hs).triangulation.e x =
      X.facePLHomeomorphRestrict hs (T.triangulation.e x) :=
  (rfl)

/-- The triangulation homeomorphism of the transport of a PL triangulation `T` of the face at `s`
onto a closed piece of the union over `D'` sends a point of the realization to the point of the
cell that `T` gives. -/
theorem coe_coe_mapFaceRestrict_triangulation_e_apply (hs : s ∈ D')
    (T : (X.face s).PLTriangulation)
    (x : AbstractSimplicialComplex.Realization T.triangulation.K) :
    (((T.mapFaceRestrict hs).triangulation.e x : unionClosedStrata X.stratum D') : X) =
      (T.triangulation.e x).val := by
  rw [mapFaceRestrict_triangulation_e_apply, coe_coe_facePLHomeomorphRestrict_apply]

/-- The subcomplex of a stratum `u` of `X` in the transport of a PL triangulation `T` of the face
at `s` onto a closed piece of the union over `D'` is the supremum of the subcomplexes of `T` at
the strata `t ≤ s` with `t ≤ u`. -/
theorem mapFaceRestrict_subcomplex (hs : s ∈ D') (T : (X.face s).PLTriangulation) (u : X.Idx) :
    (T.mapFaceRestrict hs).subcomplex u =
      ⨆ (t : (X.face s).Idx) (_ : t.val ≤ u), T.subcomplex t :=
  T.mapOrderHom_subcomplex _ _ _ u

/-- A simplex lies in the subcomplex of a stratum `u` of `X` in the transport of a PL
triangulation `T` of the face at `s` onto a closed piece of the union over `D'` exactly when it
lies in the subcomplex of `T` at some stratum `t ≤ s` with `t ≤ u`. -/
@[simp]
theorem mem_mapFaceRestrict_subcomplex_iff (hs : s ∈ D') (T : (X.face s).PLTriangulation)
    (u : X.Idx) (σ : Finset T.triangulation.ι) :
    σ ∈ (T.mapFaceRestrict hs).subcomplex u ↔
      ∃ t : (X.face s).Idx, t.val ≤ u ∧ σ ∈ T.subcomplex t :=
  T.mem_mapOrderHom_subcomplex_iff' _ _ _ u σ

/-- At a stratum `u ≥ s`, the subcomplex in the transport of a PL triangulation `T` of the face at
`s` onto a closed piece of the union over `D'` is the whole triangulating complex. -/
theorem mapFaceRestrict_subcomplex_of_le (hs : s ∈ D') (T : (X.face s).PLTriangulation)
    {u : X.Idx} (hu : s ≤ u) :
    (T.mapFaceRestrict hs).subcomplex u =
      (T.mapFaceRestrict hs).triangulation.K.toPreAbstractSimplicialComplex :=
  T.mapOrderHom_subcomplex_of_le _ _ _ hu

/-- The transport of a PL triangulation `T` of the face at `s` onto a closed piece of the union
over `D'` is chain-stratified exactly when `T` is. -/
@[simp]
theorem isChainStratified_mapFaceRestrict_iff (hs : s ∈ D') (T : (X.face s).PLTriangulation) :
    (T.mapFaceRestrict hs).IsChainStratified ↔ T.IsChainStratified :=
  T.isChainStratified_mapOrderHom_iff _ _ _ fun _ _ => id

end PLTriangulation

namespace BoundaryPLTriangulation

open OrderedTriangulation (StratifiedPLTriangulation)

variable {X}

/-- **PL triangulations of the boundary are PL triangulations of the union of the closed strata
below the greatest one**: the transport of stratified PL triangulations along the identity of
points `boundaryPLHomeomorphLowerSetIio` and the identity of the strata. It and its inverse keep
the vertices, the triangulating complex and the subcomplexes of the strata
(`StratifiedPLTriangulation.map_subcomplex`), carry the triangulation along the identity of
points (`StratifiedPLTriangulation.map_triangulation`), and keep chain-stratified triangulations
chain-stratified (`StratifiedPLTriangulation.isChainStratified_map_iff`): `equivLowerSetIio_apply`
and `equivLowerSetIio_symm_apply` unfold it to `StratifiedPLTriangulation.map`. -/
def equivLowerSetIio : X.BoundaryPLTriangulation ≃ X.LowerSetPLTriangulation (LowerSet.Iio ⊤) :=
  StratifiedPLTriangulation.mapEquiv X.boundaryPLHomeomorphLowerSetIio (OrderIso.refl X.Idx)
    X.stratum_boundaryPLHomeomorphLowerSetIio_apply

/-- `equivLowerSetIio` transports a triangulation along `boundaryPLHomeomorphLowerSetIio` and the
identity of the strata. -/
@[simp]
theorem equivLowerSetIio_apply (T : X.BoundaryPLTriangulation) :
    equivLowerSetIio T = StratifiedPLTriangulation.map T X.boundaryPLHomeomorphLowerSetIio
      (OrderIso.refl X.Idx) X.stratum_boundaryPLHomeomorphLowerSetIio_apply :=
  StratifiedPLTriangulation.mapEquiv_apply ..

/-- The inverse of `equivLowerSetIio` transports a triangulation along the inverse of
`boundaryPLHomeomorphLowerSetIio` and the identity of the strata. -/
@[simp]
theorem equivLowerSetIio_symm_apply (T : X.LowerSetPLTriangulation (LowerSet.Iio ⊤)) :
    equivLowerSetIio.symm T =
      StratifiedPLTriangulation.map T X.boundaryPLHomeomorphLowerSetIio.symm
      (OrderIso.refl X.Idx).symm (OrderedTriangulation.PLHomeomorph.stratum_symm_apply
        X.stratum_boundaryPLHomeomorphLowerSetIio_apply) :=
  StratifiedPLTriangulation.mapEquiv_symm_apply ..

/-- A PL triangulation of the boundary is chain-stratified exactly when its transport along
`equivLowerSetIio` is. -/
theorem isChainStratified_equivLowerSetIio_iff {T : X.BoundaryPLTriangulation} :
    (equivLowerSetIio T).IsChainStratified ↔ T.IsChainStratified := by
  rw [equivLowerSetIio_apply, StratifiedPLTriangulation.isChainStratified_map_iff]

/-- A PL triangulation of the union of the closed strata below the greatest one is
chain-stratified exactly when its transport along the inverse of `equivLowerSetIio` is. -/
theorem isChainStratified_equivLowerSetIio_symm_iff
    {T : X.LowerSetPLTriangulation (LowerSet.Iio ⊤)} :
    (equivLowerSetIio.symm T).IsChainStratified ↔ T.IsChainStratified := by
  rw [equivLowerSetIio_symm_apply, StratifiedPLTriangulation.isChainStratified_map_iff]

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
