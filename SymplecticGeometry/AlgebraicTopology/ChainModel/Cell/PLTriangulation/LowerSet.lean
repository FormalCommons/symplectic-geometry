/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Order.UpperLower.Principal
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.PLTriangulation.Boundary
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# PL triangulations of a union of closed strata of a cell

For a cell `X` and a lower set `D` of its strata, the points of `X` whose stratum lies in `D`
form the union of the closed strata of the elements of `D`, the closed set `X.stratum ⁻¹' D`.
It is triangulated by a subcomplex of the triangulation of `X`: the supremum of the
subcomplexes of the strata in `D` (`SymplecticGeometry.PLCell.lowerSetSubcomplex`,
`SymplecticGeometry.PLCell.preimage_lowerSet`). These are the cases for a cell of the lemmas on
any family of subcomplexes that triangulates the closed strata of a map
(`SymplecticGeometry.OrderedTriangulation.preimage_lowerSet_of_stratum_le_iff`,
`SymplecticGeometry.OrderedTriangulation.eq_iSup_of_stratum_le_iff`). The restriction of the
triangulation of `X` to this subcomplex (`SymplecticGeometry.OrderedTriangulation.restrict`) is
the **reference triangulation** of `X.stratum ⁻¹' D`
(`SymplecticGeometry.PLCell.lowerSetTriangulation`). For the lower set of the strata below `s`
the subcomplex is the pseudomanifold boundary of the subcomplex of `s`
(`SymplecticGeometry.PLCell.lowerSetSubcomplex_Iio`), and for the strata below or at `s` it is
the subcomplex of `s` (`SymplecticGeometry.PLCell.lowerSetSubcomplex_Iic`), the subcomplexes to
which `SymplecticGeometry.PLCell.boundaryTriangulation` and `SymplecticGeometry.PLCell.face`
restrict the triangulation of `X`. The subcomplex over a union of two lower sets is the
supremum of their subcomplexes (`SymplecticGeometry.PLCell.lowerSetSubcomplex_sup`).

A **PL triangulation of `X.stratum ⁻¹' D`**
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation X D`) is a stratified PL triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`) of the reference
triangulation, for the strata of `X` restricted to `X.stratum ⁻¹' D`, as PL triangulations of
the boundary (`SymplecticGeometry.PLCell.BoundaryPLTriangulation`) are for the boundary
triangulation. These are the intermediate stages of the triangulation of the boundary of a cell
that adds one closed stratum at a time, over larger and larger lower sets of strata, as in
Pardon's proof of [Pardon2016, Lemma 8.7.7].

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
closed subset of it (`SymplecticGeometry.PLCell.isClosed_preimage_val_preimage_lowerSet`). Its
reference triangulation is the restriction of the reference triangulation over `D'` to the
subcomplex over `D`, on the vertices of the subcomplex over `D'`
(`SymplecticGeometry.PLCell.restrictLowerSetTriangulation`). The inclusion of `X.stratum ⁻¹' D`
onto this piece, the inverse of Tau Ceti's `Homeomorph.Set.preimageVal`, is a piecewise-linear
homeomorphism from the reference triangulation over `D`
(`SymplecticGeometry.PLCell.lowerSetPLHomeomorphRestrict`), since composed with the inclusions
into `X` both triangulations are piecewise linear into the triangulation of `X`. For a stratum
`s ∈ D'`, the face `X.face s` is the union of the closed strata over `LowerSet.Iic s`, and its
triangulation and the reference triangulation of that union both restrict the triangulation of
`X` to the subcomplex of `s` (`SymplecticGeometry.PLCell.facePLHomeomorphLowerSetIic`); followed
by the inclusion above, this carries the face onto the piece over `LowerSet.Iic s`
(`SymplecticGeometry.PLCell.facePLHomeomorphRestrict`).

## Main definitions

* `SymplecticGeometry.PLCell.lowerSetSubcomplex`: the subcomplex of the triangulation of a cell
  that triangulates the union of the closed strata over a lower set.
* `SymplecticGeometry.PLCell.lowerSetTriangulation`: the reference triangulation of that union.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation`: PL triangulations of that union.
* `SymplecticGeometry.PLCell.boundaryPLHomeomorphLowerSetIio`: the identity of points, from the
  boundary triangulation to the reference triangulation of `X.stratum ⁻¹' Iio ⊤`.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`: PL triangulations of the
  boundary are PL triangulations of `X.stratum ⁻¹' Iio ⊤`, and conversely.
* `SymplecticGeometry.PLCell.restrictLowerSetTriangulation`: the reference triangulation of the
  points of the union over a lower set `D'` whose stratum lies in a smaller lower set `D`.
* `SymplecticGeometry.PLCell.lowerSetPLHomeomorphRestrict`: the inclusion of the union over `D`
  onto that piece, as a piecewise-linear homeomorphism.
* `SymplecticGeometry.PLCell.facePLHomeomorphLowerSetIic`,
  `SymplecticGeometry.PLCell.facePLHomeomorphRestrict`: the face at `s` as the union over
  `LowerSet.Iic s`, and as the piece over `LowerSet.Iic s` of the union over `D'` for `s ∈ D'`.

## Main results

* `SymplecticGeometry.PLCell.preimage_lowerSet`,
  `SymplecticGeometry.PLCell.eq_lowerSetSubcomplex`: the union of the closed strata over a lower
  set is the polyhedron of `lowerSetSubcomplex`, and of no other subcomplex.
* `SymplecticGeometry.PLCell.lowerSetSubcomplex_top`,
  `SymplecticGeometry.PLCell.lowerSetSubcomplex_bot`,
  `SymplecticGeometry.PLCell.lowerSetSubcomplex_sup`: `lowerSetSubcomplex` and the lattice
  operations on lower sets.
* `SymplecticGeometry.PLCell.isClosed_preimage_val_preimage_lowerSet`,
  `SymplecticGeometry.PLCell.mem_restrictLowerSetTriangulation_K_iff`: the piece over `D` of the
  union over `D'` is closed, and the faces of its reference triangulation.
* `SymplecticGeometry.PLCell.isPLMap_restrictLowerSetTriangulation_iff`,
  `SymplecticGeometry.PLCell.isPLMap_restrictLowerSetTriangulation_val`: maps into that piece
  that are piecewise linear for its reference triangulation, and its inclusion into the cell.
* `SymplecticGeometry.PLCell.stratum_facePLHomeomorphRestrict_apply`: the inclusion of the face
  at `s` onto its piece keeps the stratum of each point.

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

/-- The subcomplex of the triangulation of a cell `X` over a lower set `D` of its strata: the
supremum of the subcomplexes of the strata in `D`. Its polyhedron is the union of the closed
strata of the elements of `D` (`preimage_lowerSet`). -/
def lowerSetSubcomplex : PreAbstractSimplicialComplex X.triangulation.ι :=
  ⨆ s ∈ D, X.subcomplex s

variable {X D} in
/-- A face lies in the subcomplex over a lower set `D` exactly when it lies in the subcomplex of
some stratum in `D`. -/
@[simp]
theorem mem_lowerSetSubcomplex_iff {σ : Finset X.triangulation.ι} :
    σ ∈ X.lowerSetSubcomplex D ↔ ∃ s ∈ D, σ ∈ X.subcomplex s := by
  simp [lowerSetSubcomplex]

/-- The subcomplex over a lower set is a subcomplex of the triangulating complex. -/
theorem lowerSetSubcomplex_le :
    X.lowerSetSubcomplex D ≤ X.triangulation.K.toPreAbstractSimplicialComplex := fun _ hσ => by
  obtain ⟨s, -, hσ⟩ := mem_lowerSetSubcomplex_iff.mp hσ
  exact X.subcomplex_le s hσ

/-- The subcomplex over a lower set is monotone in the lower set. -/
theorem lowerSetSubcomplex_mono {D D' : LowerSet X.Idx} (h : D ≤ D') :
    X.lowerSetSubcomplex D ≤ X.lowerSetSubcomplex D' := fun _ hσ => by
  obtain ⟨s, hs, hσ⟩ := mem_lowerSetSubcomplex_iff.mp hσ
  exact mem_lowerSetSubcomplex_iff.mpr ⟨s, h hs, hσ⟩

/-- The subcomplex over the strata below or at `s` is the subcomplex of `s`. -/
@[simp]
theorem lowerSetSubcomplex_Iic (s : X.Idx) :
    X.lowerSetSubcomplex (LowerSet.Iic s) = X.subcomplex s := by
  refine SetLike.ext fun σ => mem_lowerSetSubcomplex_iff.trans ?_
  exact ⟨fun ⟨_, ht, hσ⟩ => X.subcomplex_mono ht hσ, fun hσ => ⟨s, le_rfl, hσ⟩⟩

/-- The subcomplex over the strata below `s` is the pseudomanifold boundary of the subcomplex of
`s`. This is not a `simp` lemma: `mem_lowerSetSubcomplex_iff` describes the faces of the left
side, and rewriting with this lemma first would hide them. -/
theorem lowerSetSubcomplex_Iio (s : X.Idx) :
    X.lowerSetSubcomplex (LowerSet.Iio s) = (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  SetLike.ext fun σ =>
    mem_lowerSetSubcomplex_iff.trans (X.mem_pseudomanifoldBoundary_iff s σ).symm

/-- The subcomplex over the lower set of all strata is the triangulating complex. -/
@[simp]
theorem lowerSetSubcomplex_top :
    X.lowerSetSubcomplex ⊤ = X.triangulation.K.toPreAbstractSimplicialComplex :=
  le_antisymm (X.lowerSetSubcomplex_le ⊤) fun _ hσ =>
    mem_lowerSetSubcomplex_iff.mpr ⟨⊤, trivial, X.subcomplex_top ▸ hσ⟩

/-- The subcomplex over the empty lower set has no faces. -/
@[simp]
theorem lowerSetSubcomplex_bot : X.lowerSetSubcomplex ⊥ = ⊥ := by
  simp [lowerSetSubcomplex]

/-- The subcomplex over the union of two lower sets is the supremum of their subcomplexes. -/
@[simp]
theorem lowerSetSubcomplex_sup (D D' : LowerSet X.Idx) :
    X.lowerSetSubcomplex (D ⊔ D') = X.lowerSetSubcomplex D ⊔ X.lowerSetSubcomplex D' :=
  SetLike.ext fun σ => by simp [or_and_right, exists_or]

/-- A point of a cell lies in a closed stratum over a lower set `D` exactly when the support of
its barycentric coordinates is a face of the subcomplex over `D`. -/
theorem stratum_mem_iff_support_mem (x : X) :
    X.stratum x ∈ D ↔ (X.triangulation.e.symm x).val.support ∈ X.lowerSetSubcomplex D :=
  X.triangulation.stratum_mem_iff_support_mem_iSup_of_stratum_le_iff X.stratum_le_iff D x

/-- The union of the closed strata of a cell over a lower set `D` is the image, under the
triangulation homeomorphism, of the polyhedron of the subcomplex over `D`. -/
theorem preimage_lowerSet :
    X.stratum ⁻¹' (D : Set X.Idx) =
      X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        (X.lowerSetSubcomplex D) :=
  X.triangulation.preimage_lowerSet_of_stratum_le_iff X.stratum_le_iff D

/-- The subcomplex over a lower set `D` is the only subcomplex of the triangulating complex whose
polyhedron is the union of the closed strata over `D`. -/
theorem eq_lowerSetSubcomplex {P : PreAbstractSimplicialComplex X.triangulation.ι}
    (hP : P ≤ X.triangulation.K.toPreAbstractSimplicialComplex)
    (hA : X.stratum ⁻¹' (D : Set X.Idx) = X.triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K P) :
    P = X.lowerSetSubcomplex D :=
  X.triangulation.eq_iSup_of_stratum_le_iff X.subcomplex_le X.stratum_le_iff D hP hA

/-- The **reference triangulation** of the union of the closed strata of a cell over a lower set
`D`: the restriction of the triangulation of the cell to the subcomplex over `D`. The body is
exposed so that its vertices are, by definition, those of that subcomplex, as for
`SymplecticGeometry.PLCell.boundaryTriangulation`. -/
@[expose]
def lowerSetTriangulation : OrderedTriangulation (X.stratum ⁻¹' (D : Set X.Idx)) :=
  X.triangulation.restrict _ (X.lowerSetSubcomplex_le D) _ (X.preimage_lowerSet D)

/-- The reference triangulation over a lower set is the restriction of the triangulation of the
cell to the subcomplex over it. -/
theorem lowerSetTriangulation_def :
    X.lowerSetTriangulation D =
      X.triangulation.restrict _ (X.lowerSetSubcomplex_le D) _ (X.preimage_lowerSet D) :=
  (rfl)

/-- A face of the reference triangulation over a lower set `D` is a set of vertices of the
subcomplex over `D` that is a face of that subcomplex. -/
theorem mem_lowerSetTriangulation_K_iff (σ : Finset (X.lowerSetTriangulation D).ι) :
    σ ∈ (X.lowerSetTriangulation D).K ↔
      σ.map (Function.Embedding.subtype (· ∈ (X.lowerSetSubcomplex D).vertices)) ∈
        X.lowerSetSubcomplex D :=
  X.triangulation.mem_restrict_K_iff (X.lowerSetSubcomplex_le D) (X.preimage_lowerSet D) σ

/-- The face that supports the barycentric coordinates of a point `x` for the reference
triangulation over a lower set, mapped into the vertices of the triangulation of the cell, is the
face that supports those of `x` for the triangulation of the cell. -/
theorem map_support_lowerSetTriangulation_e_symm (x : X.stratum ⁻¹' (D : Set X.Idx)) :
    ((X.lowerSetTriangulation D).e.symm x).val.support.map
        (Function.Embedding.subtype (· ∈ (X.lowerSetSubcomplex D).vertices)) =
      (X.triangulation.e.symm x.val).val.support :=
  X.triangulation.map_support_restrict_e_symm (X.lowerSetSubcomplex_le D)
    (X.preimage_lowerSet D) x

/-- The inclusion of a union of closed strata into the cell is piecewise linear from the
reference triangulation. -/
theorem isPLMap_lowerSetTriangulation_val :
    (X.lowerSetTriangulation D).IsPLMap X.triangulation Subtype.val :=
  X.triangulation.isPLMap_restrict_val (X.lowerSetSubcomplex_le D) (X.preimage_lowerSet D)

variable {X D} in
/-- A map into a union of closed strata over a lower set is piecewise linear into the reference
triangulation exactly when its composite with the inclusion into the cell is piecewise linear
into the triangulation of the cell. -/
theorem isPLMap_lowerSetTriangulation_iff {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N} {f : N → X.stratum ⁻¹' (D : Set X.Idx)} :
    r.IsPLMap (X.lowerSetTriangulation D) f ↔ r.IsPLMap X.triangulation (Subtype.val ∘ f) :=
  X.triangulation.isPLMap_restrict_right_iff (X.lowerSetSubcomplex_le D) (X.preimage_lowerSet D)

/-! ### PL triangulations of a union of closed strata -/

/-- A **PL triangulation of the union of the closed strata** of a cell `X` over a lower set `D`:
an ordered triangulation of `X.stratum ⁻¹' D` for which the identity is piecewise linear from the
reference triangulation, with, for each stratum `s`, a subcomplex of its triangulating complex
whose polyhedron is the set of points of `X.stratum ⁻¹' D` in the closed stratum of `s`; that is,
a stratified PL triangulation for the reference triangulation and the strata of `X` restricted
to `X.stratum ⁻¹' D`. -/
abbrev LowerSetPLTriangulation :=
  (X.lowerSetTriangulation D).StratifiedPLTriangulation
    fun x : X.stratum ⁻¹' (D : Set X.Idx) => X.stratum x

/-! ### Comparison with PL triangulations of the boundary -/

/-- The boundary of a cell is the union of its closed strata over the lower set of the strata
below the greatest one. -/
theorem boundary_eq_preimage_lowerSet_Iio :
    X.boundary = X.stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet X.Idx) := by
  rw [boundary_def, LowerSet.coe_Iio]

/-- The identity of points, from the boundary of a cell, with its boundary triangulation, to the
union of the closed strata below the greatest one, with its reference triangulation, as a
piecewise-linear homeomorphism: the restriction of the identity of the cell, since both
triangulations restrict the triangulation of the cell. -/
def boundaryPLHomeomorphLowerSetIio :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation
      (X.lowerSetTriangulation (LowerSet.Iio ⊤)) :=
  (OrderedTriangulation.PLHomeomorph.refl X.triangulation).restrict X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) (X.lowerSetSubcomplex_le _) (X.preimage_lowerSet _)
    fun x => by
      rw [OrderedTriangulation.PLHomeomorph.coe_refl, id, X.boundary_eq_preimage_lowerSet_Iio]

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    (X.boundaryPLHomeomorphLowerSetIio x : X) = x :=
  (OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
    (congrFun (OrderedTriangulation.PLHomeomorph.coe_refl _) _)

/-- The inverse of the identity of points from the boundary to the union of the closed strata
below the greatest one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_symm_apply
    (x : X.stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet X.Idx)) :
    (X.boundaryPLHomeomorphLowerSetIio.symm x : X) = x :=
  (OrderedTriangulation.PLHomeomorph.coe_restrict_symm_apply _ _ _ _ _ _ x).trans
    (by rw [OrderedTriangulation.PLHomeomorph.refl_symm,
      OrderedTriangulation.PLHomeomorph.coe_refl, id])

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one keeps the stratum of each point. -/
theorem stratum_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    X.stratum (X.boundaryPLHomeomorphLowerSetIio x) = OrderIso.refl X.Idx (X.stratum x) :=
  congrArg X.stratum (X.coe_boundaryPLHomeomorphLowerSetIio_apply x)

/-! ### The closed pieces of a union over a larger lower set -/

section Pieces

variable {X}

open OrderedTriangulation (PLHomeomorph)

/-- In the union of the closed strata of a cell over a lower set `D'`, the points whose stratum
lies in a lower set `D` form a closed set. -/
theorem isClosed_preimage_val_preimage_lowerSet (D' : LowerSet X.Idx) :
    IsClosed (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx)) :
      Set (X.stratum ⁻¹' (D' : Set X.Idx))) :=
  (X.isStratification.isClosed_preimage D.lower).preimage continuous_subtypeVal

variable {D} {D' : LowerSet X.Idx}

/-- For lower sets `D ≤ D'`, the subcomplex over `D`, on the vertices of the subcomplex over
`D'`, is a subcomplex of the triangulating complex of the reference triangulation over `D'`. -/
theorem restrict_lowerSetSubcomplex_le (h : D ≤ D') :
    (X.lowerSetSubcomplex D).restrict (X.lowerSetSubcomplex D').vertices ≤
      (X.lowerSetTriangulation D').K.toPreAbstractSimplicialComplex := fun σ hσ =>
  (X.mem_lowerSetTriangulation_K_iff D' σ).mpr <| X.lowerSetSubcomplex_mono h <|
    (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ

variable (D D') in
/-- The points of the union of the closed strata over a lower set `D'` whose stratum lies in a
lower set `D` are the image, under the reference triangulation over `D'`, of the polyhedron of
the subcomplex over `D` on the vertices of the subcomplex over `D'`. -/
theorem preimage_val_preimage_lowerSet :
    (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx)) : Set (X.stratum ⁻¹' (D' : Set X.Idx))) =
      (X.lowerSetTriangulation D').e '' AbstractSimplicialComplex.realizationPolyhedron
        (X.lowerSetTriangulation D').K
        ((X.lowerSetSubcomplex D).restrict (X.lowerSetSubcomplex D').vertices) := by
  ext x
  refine (X.stratum_mem_iff_support_mem D x).trans ?_
  rw [← map_support_lowerSetTriangulation_e_symm]
  exact (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).symm.trans
    ((X.lowerSetTriangulation D').mem_image_e_realizationPolyhedron).symm

/-- The **reference triangulation of a closed piece** of a union of closed strata: for lower sets
`D ≤ D'` of the strata of a cell, the restriction of the reference triangulation over `D'` to
the subcomplex over `D`, on the vertices of the subcomplex over `D'`. It triangulates the points
of `X.stratum ⁻¹' D'` whose stratum lies in `D`. The body is exposed so that its vertices are,
by definition, the vertices of that subcomplex, as for `lowerSetTriangulation`. -/
@[expose]
def restrictLowerSetTriangulation (h : D ≤ D') :
    OrderedTriangulation (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx)) :
      Set (X.stratum ⁻¹' (D' : Set X.Idx))) :=
  (X.lowerSetTriangulation D').restrict _ (X.restrict_lowerSetSubcomplex_le h) _
    (X.preimage_val_preimage_lowerSet D D')

/-- The reference triangulation of a closed piece is the restriction of the reference
triangulation over the larger lower set. -/
theorem restrictLowerSetTriangulation_def (h : D ≤ D') :
    X.restrictLowerSetTriangulation h =
      (X.lowerSetTriangulation D').restrict _ (X.restrict_lowerSetSubcomplex_le h) _
        (X.preimage_val_preimage_lowerSet D D') :=
  (rfl)

/-- A face of the reference triangulation of the closed piece over `D` of the union over `D'` is
a set of its vertices that, as a set of vertices of the triangulation of the cell, is a face of
the subcomplex over `D`. -/
theorem mem_restrictLowerSetTriangulation_K_iff (h : D ≤ D')
    (σ : Finset (X.restrictLowerSetTriangulation h).ι) :
    σ ∈ (X.restrictLowerSetTriangulation h).K ↔
      (σ.map (Function.Embedding.subtype _)).map (Function.Embedding.subtype _) ∈
        X.lowerSetSubcomplex D :=
  ((X.lowerSetTriangulation D').mem_restrict_K_iff _
    (X.preimage_val_preimage_lowerSet D D') σ).trans
    (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _)

/-- A map into the closed piece over `D` of the union of the closed strata over `D'` is piecewise
linear into its reference triangulation exactly when its composite with the inclusion into the
cell is piecewise linear into the triangulation of the cell. -/
theorem isPLMap_restrictLowerSetTriangulation_iff (h : D ≤ D') {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N}
    {f : N → (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx)) :
      Set (X.stratum ⁻¹' (D' : Set X.Idx)))} :
    r.IsPLMap (X.restrictLowerSetTriangulation h) f ↔
      r.IsPLMap X.triangulation fun x => (f x).val.val :=
  ((X.lowerSetTriangulation D').isPLMap_restrict_right_iff _
    (X.preimage_val_preimage_lowerSet D D')).trans isPLMap_lowerSetTriangulation_iff

/-- The inclusion of the closed piece over `D` of the union of the closed strata over `D'` into
the cell is piecewise linear from its reference triangulation. -/
theorem isPLMap_restrictLowerSetTriangulation_val (h : D ≤ D') :
    (X.restrictLowerSetTriangulation h).IsPLMap X.triangulation fun x => x.val.val :=
  (isPLMap_restrictLowerSetTriangulation_iff h).mp
    ((X.restrictLowerSetTriangulation h).isPLMap_id)

/-- The inclusion of the union of the closed strata over a lower set `D` into the union over a
larger lower set `D'`, onto the points whose stratum lies in `D`, as a piecewise-linear
homeomorphism from the reference triangulation over `D` to that of the closed piece. -/
def lowerSetPLHomeomorphRestrict (h : D ≤ D') :
    PLHomeomorph (X.lowerSetTriangulation D) (X.restrictLowerSetTriangulation h) where
  toHomeomorph := (Homeomorph.Set.preimageVal
    (Set.preimage_mono (f := X.stratum) (LowerSet.coe_subset_coe.mpr h))).symm
  isPLMap := (isPLMap_restrictLowerSetTriangulation_iff h).mpr <| by
    simpa only [Homeomorph.Set.preimageVal_symm_apply] using X.isPLMap_lowerSetTriangulation_val D

/-- The homeomorphism underlying the inclusion of the union over `D` onto a closed piece of the
union over `D'` is the inverse of Tau Ceti's `Homeomorph.Set.preimageVal`. -/
theorem lowerSetPLHomeomorphRestrict_toHomeomorph (h : D ≤ D') :
    (X.lowerSetPLHomeomorphRestrict h).toHomeomorph =
      (Homeomorph.Set.preimageVal
        (Set.preimage_mono (f := X.stratum) (LowerSet.coe_subset_coe.mpr h))).symm :=
  (rfl)

/-- The inclusion of the union over `D` onto a closed piece of the union over `D'` does not move
points of the cell. -/
@[simp]
theorem coe_coe_lowerSetPLHomeomorphRestrict_apply (h : D ≤ D')
    (x : X.stratum ⁻¹' (D : Set X.Idx)) :
    ((X.lowerSetPLHomeomorphRestrict h x : X.stratum ⁻¹' (D' : Set X.Idx)) : X) = x := by
  rw [← PLHomeomorph.coe_toHomeomorph, X.lowerSetPLHomeomorphRestrict_toHomeomorph,
    Homeomorph.Set.preimageVal_symm_apply]

/-- The inverse of the inclusion of the union over `D` onto a closed piece of the union over `D'`
does not move points of the cell. -/
@[simp]
theorem coe_lowerSetPLHomeomorphRestrict_symm_apply (h : D ≤ D')
    (y : (Subtype.val ⁻¹' (X.stratum ⁻¹' (D : Set X.Idx)) :
      Set (X.stratum ⁻¹' (D' : Set X.Idx)))) :
    ((X.lowerSetPLHomeomorphRestrict h).symm y : X) = y := by
  rw [← PLHomeomorph.coe_toHomeomorph_symm, X.lowerSetPLHomeomorphRestrict_toHomeomorph,
    Homeomorph.symm_symm, Homeomorph.Set.preimageVal_apply]

/-- The inclusion of the union over `D` onto a closed piece of the union over `D'` keeps the
stratum of each point. -/
theorem stratum_lowerSetPLHomeomorphRestrict_apply (h : D ≤ D')
    (x : X.stratum ⁻¹' (D : Set X.Idx)) :
    X.stratum (X.lowerSetPLHomeomorphRestrict h x : X.stratum ⁻¹' (D' : Set X.Idx)) =
      X.stratum x :=
  congrArg X.stratum (X.coe_coe_lowerSetPLHomeomorphRestrict_apply h x)

variable (X) in
/-- The identity of points, from the face of a cell at `s`, with its triangulation, to the union
of the closed strata below or at `s`, with its reference triangulation, as a piecewise-linear
homeomorphism: the restriction of the identity of the cell, since both triangulations restrict
the triangulation of the cell to the subcomplex of `s` (`lowerSetSubcomplex_Iic`). -/
def facePLHomeomorphLowerSetIic (s : X.Idx) :
    PLHomeomorph (X.face s).triangulation (X.lowerSetTriangulation (LowerSet.Iic s)) :=
  (PLHomeomorph.refl X.triangulation).restrict (X.subcomplex_le s) (X.preimage_Iic s)
    (X.lowerSetSubcomplex_le _) (X.preimage_lowerSet _) fun x => by
      rw [PLHomeomorph.coe_refl, id, LowerSet.coe_Iic]

/-- The identity of points from the face at `s` to the union of the closed strata below or at `s`
does not move points. -/
theorem coe_facePLHomeomorphLowerSetIic_apply {s : X.Idx} (x : X.face s) :
    (X.facePLHomeomorphLowerSetIic s x : X) = x.val :=
  (PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
    (congrFun (PLHomeomorph.coe_refl _) _)

/-- The inverse of the identity of points from the face at `s` to the union of the closed strata
below or at `s` does not move points. -/
theorem coe_facePLHomeomorphLowerSetIic_symm_apply {s : X.Idx}
    (x : X.stratum ⁻¹' (LowerSet.Iic s : Set X.Idx)) :
    ((X.facePLHomeomorphLowerSetIic s).symm x).val = x :=
  (PLHomeomorph.coe_restrict_symm_apply _ _ _ _ _ _ x).trans
    (by rw [PLHomeomorph.refl_symm, PLHomeomorph.coe_refl, id])

/-- The inclusion of the face of a cell at a stratum `s` of a lower set `D'` onto the closed
piece of the union over `D'` of the points whose stratum lies below or at `s`, as a
piecewise-linear homeomorphism from the triangulation of the face to the reference triangulation
of that piece: the identity of points `facePLHomeomorphLowerSetIic` followed by
`lowerSetPLHomeomorphRestrict`. -/
def facePLHomeomorphRestrict {s : X.Idx} (hs : s ∈ D') :
    PLHomeomorph (X.face s).triangulation
      (X.restrictLowerSetTriangulation (LowerSet.Iic_le.mpr hs)) :=
  (X.facePLHomeomorphLowerSetIic s).trans (X.lowerSetPLHomeomorphRestrict _)

/-- The inclusion of the face at `s` onto a closed piece of the union over `D'` does not move
points of the cell. -/
theorem coe_coe_facePLHomeomorphRestrict_apply {s : X.Idx} (hs : s ∈ D') (x : X.face s) :
    ((X.facePLHomeomorphRestrict hs x : X.stratum ⁻¹' (D' : Set X.Idx)) : X) = x.val := by
  rw [facePLHomeomorphRestrict, PLHomeomorph.trans_apply,
    coe_coe_lowerSetPLHomeomorphRestrict_apply, coe_facePLHomeomorphLowerSetIic_apply]

/-- The inverse of the inclusion of the face at `s` onto a closed piece of the union over `D'`
does not move points of the cell. -/
theorem coe_facePLHomeomorphRestrict_symm_apply {s : X.Idx} (hs : s ∈ D')
    (y : (Subtype.val ⁻¹' (X.stratum ⁻¹' (LowerSet.Iic s : Set X.Idx)) :
      Set (X.stratum ⁻¹' (D' : Set X.Idx)))) :
    ((X.facePLHomeomorphRestrict hs).symm y).val = y := by
  rw [facePLHomeomorphRestrict, PLHomeomorph.symm_trans_apply,
    coe_facePLHomeomorphLowerSetIic_symm_apply, coe_lowerSetPLHomeomorphRestrict_symm_apply]

/-- The stratum in the cell of the image of a point of the face at `s` under the inclusion onto
a closed piece of the union over `D'` is the stratum of the point in the face. -/
theorem stratum_facePLHomeomorphRestrict_apply {s : X.Idx} (hs : s ∈ D') (x : X.face s) :
    X.stratum (X.facePLHomeomorphRestrict hs x : X.stratum ⁻¹' (D' : Set X.Idx)) =
      ((X.face s).stratum x).val := by
  rw [coe_coe_facePLHomeomorphRestrict_apply, face_stratum]

end Pieces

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

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
