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
It is triangulated by a subcomplex of the triangulation of `X`: the supremum of the
subcomplexes of the strata in `D` (`SymplecticGeometry.PLCell.lowerSetSubcomplex`,
`SymplecticGeometry.PLCell.preimage_lowerSet`). The restriction of the triangulation of `X` to it
(`SymplecticGeometry.OrderedTriangulation.restrict`) is the **reference triangulation** of
`X.stratum ⁻¹' D` (`SymplecticGeometry.PLCell.lowerSetTriangulation`). For the lower set of the
strata below `s` the subcomplex is the pseudomanifold boundary of the subcomplex of `s`
(`SymplecticGeometry.PLCell.lowerSetSubcomplex_Iio`), and for the strata below or at `s` it is
the subcomplex of `s` (`SymplecticGeometry.PLCell.lowerSetSubcomplex_Iic`), the subcomplexes to
which `SymplecticGeometry.PLCell.boundaryTriangulation` and `SymplecticGeometry.PLCell.face`
restrict the triangulation of `X`.

A **PL triangulation of `X.stratum ⁻¹' D`**
(`SymplecticGeometry.PLCell.LowerSetPLTriangulation X D`) is a stratified PL triangulation
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation`) of the reference
triangulation, for the strata of `X` restricted to `X.stratum ⁻¹' D`, as PL triangulations of
the boundary (`SymplecticGeometry.PLCell.BoundaryPLTriangulation`) are for the boundary
triangulation. These are the intermediate stages of the triangulation of the boundary of a cell
that adds one closed stratum at a time, over larger and larger lower sets of strata, as in
Pardon's proof of [Pardon2016, Lemma 8.7.7].

The boundary of `X` is `X.stratum ⁻¹' Iio ⊤`, and its triangulation is the restriction of that of
`X` to the same subcomplex as the reference triangulation for `LowerSet.Iio ⊤`. So the identity
of points is a piecewise-linear homeomorphism between the two
(`SymplecticGeometry.PLCell.boundaryPLHomeomorphLowerSetIio`), and the transport of stratified
PL triangulations along it
(`SymplecticGeometry.OrderedTriangulation.StratifiedPLTriangulation.mapEquiv`) identifies PL
triangulations of the boundary with PL triangulations of `X.stratum ⁻¹' Iio ⊤`
(`SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`). It keeps the
triangulating complex and the subcomplexes of the strata, and keeps chain-stratified
triangulations chain-stratified.

## Main definitions

* `SymplecticGeometry.PLCell.lowerSetSubcomplex`: the subcomplex of the triangulation of a cell
  that triangulates the union of the closed strata over a lower set.
* `SymplecticGeometry.PLCell.lowerSetTriangulation`: the reference triangulation of that union.
* `SymplecticGeometry.PLCell.LowerSetPLTriangulation`: PL triangulations of that union.
* `SymplecticGeometry.PLCell.boundaryPLHomeomorphLowerSetIio`: the identity of points, from the
  boundary triangulation to the reference triangulation of `X.stratum ⁻¹' Iio ⊤`.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.toLowerSetIio`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.ofLowerSetIio`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.equivLowerSetIio`: PL triangulations of the
  boundary are PL triangulations of `X.stratum ⁻¹' Iio ⊤`, and conversely.

## Main results

* `SymplecticGeometry.PLCell.preimage_lowerSet`,
  `SymplecticGeometry.PLCell.eq_lowerSetSubcomplex`: the union of the closed strata over a lower
  set is the polyhedron of `lowerSetSubcomplex`, and of no other subcomplex.
* `SymplecticGeometry.PLCell.BoundaryPLTriangulation.isChainStratified_toLowerSetIio_iff`,
  `SymplecticGeometry.PLCell.BoundaryPLTriangulation.isChainStratified_ofLowerSetIio_iff`:
  the identification keeps chain-stratified triangulations chain-stratified, in both directions.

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
`s`. -/
@[simp]
theorem lowerSetSubcomplex_Iio (s : X.Idx) :
    X.lowerSetSubcomplex (LowerSet.Iio s) = (X.subcomplex s).pseudomanifoldBoundary (X.dim s) :=
  SetLike.ext fun σ =>
    mem_lowerSetSubcomplex_iff.trans (X.mem_pseudomanifoldBoundary_iff s σ).symm

/-- A point of a cell lies in a closed stratum over a lower set `D` exactly when the support of
its barycentric coordinates is a face of the subcomplex over `D`. -/
theorem stratum_mem_iff_support_mem (x : X) :
    X.stratum x ∈ D ↔ (X.triangulation.e.symm x).val.support ∈ X.lowerSetSubcomplex D := by
  simp_rw [mem_lowerSetSubcomplex_iff, ← X.stratum_le_iff_support_mem]
  exact ⟨fun h => ⟨_, h, le_rfl⟩, fun ⟨_, hs, h⟩ => D.lower h hs⟩

/-- The union of the closed strata of a cell over a lower set `D` is the image, under the
triangulation homeomorphism, of the polyhedron of the subcomplex over `D`. -/
theorem preimage_lowerSet :
    X.stratum ⁻¹' (D : Set X.Idx) =
      X.triangulation.e '' AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K
        (X.lowerSetSubcomplex D) :=
  Set.ext fun x =>
    (X.stratum_mem_iff_support_mem D x).trans
      X.triangulation.mem_image_e_realizationPolyhedron.symm

/-- The subcomplex over a lower set `D` is the only subcomplex of the triangulating complex whose
polyhedron is the union of the closed strata over `D`. -/
theorem eq_lowerSetSubcomplex {P : PreAbstractSimplicialComplex X.triangulation.ι}
    (hP : P ≤ X.triangulation.K.toPreAbstractSimplicialComplex)
    (hA : X.stratum ⁻¹' (D : Set X.Idx) = X.triangulation.e ''
      AbstractSimplicialComplex.realizationPolyhedron X.triangulation.K P) :
    P = X.lowerSetSubcomplex D :=
  (AbstractSimplicialComplex.realizationPolyhedron_inj hP (X.lowerSetSubcomplex_le D)).mp <|
    X.triangulation.e.injective.image_injective (hA.symm.trans (X.preimage_lowerSet D))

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
piecewise-linear homeomorphism: both triangulations restrict the triangulation of the cell to the
same subcomplex (`lowerSetSubcomplex_Iio`). -/
def boundaryPLHomeomorphLowerSetIio :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation
      (X.lowerSetTriangulation (LowerSet.Iio ⊤)) where
  toHomeomorph := Homeomorph.setCongr X.boundary_eq_preimage_lowerSet_Iio
  isPLMap := X.triangulation.isPLMap_restrict_inclusion _ _
    (X.boundary_def.trans (X.preimage_Iio ⊤)) (X.preimage_lowerSet _)
    (X.lowerSetSubcomplex_Iio ⊤).ge X.boundary_eq_preimage_lowerSet_Iio.subset

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one is, as a homeomorphism, the homeomorphism of equal sets. -/
theorem boundaryPLHomeomorphLowerSetIio_toHomeomorph :
    X.boundaryPLHomeomorphLowerSetIio.toHomeomorph =
      Homeomorph.setCongr X.boundary_eq_preimage_lowerSet_Iio :=
  (rfl)

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    (X.boundaryPLHomeomorphLowerSetIio x : X) = x := by
  rw [← OrderedTriangulation.PLHomeomorph.coe_toHomeomorph,
    boundaryPLHomeomorphLowerSetIio_toHomeomorph]
  -- `Homeomorph.setCongr` does not move points, by its definition, which Mathlib states in no
  -- lemma.
  rfl

/-- The inverse of the identity of points from the boundary to the union of the closed strata
below the greatest one does not move points. -/
theorem coe_boundaryPLHomeomorphLowerSetIio_symm_apply
    (x : X.stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet X.Idx)) :
    (X.boundaryPLHomeomorphLowerSetIio.symm x : X) = x := by
  rw [← OrderedTriangulation.PLHomeomorph.coe_toHomeomorph_symm,
    boundaryPLHomeomorphLowerSetIio_toHomeomorph]
  -- `Homeomorph.setCongr` does not move points, by its definition, which Mathlib states in no
  -- lemma.
  rfl

/-- The identity of points from the boundary to the union of the closed strata below the greatest
one keeps the stratum of each point. -/
theorem stratum_boundaryPLHomeomorphLowerSetIio_apply (x : X.boundary) :
    X.stratum (X.boundaryPLHomeomorphLowerSetIio x) = OrderIso.refl X.Idx (X.stratum x) :=
  congrArg X.stratum (X.coe_boundaryPLHomeomorphLowerSetIio_apply x)

/-- The inverse of the identity of points from the boundary to the union of the closed strata
below the greatest one keeps the stratum of each point. -/
theorem stratum_boundaryPLHomeomorphLowerSetIio_symm_apply
    (x : X.stratum ⁻¹' (LowerSet.Iio ⊤ : LowerSet X.Idx)) :
    X.stratum (X.boundaryPLHomeomorphLowerSetIio.symm x) =
      (OrderIso.refl X.Idx).symm (X.stratum x) :=
  congrArg X.stratum (X.coe_boundaryPLHomeomorphLowerSetIio_symm_apply x)

namespace BoundaryPLTriangulation

open OrderedTriangulation (StratifiedPLTriangulation)

variable {X}

/-- A PL triangulation `T` of the boundary of a cell, as a PL triangulation of the union of the
closed strata below the greatest one: the transport of `T` along the identity of points
`boundaryPLHomeomorphLowerSetIio`, with the identity of the strata. The body is exposed so that
its vertices, its complex and its subcomplexes are those of `T` by definition. -/
@[expose]
def toLowerSetIio (T : X.BoundaryPLTriangulation) : X.LowerSetPLTriangulation (LowerSet.Iio ⊤) :=
  StratifiedPLTriangulation.map T X.boundaryPLHomeomorphLowerSetIio (OrderIso.refl X.Idx)
    X.stratum_boundaryPLHomeomorphLowerSetIio_apply

/-- A PL triangulation `T` of the union of the closed strata below the greatest one, as a PL
triangulation of the boundary: the transport of `T` along the inverse of
`boundaryPLHomeomorphLowerSetIio`, with the identity of the strata. The body is exposed so that
its vertices, its complex and its subcomplexes are those of `T` by definition. -/
@[expose]
def ofLowerSetIio (T : X.LowerSetPLTriangulation (LowerSet.Iio ⊤)) : X.BoundaryPLTriangulation :=
  StratifiedPLTriangulation.map T X.boundaryPLHomeomorphLowerSetIio.symm
    (OrderIso.refl X.Idx).symm
    X.stratum_boundaryPLHomeomorphLowerSetIio_symm_apply

variable (T : X.BoundaryPLTriangulation) (T' : X.LowerSetPLTriangulation (LowerSet.Iio ⊤))

theorem toLowerSetIio_def :
    T.toLowerSetIio = StratifiedPLTriangulation.map T X.boundaryPLHomeomorphLowerSetIio
      (OrderIso.refl X.Idx) X.stratum_boundaryPLHomeomorphLowerSetIio_apply :=
  (rfl)

theorem ofLowerSetIio_def :
    ofLowerSetIio T' = StratifiedPLTriangulation.map T' X.boundaryPLHomeomorphLowerSetIio.symm
      (OrderIso.refl X.Idx).symm X.stratum_boundaryPLHomeomorphLowerSetIio_symm_apply :=
  (rfl)

/-- The triangulation of `T.toLowerSetIio` is that of `T`, carried along the identity of
points. -/
@[simp]
theorem toLowerSetIio_triangulation :
    T.toLowerSetIio.triangulation =
      T.triangulation.map (Homeomorph.setCongr X.boundary_eq_preimage_lowerSet_Iio) :=
  (rfl)

/-- The triangulation of `ofLowerSetIio T'` is that of `T'`, carried along the identity of
points. -/
@[simp]
theorem ofLowerSetIio_triangulation :
    (ofLowerSetIio T').triangulation =
      T'.triangulation.map (Homeomorph.setCongr X.boundary_eq_preimage_lowerSet_Iio.symm) := by
  rw [ofLowerSetIio_def, StratifiedPLTriangulation.map_triangulation,
    OrderedTriangulation.PLHomeomorph.symm_toHomeomorph,
    boundaryPLHomeomorphLowerSetIio_toHomeomorph]
  -- The inverse of the homeomorphism of equal sets is that of the reversed equality, by
  -- the definition of `Homeomorph.setCongr`.
  rfl

/-- The subcomplex of a stratum in `T.toLowerSetIio` is that of `T`. -/
theorem toLowerSetIio_subcomplex (s : X.Idx) : T.toLowerSetIio.subcomplex s = T.subcomplex s :=
  (rfl)

/-- The subcomplex of a stratum in `ofLowerSetIio T'` is that of `T'`. -/
theorem ofLowerSetIio_subcomplex (s : X.Idx) :
    (ofLowerSetIio T').subcomplex s = T'.subcomplex s :=
  (rfl)

/-- A simplex lies in the subcomplex of a stratum in `T.toLowerSetIio` exactly when it lies in
that of `T`. -/
@[simp]
theorem mem_toLowerSetIio_subcomplex_iff (s : X.Idx) (σ : Finset T.triangulation.ι) :
    σ ∈ T.toLowerSetIio.subcomplex s ↔ σ ∈ T.subcomplex s :=
  Iff.rfl

/-- A simplex lies in the subcomplex of a stratum in `ofLowerSetIio T'` exactly when it lies in
that of `T'`. -/
@[simp]
theorem mem_ofLowerSetIio_subcomplex_iff (s : X.Idx) (σ : Finset T'.triangulation.ι) :
    σ ∈ (ofLowerSetIio T').subcomplex s ↔ σ ∈ T'.subcomplex s :=
  Iff.rfl

/-- The stratum of a vertex in `T.toLowerSetIio` is its stratum in `T`. -/
@[simp]
theorem vertexStratum_toLowerSetIio (v : T.triangulation.ι) :
    T.toLowerSetIio.vertexStratum v = T.vertexStratum v := by
  -- `toLowerSetIio` is `StratifiedPLTriangulation.map` by definition, and the statement already
  -- needs this to read `v` as a vertex of `T.toLowerSetIio`, so `rw [toLowerSetIio_def]` cannot
  -- apply.
  exact StratifiedPLTriangulation.vertexStratum_map T _ (OrderIso.refl X.Idx) _ v

/-- The stratum of a vertex in `ofLowerSetIio T'` is its stratum in `T'`. -/
@[simp]
theorem vertexStratum_ofLowerSetIio (v : T'.triangulation.ι) :
    (ofLowerSetIio T').vertexStratum v = T'.vertexStratum v := by
  -- As in `vertexStratum_toLowerSetIio`.
  exact StratifiedPLTriangulation.vertexStratum_map T' _ (OrderIso.refl X.Idx).symm _ v

/-- `T.toLowerSetIio` is chain-stratified exactly when `T` is. -/
@[simp]
theorem isChainStratified_toLowerSetIio_iff :
    T.toLowerSetIio.IsChainStratified ↔ T.IsChainStratified := by
  rw [toLowerSetIio_def, StratifiedPLTriangulation.isChainStratified_map_iff]

/-- `ofLowerSetIio T'` is chain-stratified exactly when `T'` is. -/
@[simp]
theorem isChainStratified_ofLowerSetIio_iff :
    (ofLowerSetIio T').IsChainStratified ↔ T'.IsChainStratified := by
  rw [ofLowerSetIio_def, StratifiedPLTriangulation.isChainStratified_map_iff]

/-- `ofLowerSetIio` undoes `toLowerSetIio`. -/
@[simp]
theorem ofLowerSetIio_toLowerSetIio : ofLowerSetIio T.toLowerSetIio = T := by
  rw [ofLowerSetIio_def, toLowerSetIio_def]
  exact T.map_symm_map _ _ _

/-- `toLowerSetIio` undoes `ofLowerSetIio`. -/
@[simp]
theorem toLowerSetIio_ofLowerSetIio : (ofLowerSetIio T').toLowerSetIio = T' := by
  rw [toLowerSetIio_def, ofLowerSetIio_def]
  exact StratifiedPLTriangulation.map_map_symm _ _ _ T'

/-- **PL triangulations of the boundary are PL triangulations of the union of the closed strata
below the greatest one**: `toLowerSetIio`, with inverse `ofLowerSetIio`. Both keep the vertices,
the triangulating complex and the subcomplexes of the strata, and carry the triangulation along
the identity of points. -/
def equivLowerSetIio : X.BoundaryPLTriangulation ≃ X.LowerSetPLTriangulation (LowerSet.Iio ⊤) where
  toFun := toLowerSetIio
  invFun := ofLowerSetIio
  left_inv := ofLowerSetIio_toLowerSetIio
  right_inv := toLowerSetIio_ofLowerSetIio

@[simp]
theorem equivLowerSetIio_apply : equivLowerSetIio T = T.toLowerSetIio :=
  (rfl)

@[simp]
theorem equivLowerSetIio_symm_apply : equivLowerSetIio.symm T' = ofLowerSetIio T' :=
  (rfl)

/-- The identification of PL triangulations of the boundary with PL triangulations of the union
of the closed strata below the greatest one is the transport of stratified PL triangulations
along `boundaryPLHomeomorphLowerSetIio` and the identity of the strata. -/
theorem equivLowerSetIio_eq_mapEquiv :
    (equivLowerSetIio : X.BoundaryPLTriangulation ≃ _) =
      StratifiedPLTriangulation.mapEquiv X.boundaryPLHomeomorphLowerSetIio
        (OrderIso.refl X.Idx) X.stratum_boundaryPLHomeomorphLowerSetIio_apply :=
  Equiv.ext fun T => by
    rw [equivLowerSetIio_apply, StratifiedPLTriangulation.mapEquiv_apply, toLowerSetIio_def]

end BoundaryPLTriangulation

end PLCell

end SymplecticGeometry

end
