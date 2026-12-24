/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Retriangulation
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.IsoFace

/-!
# Collared cells

The **boundary** `SymplecticGeometry.PLCell.boundary X` of a cell `X` is the union of its proper
closed strata, the points whose stratum is not the greatest one. It is the set of points whose
barycentric coordinates are supported on the pseudomanifold boundary of the subcomplex of the
greatest stratum (`SymplecticGeometry.PLCell.preimage_Iio` at the greatest stratum), so it is
triangulated by the restriction of the triangulation of `X` to that subcomplex
(`SymplecticGeometry.PLCell.boundaryTriangulation`).

A **collar of the boundary** (`SymplecticGeometry.PLCell.BoundaryCollar`) is a map
`c : ∂X × Δ¹ → X`, with `Δ¹` the standard `1`-simplex, which is

* piecewise linear for the product of the triangulation of `∂X` with that of `Δ¹`
  (`SymplecticGeometry.OrderedTriangulation.prod`);
* injective;
* a topological collar of `∂X` in the sense of Tau Ceti (`TauCeti.IsCollar`) on the half-open
  part `∂X × [0, 1)`, read through the parametrization `Convexity.StdSimplex.homeomorphI` of `Δ¹`
  by the unit interval: an open embedding, equal to the inclusion of `∂X` at `0`.

Injectivity and the value at `0` make a collar valued in the open greatest stratum off `∂X × {0}`
(`SymplecticGeometry.PLCell.BoundaryCollar.stratum_apply_of_ne`).

The open embedding makes the image of `∂X × [0, 1)` open in `X`, so that the collar meets the
rest of `X` only along `c(∂X × {1})`, and the image of `c` is a neighbourhood of `∂X`
(`SymplecticGeometry.PLCell.BoundaryCollar.range_mem_nhdsSet`).

As an injective piecewise-linear map, a collar is a closed embedding
(`SymplecticGeometry.PLCell.BoundaryCollar.isClosedEmbedding`, by the general fact
`SymplecticGeometry.OrderedTriangulation.IsPLMap.isClosedEmbedding`), so a homeomorphism onto
its image, which is closed. Its inverse on the image is piecewise linear in barycentric
coordinates (`SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLOn_leftInverse`), by the
general fact for injective piecewise-linear maps
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.exists_isPLOn_leftInverse`).

A cell is **collared** (`SymplecticGeometry.PLCell.IsCollared`) when the boundary of each of its
faces has a collar. This is the conclusion of the collaring theorem of PL topology
[RourkeSanderson1972, Chapter 2], asked as a hypothesis: Pardon [Pardon2016, §8.7] asks the cells
of his MF-sets to be PL manifolds with cells, for which it holds, and his proof of Lemma 8.7.7
uses it to extend triangulations from the boundary of a cell over the cell. Here:

* collars are carried along isomorphisms of cells (`SymplecticGeometry.PLCell.BoundaryCollar.map`),
  so collared cells are closed under isomorphisms (`SymplecticGeometry.PLCell.IsCollared.of_iso`),
  in particular under passing to the cell of a compatible retriangulation
  (`SymplecticGeometry.PLCell.IsCompatible.isCollared_toPLCell`);
* a face of a face of `X` is isomorphic to a face of `X` (`SymplecticGeometry.PLCell.faceFaceIso`),
  so the faces of a collared cell are collared (`SymplecticGeometry.PLCell.IsCollared.face`);
* a cell with one stratum has empty boundary, and an empty boundary has a collar
  (`SymplecticGeometry.PLCell.BoundaryCollar.ofIsEmpty`, as `TauCeti.isCollared_of_isEmpty`), so
  cells with one stratum, the model circle among them, are collared
  (`SymplecticGeometry.PLCell.isCollared_of_subsingleton`,
  `SymplecticGeometry.PLCell.isCollared_circle`).

## Main definitions

* `SymplecticGeometry.PLCell.boundary`, `SymplecticGeometry.PLCell.boundaryTriangulation`: the
  boundary of a cell and its triangulation.
* `SymplecticGeometry.PLCell.Iso.boundaryPLHomeomorph`: an isomorphism of cells restricted to
  the boundaries, a piecewise-linear homeomorphism.
* `SymplecticGeometry.PLCell.BoundaryCollar`: collars of the boundary of a cell.
* `SymplecticGeometry.PLCell.BoundaryCollar.map`: the collar carried along an isomorphism.
* `SymplecticGeometry.PLCell.BoundaryCollar.ofIsEmpty`: the collar of an empty boundary.
* `SymplecticGeometry.PLCell.IsCollared`: collared cells.

## Main results

* `SymplecticGeometry.PLCell.BoundaryCollar.apply_single_zero`: a collar is the inclusion at `0`.
* `SymplecticGeometry.PLCell.BoundaryCollar.stratum_apply_of_ne`: off `∂X × {0}`, a collar is
  valued in the open greatest stratum.
* `SymplecticGeometry.PLCell.BoundaryCollar.range_mem_nhdsSet`: the image of a collar is a
  neighbourhood of the boundary.
* `SymplecticGeometry.PLCell.BoundaryCollar.isClosedEmbedding`,
  `SymplecticGeometry.PLCell.BoundaryCollar.isClosed_range`: a collar is a closed embedding, with
  closed image.
* `SymplecticGeometry.PLCell.BoundaryCollar.exists_isPLOn_leftInverse`: the inverse of a collar
  on its image is piecewise linear in barycentric coordinates.
* `SymplecticGeometry.PLCell.IsCollared.of_iso`, `SymplecticGeometry.PLCell.Iso.isCollared_iff`:
  collared cells are closed under isomorphisms.
* `SymplecticGeometry.PLCell.IsCollared.face`: the faces of a collared cell are collared.
* `SymplecticGeometry.PLCell.isCollared_of_subsingleton`,
  `SymplecticGeometry.PLCell.isCollared_circle`: cells with one stratum are collared.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Set Topology AbstractSimplicialComplex

namespace SymplecticGeometry

namespace PLCell

universe u

variable (X : PLCell.{u}) {Y : PLCell.{u}}

/-! ### The boundary of a cell -/

/-- The **boundary** of a cell: the union of its proper closed strata, the points whose stratum
is below the greatest one. -/
def boundary : Set X :=
  X.stratum ⁻¹' Iio ⊤

/-- The boundary of a cell is the union of its closed strata below the greatest one. -/
theorem boundary_def : X.boundary = X.stratum ⁻¹' Iio ⊤ :=
  (rfl)

variable {X} in
/-- A point lies in the boundary of a cell exactly when its stratum is not the greatest one. -/
theorem mem_boundary_iff {x : X} : x ∈ X.boundary ↔ X.stratum x ≠ ⊤ := by
  rw [boundary_def, mem_preimage, mem_Iio, lt_top_iff_ne_top]

variable {X} in
/-- A point of the face of a cell at `s` lies in the boundary of the face exactly when its
stratum in the cell is below `s`. -/
theorem mem_boundary_face_iff {s : X.Idx} (x : X.face s) :
    x ∈ (X.face s).boundary ↔ X.stratum x.val < s :=
  mem_boundary_iff.trans <|
    Subtype.ext_iff.not.trans (lt_iff_le_and_ne.trans (and_iff_right x.property)).symm

/-- The pseudomanifold boundary of the subcomplex of the greatest stratum is a subcomplex of the
triangulating complex. -/
theorem pseudomanifoldBoundary_top_le :
    (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤) ≤
      X.triangulation.K.toPreAbstractSimplicialComplex :=
  ((X.subcomplex ⊤).pseudomanifoldBoundary_le (X.dim ⊤)).trans (X.subcomplex_le ⊤)

/-- The triangulation of the boundary of a cell: the restriction of the triangulation of the cell
to the pseudomanifold boundary of the subcomplex of the greatest stratum. The body is exposed so
that its vertices are, by definition, those of that pseudomanifold boundary, as for
`SymplecticGeometry.PLCell.face`. -/
@[expose]
def boundaryTriangulation : OrderedTriangulation X.boundary :=
  X.triangulation.restrict _ X.pseudomanifoldBoundary_top_le X.boundary
    (X.boundary_def.trans (X.preimage_Iio ⊤))

/-- The triangulation of the boundary of a cell is the restriction of the triangulation of the
cell to the pseudomanifold boundary of the subcomplex of the greatest stratum. -/
theorem boundaryTriangulation_def :
    X.boundaryTriangulation = X.triangulation.restrict _ X.pseudomanifoldBoundary_top_le X.boundary
      (X.boundary_def.trans (X.preimage_Iio ⊤)) :=
  (rfl)

/-- A face of the boundary triangulation of a cell is a set of vertices of the pseudomanifold
boundary of the subcomplex of the greatest stratum that is a face of that pseudomanifold
boundary. -/
theorem mem_boundaryTriangulation_K_iff (σ : Finset X.boundaryTriangulation.ι) :
    σ ∈ X.boundaryTriangulation.K ↔
      σ.map (Function.Embedding.subtype
        (· ∈ ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).vertices)) ∈
        (X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤) :=
  X.triangulation.mem_restrict_K_iff X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) σ

/-- The face that supports the barycentric coordinates of a point `x` of the boundary of a cell
for the boundary triangulation, mapped into the vertices of the triangulation of the cell, is the
face that supports those of `x` for the triangulation of the cell. -/
theorem map_support_boundaryTriangulation_e_symm (x : X.boundary) :
    (X.boundaryTriangulation.e.symm x).val.support.map
        (Function.Embedding.subtype
          (· ∈ ((X.subcomplex ⊤).pseudomanifoldBoundary (X.dim ⊤)).vertices)) =
      (X.triangulation.e.symm x.val).val.support :=
  X.triangulation.map_support_restrict_e_symm X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) x

/-- The inclusion of the boundary of a cell is piecewise linear. -/
theorem isPLMap_boundary_val :
    X.boundaryTriangulation.IsPLMap X.triangulation Subtype.val :=
  X.triangulation.isPLMap_restrict_val X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤))

variable {X} in
/-- A map into the boundary of a cell is piecewise linear into the boundary triangulation exactly
when its composite with the inclusion of the boundary is piecewise linear into the triangulation
of the cell. -/
theorem isPLMap_boundaryTriangulation_iff {N : Type*} [TopologicalSpace N]
    {r : OrderedTriangulation N} {f : N → X.boundary} :
    r.IsPLMap X.boundaryTriangulation f ↔ r.IsPLMap X.triangulation (Subtype.val ∘ f) :=
  X.triangulation.isPLMap_restrict_right_iff X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤))

/-- A cell with one stratum has empty boundary. -/
instance isEmpty_boundary [Subsingleton X.Idx] : IsEmpty X.boundary :=
  ⟨fun x => mem_boundary_iff.mp x.property (Subsingleton.elim _ _)⟩

namespace Iso

variable {X}

/-- An isomorphism of cells maps a point into the boundary exactly when the point lies in the
boundary. -/
theorem apply_mem_boundary_iff (f : X ⟶ Y) {x : X} : f x ∈ Y.boundary ↔ x ∈ X.boundary := by
  rw [mem_boundary_iff, mem_boundary_iff, Iso.stratum_apply, ← (Iso.idxIso f).map_top,
    Ne, Ne, (Iso.idxIso f).apply_eq_iff_eq]

/-- An isomorphism of cells restricts to a piecewise-linear homeomorphism of their
boundaries. -/
def boundaryPLHomeomorph (f : X ⟶ Y) :
    OrderedTriangulation.PLHomeomorph X.boundaryTriangulation Y.boundaryTriangulation :=
  f.toPLHomeomorph.restrict X.pseudomanifoldBoundary_top_le
    (X.boundary_def.trans (X.preimage_Iio ⊤)) Y.pseudomanifoldBoundary_top_le
    (Y.boundary_def.trans (Y.preimage_Iio ⊤)) fun _ => by
      rw [Iso.coe_toPLHomeomorph, apply_mem_boundary_iff]

/-- The restriction of an isomorphism of cells to the boundaries maps a point as the
isomorphism does. -/
@[simp]
theorem coe_boundaryPLHomeomorph_apply (f : X ⟶ Y) (x : X.boundary) :
    (boundaryPLHomeomorph f x : Y) = f x :=
  (OrderedTriangulation.PLHomeomorph.coe_restrict_apply _ _ _ _ _ _ x).trans
    (congrFun (Iso.coe_toPLHomeomorph f) x.val)

/-- The inverse of the restriction of an isomorphism of cells to the boundaries maps a point as
the inverse isomorphism does. -/
@[simp]
theorem coe_boundaryPLHomeomorph_symm_apply (f : X ⟶ Y) (y : Y.boundary) :
    ((boundaryPLHomeomorph f).symm y : X) = inv f y.val := by
  have h := congrArg Subtype.val ((boundaryPLHomeomorph f).apply_symm_apply y)
  rw [coe_boundaryPLHomeomorph_apply] at h
  rw [← h, IsIso.hom_inv_id_apply]

end Iso

/-! ### Collars of the boundary -/

/-- A **collar of the boundary** of a cell `X`: a map `∂X × Δ¹ → X`, with `Δ¹` the standard
`1`-simplex, that is piecewise linear for the product of the triangulations of `∂X` and `Δ¹`,
injective, and a topological collar of `∂X` on `∂X × [0, 1)` (an open embedding that is the
inclusion at `0`, `TauCeti.IsCollar`), where `Δ¹` is parametrized by the unit interval through
`Convexity.StdSimplex.homeomorphI`. -/
structure BoundaryCollar where
  /-- The map of the collar. -/
  toFun : X.boundary × Convexity.StdSimplex ℝ (Fin 2) → X
  /-- The collar is piecewise linear. Use `BoundaryCollar.isPLMap` instead. -/
  isPLMap' : (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
    X.triangulation toFun
  /-- The collar is injective. Use `BoundaryCollar.injective` instead. -/
  injective' : Function.Injective toFun
  /-- On `∂X × [0, 1)` the collar is a topological collar of the boundary. Use
  `BoundaryCollar.isCollar` instead. -/
  isCollar' : TauCeti.IsCollar (Subtype.val : X.boundary → X) fun p =>
    toFun (p.1, Convexity.StdSimplex.homeomorphI.symm (inclusion Ico_subset_Icc_self p.2))

namespace BoundaryCollar

variable {X}

instance : FunLike X.BoundaryCollar (X.boundary × Convexity.StdSimplex ℝ (Fin 2)) X where
  coe := toFun
  coe_injective c d h := by cases c; cases d; congr

@[ext]
theorem ext {c d : X.BoundaryCollar} (h : ∀ p, c p = d p) : c = d :=
  DFunLike.ext _ _ h

/-- The field `toFun` of a collar is its map of points. -/
@[simp]
theorem toFun_eq_coe (c : X.BoundaryCollar) : c.toFun = ⇑c :=
  (rfl)

/-- A collar of the boundary is piecewise linear. -/
theorem isPLMap (c : X.BoundaryCollar) :
    (X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).IsPLMap
      X.triangulation c :=
  c.isPLMap'

/-- A collar of the boundary is injective. -/
theorem injective (c : X.BoundaryCollar) : Function.Injective c :=
  c.injective'

/-- On `∂X × [0, 1)`, a collar of the boundary is a topological collar of the boundary. -/
theorem isCollar (c : X.BoundaryCollar) :
    TauCeti.IsCollar (Subtype.val : X.boundary → X) fun p =>
      c (p.1, Convexity.StdSimplex.homeomorphI.symm (inclusion Ico_subset_Icc_self p.2)) :=
  c.isCollar'

/-- A collar of the boundary is continuous. -/
@[fun_prop]
theorem continuous (c : X.BoundaryCollar) : Continuous c :=
  c.isPLMap.continuous

/-- **A collar of the boundary is a closed embedding**, being an injective piecewise-linear map
(`SymplecticGeometry.OrderedTriangulation.IsPLMap.isClosedEmbedding`). So it is a homeomorphism
onto its image, `c.isClosedEmbedding.isEmbedding.toHomeomorph`. -/
theorem isClosedEmbedding (c : X.BoundaryCollar) : IsClosedEmbedding c :=
  c.isPLMap.isClosedEmbedding c.injective

/-- The image of a collar of the boundary is closed. -/
theorem isClosed_range (c : X.BoundaryCollar) : IsClosed (range c) :=
  c.isClosedEmbedding.isClosed_range

/-- **A collar of the boundary has a piecewise-linear inverse on its image**: some map of
barycentric coordinates, piecewise linear on the coordinates of the points of the image of `c`,
sends the coordinates of `c p` for the triangulation of `X` to those of `p` for the product
triangulation of `∂X × Δ¹`. -/
theorem exists_isPLOn_leftInverse (c : X.BoundaryCollar) :
    ∃ G : (X.triangulation.ι → ℝ) →
        ((X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).ι → ℝ),
      TauCeti.IsPLOn G (range fun p => ((X.triangulation.e.symm (c p)).val : _ → ℝ)) ∧
        ∀ p, G (X.triangulation.e.symm (c p)).val =
          (((X.boundaryTriangulation.prod (OrderedTriangulation.stdSimplex (Fin 2))).e.symm
            p).val : _ → ℝ) :=
  c.isPLMap.exists_isPLOn_leftInverse c.injective

/-- A collar of the boundary is the inclusion of the boundary at the vertex `0` of `Δ¹`. -/
@[simp]
theorem apply_single_zero (c : X.BoundaryCollar) (x : X.boundary) :
    c (x, Convexity.StdSimplex.single 0) = x := by
  have h := c.isCollar.apply_zero x
  have h0 : Convexity.StdSimplex.homeomorphI.symm
      (inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩) = Convexity.StdSimplex.single 0 :=
    (congrArg _ (Subtype.ext rfl : inclusion Ico_subset_Icc_self ⟨(0 : ℝ), by norm_num⟩ =
      (0 : unitInterval))).trans Convexity.StdSimplex.homeomorphI_symm_zero
  rw [h0] at h
  exact h

/-- Off `∂X × {0}`, a collar of the boundary is valued in the open greatest stratum: a point
`c (x, t)` of the boundary is also `c (c (x, t), 0)`, so `t = 0` by injectivity. -/
theorem stratum_apply_of_ne (c : X.BoundaryCollar) (x : X.boundary)
    {t : Convexity.StdSimplex ℝ (Fin 2)} (ht : t ≠ Convexity.StdSimplex.single 0) :
    X.stratum (c (x, t)) = ⊤ := by
  by_contra h
  have hy : c (x, t) ∈ X.boundary := mem_boundary_iff.mpr h
  exact ht (congrArg Prod.snd (c.injective
    ((c.apply_single_zero ⟨_, hy⟩).trans rfl : c (⟨_, hy⟩, _) = c (x, t)))).symm

/-- The image of a collar of the boundary is a neighbourhood of the boundary. -/
theorem range_mem_nhdsSet (c : X.BoundaryCollar) : range c ∈ 𝓝ˢ (X.boundary) := by
  refine Filter.mem_of_superset (c.isCollar.isOpenEmbedding.isOpen_range.mem_nhdsSet.mpr ?_) ?_
  · rintro x hx
    exact c.isCollar.range_subset_range ⟨⟨x, hx⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨_, rfl⟩

/-- A collar of the boundary of `X`, carried along an isomorphism of cells `f : X ⟶ Y`: the map
`(y, t) ↦ f (c (f⁻¹ y, t))`. -/
def map (f : X ⟶ Y) (c : X.BoundaryCollar) : Y.BoundaryCollar where
  toFun p := f (c ((Iso.boundaryPLHomeomorph f).symm p.1, p.2))
  isPLMap' := (Iso.isPLMap f).comp <| c.isPLMap.comp <|
    (Iso.boundaryPLHomeomorph f).symm.isPLMap_coe.prodMap (OrderedTriangulation.isPLMap_id _)
  injective' := (EquivLike.injective (ConcreteCategory.hom f)).comp <| c.injective.comp <|
    (EquivLike.injective (Iso.boundaryPLHomeomorph f).symm).prodMap Function.injective_id
  isCollar' := by
    have h := (c.isCollar.comp_homeomorph
      (Iso.boundaryPLHomeomorph f).symm.toHomeomorph).isOpenEmbedding_comp
      (ConcreteCategory.hom f).toPLHomeomorph.toHomeomorph.isOpenEmbedding
    have hval : ((ConcreteCategory.hom f).toPLHomeomorph.toHomeomorph ∘ Subtype.val ∘
        ⇑(Iso.boundaryPLHomeomorph f).symm.toHomeomorph) = Subtype.val :=
      funext fun y => by simp
    rw [hval] at h
    exact h

/-- The collar carried along an isomorphism maps `(y, t)` to `f (c (f⁻¹ y, t))`. -/
@[simp]
theorem map_apply (f : X ⟶ Y) (c : X.BoundaryCollar) (p : Y.boundary ×
    Convexity.StdSimplex ℝ (Fin 2)) :
    c.map f p = f (c ((Iso.boundaryPLHomeomorph f).symm p.1, p.2)) :=
  (rfl)

/-- The collar of an empty boundary, the empty map. -/
def ofIsEmpty [IsEmpty X.boundary] : X.BoundaryCollar where
  toFun p := isEmptyElim p.1
  isPLMap' := by
    obtain ⟨x⟩ := X.stratum_surjective.nonempty
    convert OrderedTriangulation.isPLMap_const _ X.triangulation x
    exact isEmptyElim ‹X.boundary × Convexity.StdSimplex ℝ (Fin 2)›.1
  injective' p := isEmptyElim p.1
  isCollar' := ⟨IsOpenEmbedding.of_isEmpty _, fun x => isEmptyElim x⟩

end BoundaryCollar

variable {X} in
/-- An isomorphism of cells carries collars of the boundary in both directions. -/
theorem Iso.nonempty_boundaryCollar_iff (f : X ⟶ Y) :
    Nonempty X.BoundaryCollar ↔ Nonempty Y.BoundaryCollar :=
  ⟨fun ⟨c⟩ => ⟨c.map f⟩, fun ⟨c⟩ => ⟨c.map (inv f)⟩⟩

/-! ### Collared cells -/

/-- A cell is **collared** when the boundary of each of its faces, the union of the proper
closed strata of the face, has a collar (`SymplecticGeometry.PLCell.BoundaryCollar`). -/
def IsCollared : Prop :=
  ∀ s, Nonempty (X.face s).BoundaryCollar

variable {X}

/-- A cell is collared when the boundary of each of its faces has a collar. -/
theorem isCollared_iff : X.IsCollared ↔ ∀ s, Nonempty (X.face s).BoundaryCollar :=
  Iff.rfl

/-- **Collared cells are closed under isomorphisms.** -/
theorem IsCollared.of_iso (f : X ⟶ Y) (h : X.IsCollared) : Y.IsCollared := by
  intro s
  obtain ⟨s, rfl⟩ := (Iso.idxIso f).surjective s
  exact (Iso.nonempty_boundaryCollar_iff (Iso.face f s)).mp (h s)

/-- Isomorphic cells are collared together. -/
theorem Iso.isCollared_iff (f : X ⟶ Y) : X.IsCollared ↔ Y.IsCollared :=
  ⟨IsCollared.of_iso f, IsCollared.of_iso (inv f)⟩

/-- **The faces of a collared cell are collared**, since a face of a face of a cell is
isomorphic to a face of the cell. -/
theorem IsCollared.face (h : X.IsCollared) (s : X.Idx) : (X.face s).IsCollared := fun t =>
  (Iso.nonempty_boundaryCollar_iff (X.faceFaceIso s t)).mpr (h t.val)

/-- The boundary of a collared cell has a collar, as the cell is isomorphic to its face at the
greatest stratum. -/
theorem IsCollared.nonempty_boundaryCollar (h : X.IsCollared) : Nonempty X.BoundaryCollar :=
  (Iso.nonempty_boundaryCollar_iff X.faceTopIso).mp (h ⊤)

/-- **A cell with one stratum is collared**: the boundaries of its faces are empty. -/
theorem isCollared_of_subsingleton [Subsingleton X.Idx] : X.IsCollared := fun s =>
  have : Subsingleton (X.face s).Idx := inferInstanceAs (Subsingleton (Iic s))
  ⟨BoundaryCollar.ofIsEmpty⟩

/-- **The model circle is collared**, since it has one stratum. -/
theorem isCollared_circle : circle.IsCollared :=
  isCollared_of_subsingleton

/-- A collared cell stays collared when it is triangulated by a compatible retriangulation. -/
theorem IsCompatible.isCollared_toPLCell {r : X.triangulation.Retriangulation}
    (hr : X.IsCompatible r) (h : X.IsCollared) : hr.toPLCell.IsCollared :=
  h.of_iso hr.isoToPLCell

end PLCell

end SymplecticGeometry

end
