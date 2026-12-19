/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.IsPseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
public import SymplecticGeometry.Topology.PL.Triangulation.Restrict
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Geometry.Convex.ConvexSpace.Topology
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import TauCeti.Data.Set.Restrict

/-!
# Cells

A **cell** (`SymplecticGeometry.PLCell`) is a compact space `M` with an ordered triangulation
(`SymplecticGeometry.OrderedTriangulation`) and a stratification `σ : M → S` by a finite poset
`S` with a greatest element. Each closed stratum `σ⁻¹(Iic s)` is the polyhedron of a subcomplex
of the triangulating complex: the points of `M` whose barycentric coordinates are supported on a
face of that subcomplex. The open stratum `σ⁻¹{s}` is dense in the closed one, and the subcomplex
of `s` is an oriented pseudomanifold (`PreAbstractSimplicialComplex.IsPseudomanifold`) whose
boundary subcomplex is the union of the subcomplexes of the strata below `s`.

These are the cells from which the chain models of singular chains are built: maps from cells,
up to isomorphism of cells, generate the chains, and the pseudomanifold conditions give the
orientation modules, the incidence signs and the fundamental chains. Nothing here is specific to
circle actions. Pardon [Pardon2016, §8.7.1] asks the closed strata to be PL manifolds with
boundary; the pseudomanifold conditions are weaker (see
`SymplecticGeometry/AlgebraicTopology/SimplicialComplex/Pseudomanifold.lean`).

The **face** `SymplecticGeometry.PLCell.face X s` of a cell `X` at a stratum `s` is the closed
stratum `X.stratum ⁻¹' Iic s`, triangulated by the restriction of the triangulation of `X` to the
subcomplex of `s` (`SymplecticGeometry.OrderedTriangulation.restrict`) and stratified by the
strata below `s`, indexed by `Iic s`. Its pseudomanifold conditions are those of `X`, moved to
the vertices of the subcomplex of `s`
(`PreAbstractSimplicialComplex.isPseudomanifold_restrict_iff`,
`PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict`), and its stratification is that
of `X` restricted to the closed stratum (`TauCeti.IsStratification.restrictPreimage`). The
inclusion of a face is piecewise linear and maps strata onto strata.

An **isomorphism of cells** (`SymplecticGeometry.PLCell.Iso`) is a piecewise-linear homeomorphism
(`SymplecticGeometry.OrderedTriangulation.PLHomeomorph`) that maps strata to strata along an
order isomorphism of the index posets. Isomorphisms form a groupoid. The face of a cell at its
greatest stratum is isomorphic to the cell, and the face at `t` of the face at `s` is isomorphic
to the face at `t`.

The standard simplex `SymplecticGeometry.PLCell.simplex n` is Mathlib's
`Convexity.StdSimplex ℝ (Fin (n + 1))`, triangulated by
`SymplecticGeometry.OrderedTriangulation.simplex` and stratified by its faces. The strata are
indexed by the nonempty subsets `V` of `Fin (n + 1)`. A point lies in the closed stratum of `V`
when its weights are supported in `V` (`SymplecticGeometry.PLCell.simplex_stratum_le_iff`), and
in the open one when their support is `V` (`SymplecticGeometry.PLCell.simplex_stratum_eq_iff`).

The model circle `SymplecticGeometry.PLCell.circle` is `AddCircle 1`, triangulated by
`SymplecticGeometry.OrderedTriangulation.addCircle`, with a single stratum.

The **product** `SymplecticGeometry.PLCell.prod X Y` of cells is `X × Y`, triangulated by the
product of the triangulations (`SymplecticGeometry.OrderedTriangulation.prod`), with strata
indexed by `X.Idx × Y.Idx` under the product order: the stratum of `(x, y)` is the pair of the
strata of `x` and `y`, the subcomplex of `(s, t)` is the staircase product of those of `s` and `t`,
and its dimension is `X.dim s + Y.dim t`. Its pseudomanifold conditions are those of staircase
products (`PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`), and its
stratification is the product of those of the factors
(`SymplecticGeometry.PLCell.isStratification_prod`, by `TauCeti.IsStratification.prodMap`). The
two projections are piecewise linear (`SymplecticGeometry.PLCell.isPLMap_prod_fst`), and send
each stratum into a stratum (`SymplecticGeometry.PLCell.prod_stratum`). The symmetry
`X × Y ≃ Y × X` and the associator `(X × Y) × Z ≃ X × (Y × Z)` are isomorphisms of cells
(`SymplecticGeometry.PLCell.prodComm`, `SymplecticGeometry.PLCell.prodAssoc`), over Mathlib's
`OrderIso.prodComm` and `OrderIso.prodAssoc` on the indices of the strata.

The face of a product of cells at `(s, t)` is isomorphic to the product of the faces at `s` and
at `t` (`SymplecticGeometry.PLCell.faceProdIso`; see Pardon [Pardon2016, §8.7.2]): the closed
stratum of `(s, t)` is the product of the closed strata, and in barycentric coordinates the
isomorphism is the realization of the simplicial map that splits each vertex of the face of the
staircase product into its two coordinates.

## Main definitions

* `SymplecticGeometry.PLCell`: cells.
* `SymplecticGeometry.PLCell.face`: the face of a cell at a stratum.
* `SymplecticGeometry.PLCell.faceVertexEmb`: the inclusion of the vertices of a face into those
  of the cell.
* `SymplecticGeometry.PLCell.Iso`: isomorphisms of cells, with `refl`, `symm` and `trans`.
* `SymplecticGeometry.PLCell.faceTopIso`: the face of a cell at its greatest stratum is
  isomorphic to the cell.
* `SymplecticGeometry.PLCell.faceFaceIso`: a face of a face of a cell is isomorphic to a face of
  the cell.
* `SymplecticGeometry.PLCell.simplex n`: the standard `n`-simplex, stratified by its faces.
* `SymplecticGeometry.PLCell.circle`: the model circle.
* `SymplecticGeometry.PLCell.prod`: the product of two cells.
* `SymplecticGeometry.PLCell.prodComm`, `SymplecticGeometry.PLCell.prodAssoc`: the symmetry and
  the associator of products of cells, as isomorphisms of cells.
* `SymplecticGeometry.PLCell.faceProdIso`: the face of a product of cells at `(s, t)` is
  isomorphic to the product of the faces at `s` and at `t`.

## Main results

* `SymplecticGeometry.PLCell.isStratification`: the strata of a cell form a stratification in
  the sense of `TauCeti.IsStratification`.
* `SymplecticGeometry.PLCell.stratum_surjective`: every stratum of a cell is nonempty.
* `SymplecticGeometry.PLCell.isPLMap_face_val`: the inclusion of a face is piecewise linear.
* `SymplecticGeometry.PLCell.Iso.ext`: an isomorphism of cells is determined by its map of
  points.
* `SymplecticGeometry.PLCell.isPLMap_prod_fst`, `SymplecticGeometry.PLCell.isPLMap_prod_snd`:
  the projections from a product of cells are piecewise linear.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1–8.7.2
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

universe u

/-- A **cell**: a space `carrier` with an ordered triangulation and a stratification
`stratum : carrier → Idx` by a finite poset `Idx` with a greatest element, such that

* for each `s`, the closed stratum `stratum ⁻¹' Iic s` is the set of points whose barycentric
  coordinates are supported on a face of the subcomplex `subcomplex s` of the triangulating
  complex;
* each closed stratum is the closure of its open stratum `stratum ⁻¹' {s}`;
* each `subcomplex s` is an oriented pseudomanifold of dimension `dim s`, whose boundary
  subcomplex consists of the faces of the subcomplexes `subcomplex t` with `t < s`. -/
structure PLCell where
  /-- The underlying space. -/
  carrier : Type u
  /-- The topology of the underlying space. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The triangulation of the underlying space. -/
  triangulation : OrderedTriangulation carrier
  /-- The poset that indexes the strata. -/
  Idx : Type u
  /-- The order of the strata. -/
  [partialOrder : PartialOrder Idx]
  /-- There are finitely many strata. -/
  [finite : Finite Idx]
  /-- There is a greatest stratum. -/
  [orderTop : OrderTop Idx]
  /-- The stratum of each point. -/
  stratum : carrier → Idx
  /-- The subcomplex that triangulates each closed stratum. -/
  subcomplex : Idx → PreAbstractSimplicialComplex triangulation.ι
  /-- The subcomplexes are subcomplexes of the triangulating complex. -/
  subcomplex_le : ∀ s, subcomplex s ≤ triangulation.K.toPreAbstractSimplicialComplex
  /-- A point lies in the closed stratum of `s` exactly when its barycentric coordinates are
  supported on a face of `subcomplex s`. -/
  stratum_le_iff : ∀ x s, stratum x ≤ s ↔ (triangulation.e.symm x).val.support ∈ subcomplex s
  /-- Each closed stratum is the closure of its open stratum. -/
  closure_preimage_singleton : ∀ s, closure (stratum ⁻¹' {s}) = stratum ⁻¹' Iic s
  /-- The dimension of each stratum. -/
  dim : Idx → ℕ
  /-- Each closed stratum is an oriented pseudomanifold. -/
  isPseudomanifold : ∀ s, (subcomplex s).IsPseudomanifold (dim s)
  /-- The boundary of each closed stratum is the union of the closed strata below it. -/
  mem_pseudomanifoldBoundary_iff : ∀ s σ,
    σ ∈ (subcomplex s).pseudomanifoldBoundary (dim s) ↔ ∃ t < s, σ ∈ subcomplex t

namespace PLCell

attribute [instance] topologicalSpace partialOrder finite orderTop

instance : CoeSort PLCell.{u} (Type u) :=
  ⟨carrier⟩

variable (X : PLCell.{u})

/-- A closed stratum of a cell is the image, under the triangulation homeomorphism, of the
polyhedron of its subcomplex. -/
theorem preimage_Iic (s : X.Idx) :
    X.stratum ⁻¹' Iic s =
      X.triangulation.e '' {y | y.val.support ∈ X.subcomplex s} := by
  rw [X.triangulation.e.image_eq_preimage_symm]
  ext x
  exact X.stratum_le_iff x s

/-- The closed strata of a cell are closed. -/
theorem isClosed_preimage_Iic (s : X.Idx) : IsClosed (X.stratum ⁻¹' Iic s) := by
  rw [preimage_Iic]
  exact X.triangulation.e.isClosedMap _
    (AbstractSimplicialComplex.isClosed_setOf_support_mem (X.subcomplex_le s))

/-- The strata of a cell form a stratification. -/
theorem isStratification : TauCeti.IsStratification X.stratum :=
  TauCeti.isStratification_iff.mpr X.isClosed_preimage_Iic

/-- The barycentric coordinates of every point of a cell are supported on a face of the
subcomplex of the greatest stratum. -/
theorem support_mem_subcomplex_top (x : X) :
    (X.triangulation.e.symm x).val.support ∈ X.subcomplex ⊤ :=
  (X.stratum_le_iff x ⊤).mp le_top

/-- The subcomplexes of the strata of a cell are monotone in the stratum. -/
theorem subcomplex_mono {s t : X.Idx} (hst : s ≤ t) : X.subcomplex s ≤ X.subcomplex t := by
  intro σ hσ
  obtain ⟨y, hy⟩ := AbstractSimplicialComplex.exists_support_eq (X.subcomplex_le s hσ)
  have hs := (X.stratum_le_iff (X.triangulation.e y) s).mpr
    (by rwa [Homeomorph.symm_apply_apply, hy])
  have ht := (X.stratum_le_iff (X.triangulation.e y) t).mp (hs.trans hst)
  rwa [Homeomorph.symm_apply_apply, hy] at ht

/-- The subcomplex of the greatest stratum of a cell is the whole triangulating complex. -/
theorem subcomplex_top :
    X.subcomplex ⊤ = X.triangulation.K.toPreAbstractSimplicialComplex := by
  refine le_antisymm (X.subcomplex_le ⊤) fun σ hσ => ?_
  obtain ⟨y, hy⟩ := AbstractSimplicialComplex.exists_support_eq hσ
  have h := X.support_mem_subcomplex_top (X.triangulation.e y)
  rwa [Homeomorph.symm_apply_apply, hy] at h

/-- Every closed stratum of a cell is nonempty. -/
theorem nonempty_preimage_Iic (s : X.Idx) : (X.stratum ⁻¹' Iic s).Nonempty := by
  obtain ⟨σ, hσ, -⟩ := (X.isPseudomanifold s).exists_facet
  obtain ⟨y, hy⟩ := AbstractSimplicialComplex.exists_support_eq (X.subcomplex_le s hσ)
  refine ⟨X.triangulation.e y, (X.stratum_le_iff _ s).mpr ?_⟩
  rwa [Homeomorph.symm_apply_apply, hy]

/-- Every stratum of a cell is nonempty. -/
theorem stratum_surjective : Function.Surjective X.stratum := fun s => by
  have h := X.nonempty_preimage_Iic s
  rw [← X.closure_preimage_singleton s] at h
  exact closure_nonempty_iff.mp h

/-! ### Faces -/

/-- The vertices of the subcomplex of the stratum `s` of a cell: the vertices `v` of the
triangulation with `{v}` in the subcomplex of `s`. -/
abbrev faceVertices (s : X.Idx) : Set X.triangulation.ι :=
  {v | ({v} : Finset X.triangulation.ι) ∈ X.subcomplex s}

/-- For `t ≤ s`, every vertex of the subcomplex of `t` is a vertex of the subcomplex of `s`. -/
theorem mem_faceVertices_of_le {s t : X.Idx} (hts : t ≤ s) (v : X.triangulation.ι)
    (hv : ({v} : Finset X.triangulation.ι) ∈ X.subcomplex t) : v ∈ X.faceVertices s :=
  X.subcomplex_mono hts hv

/-- The **face** of a cell `X` at a stratum `s`: the closed stratum `X.stratum ⁻¹' Iic s`,
triangulated by the restriction of the triangulation of `X` to the subcomplex of `s`, and
stratified by the strata of `X` below `s`, indexed by `Iic s` (`Set.restrictPreimage`). The
subcomplex of `t ≤ s` is that of `t` in `X`, on the vertices of the subcomplex of `s`, and its
dimension is that of `t` in `X`. The body is exposed so that the underlying space and the index
poset are the closed stratum and `Iic s` by definition. -/
@[expose]
def face (s : X.Idx) : PLCell.{u} where
  carrier := X.stratum ⁻¹' Iic s
  triangulation := X.triangulation.restrict (X.subcomplex s) (X.subcomplex_le s)
    (X.stratum ⁻¹' Iic s) fun x => X.stratum_le_iff x s
  Idx := Iic s
  stratum := (Iic s).restrictPreimage X.stratum
  subcomplex t := (X.subcomplex t).restrict (X.faceVertices s)
  subcomplex_le t σ hσ :=
    (OrderedTriangulation.mem_restrict_K_iff _ _ _ σ).mpr <| X.subcomplex_mono t.property <|
      (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ
  stratum_le_iff x t := by
    refine Subtype.coe_le_coe.symm.trans ((X.stratum_le_iff x t).trans ?_)
    rw [← X.triangulation.map_support_restrict_e_symm (X.subcomplex_le s)
      (A := X.stratum ⁻¹' Iic s) (fun x => X.stratum_le_iff x s) x]
    exact (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _).symm
  closure_preimage_singleton t := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      image_val_preimage_restrictPreimage, image_singleton, X.closure_preimage_singleton,
      preimage_restrictPreimage_Iic]
  dim t := X.dim t
  isPseudomanifold t :=
    (PreAbstractSimplicialComplex.isPseudomanifold_restrict_iff
      (X.mem_faceVertices_of_le t.property)).mpr (X.isPseudomanifold t)
  mem_pseudomanifoldBoundary_iff t σ :=
    (SetLike.ext_iff.mp (PreAbstractSimplicialComplex.pseudomanifoldBoundary_restrict
      (k := X.dim t) (X.mem_faceVertices_of_le t.property)) σ).trans <|
      (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).trans <|
      (X.mem_pseudomanifoldBoundary_iff t _).trans
        ⟨fun ⟨u, hu, hσ⟩ => ⟨⟨u, hu.le.trans t.property⟩, Subtype.mk_lt_mk.mpr hu,
            (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mpr hσ⟩,
          fun ⟨u, hu, hσ⟩ => ⟨u, Subtype.coe_lt_coe.mpr hu,
            (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ⟩⟩

/-- The inclusion of the vertices of the face of `X` at `s` into the vertices of `X`. -/
def faceVertexEmb (s : X.Idx) : (X.face s).triangulation.ι ↪ X.triangulation.ι :=
  Function.Embedding.subtype _

section Face

variable {X} {s : X.Idx}

/-- The inclusion of the vertices of the face of `X` at `s` sends a vertex to itself as a vertex
of `X`. -/
@[simp]
theorem faceVertexEmb_apply (v : (X.face s).triangulation.ι) :
    X.faceVertexEmb s v = Subtype.val (p := (· ∈ X.faceVertices s)) v :=
  (rfl)

/-- The triangulation of the face of `X` at `s` is the restriction of the triangulation of `X` to
the subcomplex of `s`. -/
theorem face_triangulation :
    (X.face s).triangulation = X.triangulation.restrict (X.subcomplex s) (X.subcomplex_le s)
      (X.stratum ⁻¹' Iic s) fun x => X.stratum_le_iff x s :=
  (rfl)

/-- The stratification of the face of `X` at `s` is that of `X`, restricted to the closed stratum
of `s`. -/
theorem face_stratum_eq :
    (X.face s).stratum = ((Iic s).restrictPreimage X.stratum : X.face s → (X.face s).Idx) :=
  (rfl)

/-- The greatest stratum of the face of `X` at `s` is `s`. -/
@[simp]
theorem coe_top_face : (⊤ : (X.face s).Idx).val = s :=
  (rfl)

/-- The stratum of a point of the face of `X` at `s` is its stratum in `X`. -/
@[simp]
theorem face_stratum (x : X.face s) : ((X.face s).stratum x).val = X.stratum x.val :=
  (rfl)

/-- The subcomplex of the stratum `t` of the face of `X` at `s` is the subcomplex of `t` in `X`,
on the vertices of the subcomplex of `s`. -/
theorem face_subcomplex (t : (X.face s).Idx) :
    (X.face s).subcomplex t = (X.subcomplex t.val).restrict (X.faceVertices s) :=
  (rfl)

/-- A simplex of the face of `X` at `s` lies in the subcomplex of the stratum `t` of the face
exactly when its image in the vertices of `X` lies in the subcomplex of `t` in `X`. -/
@[simp]
theorem mem_face_subcomplex_iff (t : (X.face s).Idx) (σ : Finset (X.face s).triangulation.ι) :
    σ ∈ (X.face s).subcomplex t ↔
      σ.map (X.faceVertexEmb s) ∈ X.subcomplex t.val :=
  PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ _

/-- The stratum `t` of the face of `X` at `s` has the dimension of `t` in `X`. -/
@[simp]
theorem face_dim (t : (X.face s).Idx) : (X.face s).dim t = X.dim t.val :=
  (rfl)

/-- A point of the face of `X` at `s` lies in the closed stratum of `t` of the face exactly when
it lies in that of `t` in `X`. -/
@[simp]
theorem face_stratum_le_iff {x : X.face s} {t : (X.face s).Idx} :
    (X.face s).stratum x ≤ t ↔ X.stratum x.val ≤ t.val :=
  Subtype.coe_le_coe.symm

/-- Pushed forward along the inclusion of vertices, the barycentric coordinates of a point `x` of
the face of `X` at `s` are those of `x` in `X`. -/
theorem face_e_symm_val (x : X.face s) :
    Finsupp.mapDomain (X.faceVertexEmb s) ((X.face s).triangulation.e.symm x).val =
      (X.triangulation.e.symm x.val).val :=
  X.triangulation.restrict_e_symm_val (X.subcomplex_le s) (fun x => X.stratum_le_iff x s) x

/-- The point of `X` given by a point `y` of the realization of the complex of the face of `X`
at `s` has the barycentric coordinates of `y`, pushed forward along the inclusion of
vertices. -/
theorem symm_face_e_val (y : AbstractSimplicialComplex.Realization (X.face s).triangulation.K) :
    (X.triangulation.e.symm ((X.face s).triangulation.e y).val).val =
      Finsupp.mapDomain (X.faceVertexEmb s) y.val :=
  X.triangulation.symm_restrict_e_val (X.subcomplex_le s) (A := X.stratum ⁻¹' Iic s)
    (fun x => X.stratum_le_iff x s) y

/-- The stratification of the face of `X` at `s` is the restriction of the stratification of `X`
to the closed stratum of `s` (`TauCeti.IsStratification.restrictPreimage`). -/
theorem isStratification_face :
    (X.face s).isStratification = X.isStratification.restrictPreimage (Iic s) :=
  (rfl)

/-- The inclusion of the face of `X` at `s` into `X` is piecewise linear. -/
theorem isPLMap_face_val :
    (X.face s).triangulation.IsPLMap X.triangulation (Subtype.val : X.face s → X) :=
  X.triangulation.isPLMap_restrict_val (X.subcomplex_le s) fun x => X.stratum_le_iff x s

/-- The inclusion of the face of `X` at `s` into `X` maps the stratum of index `t` of the face
onto the stratum of index `t` of `X`. -/
theorem image_val_face_preimage_singleton (t : (X.face s).Idx) :
    (Subtype.val : X.face s → X) '' ((X.face s).stratum ⁻¹' {t}) = X.stratum ⁻¹' {t.val} :=
  (image_val_preimage_restrictPreimage _).trans (congrArg _ (image_singleton (a := t)))

end Face

/-! ### Isomorphisms of cells -/

/-- An **isomorphism of cells** from `X` to `Y`: a piecewise-linear homeomorphism of the
underlying spaces and an order isomorphism of the index posets of the strata such that the
homeomorphism maps the stratum of index `s` onto the stratum of index `idxIso s`. -/
structure Iso (X Y : PLCell.{u}) where
  /-- The underlying piecewise-linear homeomorphism. -/
  toPLHomeomorph : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation
  /-- The order isomorphism of the index posets. -/
  idxIso : X.Idx ≃o Y.Idx
  /-- The homeomorphism maps strata to strata. -/
  stratum_apply' : ∀ x, Y.stratum (toPLHomeomorph x) = idxIso (X.stratum x)

namespace Iso

variable {X} {Y Z W : PLCell.{u}}

instance : EquivLike (Iso X Y) X Y where
  coe f := f.toPLHomeomorph
  inv f := f.toPLHomeomorph.symm
  left_inv f := f.toPLHomeomorph.symm_apply_apply
  right_inv f := f.toPLHomeomorph.apply_symm_apply
  coe_injective' f g h _ := by
    obtain ⟨f, φ, hf⟩ := f
    obtain ⟨g, ψ, hg⟩ := g
    obtain rfl : f = g := OrderedTriangulation.PLHomeomorph.ext (congrFun h)
    obtain rfl : φ = ψ := OrderIso.ext <| funext fun s => by
      obtain ⟨x, rfl⟩ := X.stratum_surjective s
      rw [← hf, ← hg]
    rfl

instance : HomeomorphClass (Iso X Y) X Y where
  map_continuous f := f.toPLHomeomorph.toHomeomorph.continuous
  inv_continuous f := f.toPLHomeomorph.symm.toHomeomorph.continuous

@[simp]
theorem coe_toPLHomeomorph (f : Iso X Y) : ⇑f.toPLHomeomorph = f :=
  (rfl)

@[simp]
theorem coe_mk (h : OrderedTriangulation.PLHomeomorph X.triangulation Y.triangulation)
    (φ : X.Idx ≃o Y.Idx) (hh : ∀ x, Y.stratum (h x) = φ (X.stratum x)) :
    ⇑(⟨h, φ, hh⟩ : Iso X Y) = h :=
  (rfl)

/-- An isomorphism of cells is determined by its map of points: the order isomorphism of the
strata is then determined, since every stratum is nonempty. -/
@[ext]
theorem ext {f g : Iso X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem toPLHomeomorph_injective :
    Function.Injective (toPLHomeomorph : Iso X Y → _) := fun _ _ h =>
  ext fun x => congrArg (· x) h

/-- An isomorphism of cells maps strata to strata. -/
@[simp]
theorem stratum_apply (f : Iso X Y) (x : X) : Y.stratum (f x) = f.idxIso (X.stratum x) :=
  f.stratum_apply' x

/-- An isomorphism of cells is piecewise linear. -/
theorem isPLMap (f : Iso X Y) : X.triangulation.IsPLMap Y.triangulation f :=
  f.toPLHomeomorph.isPLMap

/-- The identity of a cell. -/
protected def refl (X : PLCell.{u}) : Iso X X where
  toPLHomeomorph := OrderedTriangulation.PLHomeomorph.refl X.triangulation
  idxIso := OrderIso.refl X.Idx
  stratum_apply' x := by simp

/-- The inverse of an isomorphism of cells. -/
protected def symm (f : Iso X Y) : Iso Y X where
  toPLHomeomorph := f.toPLHomeomorph.symm
  idxIso := f.idxIso.symm
  stratum_apply' y := by
    rw [OrderIso.eq_symm_apply, ← f.stratum_apply']
    exact congrArg Y.stratum (f.toPLHomeomorph.apply_symm_apply y)

/-- The composite of two isomorphisms of cells. -/
protected def trans (f : Iso X Y) (g : Iso Y Z) : Iso X Z where
  toPLHomeomorph := f.toPLHomeomorph.trans g.toPLHomeomorph
  idxIso := f.idxIso.trans g.idxIso
  stratum_apply' x := by
    rw [OrderedTriangulation.PLHomeomorph.trans_apply, g.stratum_apply', f.stratum_apply',
      OrderIso.trans_apply]

@[simp]
theorem refl_toPLHomeomorph (X : PLCell.{u}) :
    (Iso.refl X).toPLHomeomorph = OrderedTriangulation.PLHomeomorph.refl X.triangulation :=
  (rfl)

@[simp]
theorem symm_toPLHomeomorph (f : Iso X Y) : f.symm.toPLHomeomorph = f.toPLHomeomorph.symm :=
  (rfl)

@[simp]
theorem trans_toPLHomeomorph (f : Iso X Y) (g : Iso Y Z) :
    (f.trans g).toPLHomeomorph = f.toPLHomeomorph.trans g.toPLHomeomorph :=
  (rfl)

@[simp]
theorem refl_idxIso (X : PLCell.{u}) : (Iso.refl X).idxIso = OrderIso.refl X.Idx :=
  (rfl)

@[simp]
theorem symm_idxIso (f : Iso X Y) : f.symm.idxIso = f.idxIso.symm :=
  (rfl)

@[simp]
theorem trans_idxIso (f : Iso X Y) (g : Iso Y Z) :
    (f.trans g).idxIso = f.idxIso.trans g.idxIso :=
  (rfl)

@[simp]
theorem coe_toPLHomeomorph_symm (f : Iso X Y) : ⇑f.toPLHomeomorph.symm = f.symm := by
  rw [← coe_toPLHomeomorph, symm_toPLHomeomorph]

@[simp]
theorem coe_refl (X : PLCell.{u}) : ⇑(Iso.refl X) = id := by
  rw [← coe_toPLHomeomorph, refl_toPLHomeomorph, OrderedTriangulation.PLHomeomorph.coe_refl]

theorem coe_trans (f : Iso X Y) (g : Iso Y Z) : ⇑(f.trans g) = g ∘ f := by
  rw [← coe_toPLHomeomorph, trans_toPLHomeomorph, OrderedTriangulation.PLHomeomorph.coe_trans,
    coe_toPLHomeomorph, coe_toPLHomeomorph]

@[simp]
theorem trans_apply (f : Iso X Y) (g : Iso Y Z) (x : X) : f.trans g x = g (f x) := by
  rw [coe_trans, Function.comp_apply]

@[simp]
theorem symm_trans_apply (f : Iso X Y) (g : Iso Y Z) (z : Z) :
    (f.trans g).symm z = f.symm (g.symm z) := by
  rw [← coe_toPLHomeomorph, symm_toPLHomeomorph, trans_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.symm_trans_apply, coe_toPLHomeomorph_symm,
    coe_toPLHomeomorph_symm]

@[simp]
theorem symm_apply_apply (f : Iso X Y) (x : X) : f.symm (f x) = x := by
  rw [← coe_toPLHomeomorph_symm, ← coe_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.symm_apply_apply]

@[simp]
theorem apply_symm_apply (f : Iso X Y) (y : Y) : f (f.symm y) = y := by
  rw [← coe_toPLHomeomorph_symm, ← coe_toPLHomeomorph,
    OrderedTriangulation.PLHomeomorph.apply_symm_apply]

@[simp]
theorem refl_symm (X : PLCell.{u}) : (Iso.refl X).symm = Iso.refl X :=
  ext fun x => by
    rw [coe_refl, id]
    simpa only [coe_refl, id] using (Iso.refl X).symm_apply_apply x

theorem trans_assoc (f : Iso X Y) (g : Iso Y Z) (h : Iso Z W) :
    (f.trans g).trans h = f.trans (g.trans h) :=
  ext fun x => by simp only [trans_apply]

@[simp]
theorem symm_symm (f : Iso X Y) : f.symm.symm = f :=
  ext fun x =>
    calc f.symm.symm x = f.symm.symm (f.symm (f x)) := by rw [f.symm_apply_apply]
      _ = f x := f.symm.symm_apply_apply (f x)

@[simp]
theorem refl_trans (f : Iso X Y) : (Iso.refl X).trans f = f :=
  ext fun x => by rw [trans_apply, coe_refl, id]

@[simp]
theorem trans_refl (f : Iso X Y) : f.trans (Iso.refl Y) = f :=
  ext fun x => by rw [trans_apply, coe_refl, id]

@[simp]
theorem self_trans_symm (f : Iso X Y) : f.trans f.symm = Iso.refl X :=
  ext fun x => by rw [trans_apply, symm_apply_apply, coe_refl, id]

@[simp]
theorem symm_trans_self (f : Iso X Y) : f.symm.trans f = Iso.refl Y :=
  ext fun y => by rw [trans_apply, apply_symm_apply, coe_refl, id]

end Iso

/-! ### The face of the greatest stratum and faces of faces -/

section FaceIso

/-- The face of a cell `X` at its greatest stratum is isomorphic to `X`: the map of points is the
inclusion of the closed stratum of `⊤`, which is all of `X`, and the map of indices is the order
isomorphism `Set.Iic ⊤ ≃o X.Idx` (`OrderIso.IicTop`). -/
def faceTopIso (X : PLCell.{u}) : Iso (X.face ⊤) X where
  toPLHomeomorph :=
    { toHomeomorph := (Homeomorph.setCongr (by rw [Iic_top, preimage_univ])).trans
        (Homeomorph.Set.univ X)
      isPLMap := isPLMap_face_val }
  idxIso := OrderIso.IicTop
  stratum_apply' _ := (rfl)

/-- The isomorphism from the face of `X` at `⊤` to `X` maps a point to itself. -/
@[simp]
theorem coe_faceTopIso (X : PLCell.{u}) : ⇑X.faceTopIso = Subtype.val :=
  (rfl)

/-- The inverse of the isomorphism from the face of `X` at `⊤` to `X` maps a point to
itself. -/
@[simp]
theorem faceTopIso_symm_apply_coe (X : PLCell.{u}) (x : X) : (X.faceTopIso.symm x).val = x :=
  (congrFun X.coe_faceTopIso _).symm.trans (X.faceTopIso.apply_symm_apply x)

/-- The isomorphism from the face of `X` at `⊤` to `X` maps the stratum of index `t` to that
of index `t`. -/
@[simp]
theorem faceTopIso_idxIso_apply (X : PLCell.{u}) (t : (X.face ⊤).Idx) :
    X.faceTopIso.idxIso t = t.val :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `X.faceTopIso` maps an index to
itself. -/
@[simp]
theorem faceTopIso_idxIso_symm_apply_coe (X : PLCell.{u}) (t : X.Idx) :
    (X.faceTopIso.idxIso.symm t).val = t :=
  (rfl)

/-- The vertices of a face of a face of `X` are vertices of the face of `X` at the same
stratum. -/
private def faceFaceVertex (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (v : ((X.face s).face t).triangulation.ι) : (X.face t.val).triangulation.ι :=
  ⟨v.val.val, by
    have hv := (mem_face_subcomplex_iff t {v.val}).mp v.property
    rwa [Finset.map_singleton, faceVertexEmb_apply] at hv⟩

/-- The face at `t` of the face of `X` at `s` is isomorphic to the face of `X` at `t`: the map of
points forgets that a point lies in the closed stratum of `s`, and the map of indices identifies
the indices below `t` in `Set.Iic s` with those below `t` in `X.Idx`. -/
def faceFaceIso (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx) :
    Iso ((X.face s).face t) (X.face t.val) where
  toPLHomeomorph :=
    { toHomeomorph :=
        { toFun x := ⟨x.val.val, face_stratum_le_iff.mp x.property⟩
          invFun y := ⟨⟨y.val, y.property.trans t.property⟩, face_stratum_le_iff.mpr y.property⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      isPLMap := by
        refine OrderedTriangulation.isPLMap_of_mapDomain (X.faceFaceVertex s t) fun y => ?_
        apply Finsupp.mapDomain_injective (X.faceVertexEmb t.val).injective
        -- Both sides are the coordinates of the point in `X`, read through the two faces.
        have h₁ := face_e_symm_val (X := X) (s := s) (((X.face s).face t).triangulation.e y).val
        have h₂ := symm_face_e_val (X := X.face s) (s := t) y
        refine (face_e_symm_val _).trans <| h₁.symm.trans <| (congrArg _ h₂).trans ?_
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
        -- Both composites of vertex maps send a vertex to itself as a vertex of `X`.
        rfl }
  idxIso :=
    { toFun u := ⟨u.val.val, u.property⟩
      invFun u := ⟨⟨u.val, u.property.trans t.property⟩, u.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  stratum_apply' _ := (rfl)

/-- The isomorphism from a face of a face of `X` to a face of `X` maps a point to itself. -/
@[simp]
theorem faceFaceIso_apply_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (x : (X.face s).face t) : (X.faceFaceIso s t x).val = x.val.val :=
  (rfl)

/-- The inverse of the isomorphism from a face of a face of `X` to a face of `X` maps a point
to itself. -/
@[simp]
theorem faceFaceIso_symm_apply_coe_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (y : X.face t.val) : ((X.faceFaceIso s t).symm y).val.val = y.val :=
  (X.faceFaceIso_apply_coe s t _).symm.trans
    (congrArg Subtype.val ((X.faceFaceIso s t).apply_symm_apply y))

/-- The isomorphism from a face of a face of `X` to a face of `X` maps the stratum of index
`u` to that of index `u`. -/
@[simp]
theorem faceFaceIso_idxIso_apply_coe (X : PLCell.{u}) (s : X.Idx) (t : (X.face s).Idx)
    (u : ((X.face s).face t).Idx) : ((X.faceFaceIso s t).idxIso u).val = u.val.val :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `X.faceFaceIso s t` maps an index to
itself. -/
@[simp]
theorem faceFaceIso_idxIso_symm_apply_coe_coe (X : PLCell.{u}) (s : X.Idx)
    (t : (X.face s).Idx) (u : (X.face t.val).Idx) :
    ((X.faceFaceIso s t).idxIso.symm u).val.val = u.val :=
  (rfl)

end FaceIso

/-! ### The standard simplex -/

open PreAbstractSimplicialComplex in
/-- The **standard `n`-simplex** as a cell: Mathlib's standard simplex
`Convexity.StdSimplex ℝ (Fin (n + 1))`, triangulated by the full complex on `Fin (n + 1)`
(`OrderedTriangulation.simplex n`) and stratified by its faces. The strata are indexed by the
nonempty subsets `V` of `Fin (n + 1)`, ordered by inclusion; the stratum of a point is the support
of its weights, so that the closed stratum of `V` is the face spanned by `V`, triangulated by
`simplex V`, of dimension `V.card - 1`. -/
@[expose]
def simplex (n : ℕ) : PLCell.{0} where
  carrier := Convexity.StdSimplex ℝ (Fin (n + 1))
  triangulation := OrderedTriangulation.simplex n
  Idx := {V : Finset (Fin (n + 1)) // V.Nonempty}
  orderTop := Subtype.orderTop Finset.univ_nonempty
  stratum x := ⟨x.weights.support, x.support_weights_nonempty⟩
  subcomplex V := PreAbstractSimplicialComplex.simplex V.val
  subcomplex_le _ _ hσ := TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (mem_simplex.mp hσ).1
  stratum_le_iff x V := by
    rw [OrderedTriangulation.coe_simplex_e_symm_apply]
    exact Subtype.mk_le_mk.trans ((and_iff_right x.support_weights_nonempty).symm.trans
      mem_simplex.symm)
  closure_preimage_singleton V := by
    have h : ∀ x : Convexity.StdSimplex ℝ (Fin (n + 1)),
        (⟨x.weights.support, x.support_weights_nonempty⟩ : {V : Finset (Fin (n + 1)) //
          V.Nonempty}) = V ↔ x.weights.support = V.val := fun _ => Subtype.ext_iff
    simp only [preimage, mem_singleton_iff, mem_Iic, h]
    -- The order of `Finset` is inclusion by definition.
    exact Convexity.StdSimplex.closure_setOfPred_support_eq V.val
  dim V := V.val.card - 1
  isPseudomanifold V := isPseudomanifold_simplex (Nat.sub_add_cancel V.property.card_pos).symm
  mem_pseudomanifoldBoundary_iff V σ := by
    have hV : V.val.card = V.val.card - 1 + 1 := (Nat.sub_add_cancel V.property.card_pos).symm
    -- `rw` cannot rewrite with `pseudomanifoldBoundary_simplex` here: the vertex type of
    -- `OrderedTriangulation.simplex n` is `Fin (n + 1)` only by definition.
    refine (iff_of_eq (congrArg (σ ∈ ·) (pseudomanifoldBoundary_simplex hV))).trans
      (mem_simplexBoundary.trans
        ⟨fun ⟨hσ, hσV⟩ => ⟨⟨σ, hσ⟩, hσV, mem_simplex.mpr ⟨hσ, subset_rfl⟩⟩,
        fun ⟨_, hWV, hσW⟩ => ⟨(mem_simplex.mp hσW).1,
          (mem_simplex.mp hσW).2.trans_ssubset (Subtype.coe_lt_coe.mpr hWV)⟩⟩)

/-- The standard simplex is triangulated by `OrderedTriangulation.simplex n`. As a `dsimp` lemma,
together with `OrderedTriangulation.simplex_ι`, it puts the vertex type of `simplex n` in the form
`Fin (n + 1)`, so that `simp` closes `simplex_subcomplex` without unfolding `simplex`. -/
@[simp]
theorem simplex_triangulation (n : ℕ) :
    (simplex n).triangulation = OrderedTriangulation.simplex n :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- The top stratum of the standard simplex is indexed by the set of all vertices. -/
@[simp]
theorem coe_top_simplex {n : ℕ} :
    (Subtype.val (⊤ : (simplex n).Idx) : Finset (Fin (n + 1))) = Finset.univ :=
  (rfl)

/-- The closed stratum of `V` in the standard simplex is triangulated by the full simplex on
`V`. -/
@[simp]
theorem simplex_subcomplex {n : ℕ} (V : (simplex n).Idx) :
    (simplex n).subcomplex V = PreAbstractSimplicialComplex.simplex V.val :=
  (rfl)

/-- The stratum of `V` in the standard simplex has dimension `V.card - 1`. -/
@[simp]
theorem simplex_dim {n : ℕ} (V : (simplex n).Idx) : (simplex n).dim V = V.val.card - 1 :=
  (rfl)

/-- `simplex_subcomplex` for a face given by the anonymous constructor `⟨V, hV⟩`, whose type
`{V // V.Nonempty}` is `(simplex n).Idx` only after unfolding `simplex`. -/
@[simp]
theorem simplex_subcomplex_mk {n : ℕ} {V : Finset (Fin (n + 1))} (hV : V.Nonempty) :
    (simplex n).subcomplex (⟨V, hV⟩ : (simplex n).Idx) = PreAbstractSimplicialComplex.simplex V :=
  simplex_subcomplex _

/-- `simplex_dim` for a face given by the anonymous constructor `⟨V, hV⟩`, whose type
`{V // V.Nonempty}` is `(simplex n).Idx` only after unfolding `simplex`. -/
@[simp]
theorem simplex_dim_mk {n : ℕ} {V : Finset (Fin (n + 1))} (hV : V.Nonempty) :
    (simplex n).dim (⟨V, hV⟩ : (simplex n).Idx) = V.card - 1 :=
  simplex_dim _

/-- A set `σ : Finset (Fin (n + 1))` of vertices of the standard simplex is a face of the closed
stratum of `V` exactly when it is a nonempty subset of `V`. For `σ` on the vertex type
`(simplex n).triangulation.ι`, as the general `PLCell` API gives it, see
`simplex_mem_subcomplex_iff'`.

This is a pre-simp lemma (`simp↓`), so that `simp` applies it before `simplex_subcomplex`
rewrites the subcomplex. After that rewrite the complex is `PreAbstractSimplicialComplex.simplex`
on `Fin (n + 1)`, but its membership instance is on the vertex type of `simplex n`, which is
`Fin (n + 1)` only after unfolding `simplex`; then `PreAbstractSimplicialComplex.mem_simplex`
does not apply. -/
@[simp↓]
theorem simplex_mem_subcomplex_iff {n : ℕ} {V : (simplex n).Idx} {σ : Finset (Fin (n + 1))} :
    σ ∈ (simplex n).subcomplex V ↔ σ.Nonempty ∧ σ ⊆ V.val :=
  -- `(simplex n).subcomplex V` is `PreAbstractSimplicialComplex.simplex V.val` by definition
  -- (`simplex_subcomplex`), on the vertex type of `simplex n`, which is `Fin (n + 1)`.
  PreAbstractSimplicialComplex.mem_simplex

/-- `simplex_mem_subcomplex_iff` for a face given by the anonymous constructor `⟨V, hV⟩`, whose
type `{V // V.Nonempty}` is `(simplex n).Idx` only after unfolding `simplex`, and
`σ : Finset (Fin (n + 1))`. It is a pre-simp lemma (`simp↓`) for the same reason. -/
@[simp↓]
theorem simplex_mem_subcomplex_mk_iff {n : ℕ} {V σ : Finset (Fin (n + 1))} (hV : V.Nonempty) :
    σ ∈ (simplex n).subcomplex (⟨V, hV⟩ : (simplex n).Idx) ↔ σ.Nonempty ∧ σ ⊆ V :=
  simplex_mem_subcomplex_iff

/-- `simplex_mem_subcomplex_iff` for `σ` on the vertex type `(simplex n).triangulation.ι` of the
standard simplex, the type that the general `PLCell` API gives. That type is `Fin (n + 1)` only
after unfolding `simplex`, so `simplex_mem_subcomplex_iff` does not match it. It is a pre-simp
lemma (`simp↓`) for the same reason. -/
@[simp↓]
theorem simplex_mem_subcomplex_iff' {n : ℕ} {V : (simplex n).Idx}
    {σ : Finset (simplex n).triangulation.ι} :
    σ ∈ (simplex n).subcomplex V ↔ σ.Nonempty ∧ σ ⊆ V.val :=
  PreAbstractSimplicialComplex.mem_simplex

/-- `simplex_mem_subcomplex_iff'` for a face given by the anonymous constructor `⟨V, hV⟩`, with
`σ` on the vertex type `(simplex n).triangulation.ι`. It is a pre-simp lemma (`simp↓`) for the
same reason. -/
@[simp↓]
theorem simplex_mem_subcomplex_mk_iff' {n : ℕ} {V : Finset (Fin (n + 1))} (hV : V.Nonempty)
    {σ : Finset (simplex n).triangulation.ι} :
    σ ∈ (simplex n).subcomplex (⟨V, hV⟩ : (simplex n).Idx) ↔ σ.Nonempty ∧ σ ⊆ V :=
  simplex_mem_subcomplex_iff'

/-- The top stratum of the standard `n`-simplex has dimension `n`. -/
theorem simplex_dim_top {n : ℕ} : (simplex n).dim ⊤ = n := by
  rw [simplex_dim, coe_top_simplex, Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- The stratum of a point of the standard simplex is the support of its weights. -/
theorem simplex_stratum {n : ℕ} (x : simplex n) :
    (simplex n).stratum x =
      ⟨(Convexity.StdSimplex.weights x).support,
        Convexity.StdSimplex.support_weights_nonempty x⟩ :=
  (rfl)

/-- A point of the standard simplex lies in the closed stratum of `V` exactly when its weights
are supported in `V`. -/
@[simp]
theorem simplex_stratum_le_iff {n : ℕ} {x : simplex n} {V : (simplex n).Idx} :
    (simplex n).stratum x ≤ V ↔ (Convexity.StdSimplex.weights x).support ⊆ V.val :=
  (simplex_stratum x).symm ▸ Subtype.mk_le_mk

/-- A point of the standard simplex lies in the open stratum of `V` exactly when the support of
its weights is `V`. -/
@[simp]
theorem simplex_stratum_eq_iff {n : ℕ} {x : simplex n} {V : (simplex n).Idx} :
    (simplex n).stratum x = V ↔ (Convexity.StdSimplex.weights x).support = V.val :=
  (simplex_stratum x).symm ▸ Subtype.ext_iff

/-- `simplex_stratum_le_iff` for a face given by the anonymous constructor `⟨V, hV⟩`, whose type
`{V // V.Nonempty}` is `(simplex n).Idx` only after unfolding `simplex`. -/
@[simp]
theorem simplex_stratum_le_mk_iff {n : ℕ} {x : simplex n} {V : Finset (Fin (n + 1))}
    {hV : V.Nonempty} :
    (simplex n).stratum x ≤ (⟨V, hV⟩ : (simplex n).Idx) ↔
      (Convexity.StdSimplex.weights x).support ⊆ V :=
  simplex_stratum_le_iff

/-- `simplex_stratum_eq_iff` for a face given by the anonymous constructor `⟨V, hV⟩`, whose type
`{V // V.Nonempty}` is `(simplex n).Idx` only after unfolding `simplex`. -/
@[simp]
theorem simplex_stratum_eq_mk_iff {n : ℕ} {x : simplex n} {V : Finset (Fin (n + 1))}
    {hV : V.Nonempty} :
    (simplex n).stratum x = (⟨V, hV⟩ : (simplex n).Idx) ↔
      (Convexity.StdSimplex.weights x).support = V :=
  simplex_stratum_eq_iff

/-! ### The model circle -/

open AbstractSimplicialComplex in
/-- The **model circle**: `AddCircle 1`, triangulated by the boundary of the standard
`2`-simplex (`OrderedTriangulation.addCircle`), with a single stratum of dimension `1`. -/
@[expose]
def circle : PLCell.{0} where
  carrier := AddCircle (1 : ℝ)
  triangulation := OrderedTriangulation.addCircle
  Idx := Unit
  stratum _ := ()
  subcomplex _ := OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex
  subcomplex_le _ := le_rfl
  stratum_le_iff x _ := iff_of_true le_rfl (support_mem _ _)
  closure_preimage_singleton _ := by simp
  dim _ := 1
  -- The complex of `OrderedTriangulation.addCircle` is `standardSuccSimplexBoundary 1` by
  -- definition, on the vertex type `Fin (1 + 2)`; the statements below are about the latter.
  isPseudomanifold _ := isPseudomanifold_standardSuccSimplexBoundary_one
  mem_pseudomanifoldBoundary_iff _ σ := by
    have h : OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary
        1 = ⊥ :=
      pseudomanifoldBoundary_standardSuccSimplexBoundary_one
    simp [h, PreAbstractSimplicialComplex.notMem_bot]

/-- The model circle has a single stratum. With this instance, `simp` proves
`circle.stratum x ≤ s` for every `s : circle.Idx`. -/
instance : Unique circle.Idx :=
  inferInstanceAs (Unique Unit)

/-- The model circle is triangulated by `OrderedTriangulation.addCircle`. As a `dsimp` lemma, it
puts the vertex type of `circle` in the form `OrderedTriangulation.addCircle.ι`, so that `simp`
closes `circle_subcomplex` without unfolding `circle`. -/
@[simp]
theorem circle_triangulation : circle.triangulation = OrderedTriangulation.addCircle :=
  -- A bare `rfl`, not `(rfl)`: only then is this a `dsimp` lemma.
  rfl

/-- Every point of the model circle lies in its single stratum, the top one. -/
@[simp]
theorem circle_stratum (x : circle) : circle.stratum x = ⊤ :=
  (rfl)

/-- The closed stratum of the model circle is triangulated by the whole boundary of the standard
`2`-simplex. -/
@[simp]
theorem circle_subcomplex (s : circle.Idx) :
    circle.subcomplex s = OrderedTriangulation.addCircle.K.toPreAbstractSimplicialComplex :=
  (rfl)

/-- The stratum of the model circle has dimension `1`. -/
@[simp]
theorem circle_dim (s : circle.Idx) : circle.dim s = 1 :=
  (rfl)


/-! ### Products of cells -/

section Prod

variable (X Y : PLCell.{u})

/-- A point `y` of the realization of the staircase product of the complexes of `X` and `Y` has
its barycentric coordinates supported on a face of the staircase product of the subcomplexes of
`s.1` in `X` and of `s.2` in `Y` exactly when the point of `X × Y` that it gives has its first
coordinate in the closed stratum of `s.1` and its second in that of `s.2`. -/
theorem prod_map_stratum_le_iff_support_mem
    (y : AbstractSimplicialComplex.Realization
      (X.triangulation.K.orderedProdLex Y.triangulation.K)) (s : X.Idx × Y.Idx) :
    Prod.map X.stratum Y.stratum ((X.triangulation.prod Y.triangulation).e y) ≤ s ↔
      y.val.support ∈ (X.subcomplex s.1).orderedProdLex (Y.subcomplex s.2) := by
  have hy : y.val.support ∈
      X.triangulation.K.toPreAbstractSimplicialComplex.orderedProdLex
        Y.triangulation.K.toPreAbstractSimplicialComplex := by
    rw [← AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex]
    exact AbstractSimplicialComplex.support_mem _ y
  have hnn := AbstractSimplicialComplex.Realization.nonneg _ y
  -- The marginals are pushed forward along maps on the vertex type of the product
  -- triangulation, which is `X.triangulation.ι ×ₗ Y.triangulation.ι` only after unfolding
  -- `OrderedTriangulation.prod`; so the supports are computed by `exact`, not by `rw`.
  have h1 : (X.triangulation.e.symm ((X.triangulation.prod Y.triangulation).e y).1).val.support =
      (y.val.support.image ofLex).image Prod.fst := by
    rw [OrderedTriangulation.symm_prod_e_fst_val X.triangulation Y.triangulation y,
      Finset.image_image]
    exact Finsupp.support_mapDomain_of_nonneg hnn _
  have h2 : (Y.triangulation.e.symm ((X.triangulation.prod Y.triangulation).e y).2).val.support =
      (y.val.support.image ofLex).image Prod.snd := by
    rw [OrderedTriangulation.symm_prod_e_snd_val X.triangulation Y.triangulation y,
      Finset.image_image]
    exact Finsupp.support_mapDomain_of_nonneg hnn _
  rw [PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hy, Prod.le_def,
    Prod.map_fst, Prod.map_snd, X.stratum_le_iff, Y.stratum_le_iff, h1, h2]

/-- The boundary subcomplex of the staircase product of the subcomplexes of the strata `s` of `X`
and `t` of `Y` is the union of the staircase products of the subcomplexes of the pairs of strata
below `(s, t)`. -/
theorem mem_pseudomanifoldBoundary_orderedProdLex_subcomplex_iff (s : X.Idx) (t : Y.Idx)
    (σ : Finset (X.triangulation.ι ×ₗ Y.triangulation.ι)) :
    σ ∈ ((X.subcomplex s).orderedProdLex (Y.subcomplex t)).pseudomanifoldBoundary
        (X.dim s + Y.dim t) ↔
      ∃ u < (s, t), σ ∈ (X.subcomplex u.1).orderedProdLex (Y.subcomplex u.2) := by
  rw [PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff
    (X.isPseudomanifold s).isPure (Y.isPseudomanifold t).isPure,
    X.mem_pseudomanifoldBoundary_iff, Y.mem_pseudomanifoldBoundary_iff]
  constructor
  · rintro ⟨hσ, ⟨u, hu, hσu⟩ | ⟨v, hv, hσv⟩⟩
    · have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ
      exact ⟨(u, t), Prod.mk_lt_mk_iff_left.mpr hu,
        (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr ⟨hσu, h.2⟩⟩
    · have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mp hσ
      exact ⟨(s, v), Prod.mk_lt_mk_iff_right.mpr hv,
        (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ).mpr ⟨h.1, hσv⟩⟩
  · rintro ⟨⟨u, v⟩, huv, hσ⟩
    have hσ' := PreAbstractSimplicialComplex.orderedProdLex_mono
      (X.subcomplex_mono huv.le.1) (Y.subcomplex_mono huv.le.2) hσ
    have h := (PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hσ').mp hσ
    refine ⟨hσ', ?_⟩
    rcases Prod.lt_iff.mp huv with ⟨hu, -⟩ | ⟨-, hv⟩
    · exact Or.inl ⟨u, hu, h.1⟩
    · exact Or.inr ⟨v, hv, h.2⟩

/-- The **product** of cells `X` and `Y`: the space `X × Y`, triangulated by the product of the
triangulations (`OrderedTriangulation.prod`) and stratified by `X.Idx × Y.Idx` with the product
order, the stratum of `(x, y)` being `(X.stratum x, Y.stratum y)`. The subcomplex of `(s, t)` is
the staircase product of the subcomplexes of `s` in `X` and of `t` in `Y`, of dimension
`X.dim s + Y.dim t`; its pseudomanifold conditions are those of staircase products
(`PreAbstractSimplicialComplex.IsPseudomanifold.orderedProdLex`,
`PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_orderedProdLex_iff`). The body is
exposed so that the underlying space and the index poset are the products by definition. -/
@[expose]
protected def prod : PLCell.{u} where
  carrier := X × Y
  triangulation := X.triangulation.prod Y.triangulation
  Idx := X.Idx × Y.Idx
  stratum := Prod.map X.stratum Y.stratum
  subcomplex s := (X.subcomplex s.1).orderedProdLex (Y.subcomplex s.2)
  subcomplex_le s := by
    rw [OrderedTriangulation.prod_K,
      AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex]
    exact PreAbstractSimplicialComplex.orderedProdLex_mono (X.subcomplex_le s.1)
      (Y.subcomplex_le s.2)
  stratum_le_iff p s := by
    have h := X.prod_map_stratum_le_iff_support_mem Y
      ((X.triangulation.prod Y.triangulation).e.symm p) s
    rwa [Homeomorph.apply_symm_apply] at h
  closure_preimage_singleton := fun ⟨s, t⟩ => by
    rw [← singleton_prod_singleton, preimage_prod_map_prod, closure_prod_eq,
      X.closure_preimage_singleton, Y.closure_preimage_singleton, Iic_prod_eq,
      preimage_prod_map_prod]
  dim s := X.dim s.1 + Y.dim s.2
  isPseudomanifold s := (X.isPseudomanifold s.1).orderedProdLex (Y.isPseudomanifold s.2)
  mem_pseudomanifoldBoundary_iff s σ :=
    mem_pseudomanifoldBoundary_orderedProdLex_subcomplex_iff X Y s.1 s.2 σ

variable {X Y}

/-- The triangulation of the product of cells is the product of their triangulations. -/
theorem prod_triangulation :
    (X.prod Y).triangulation = X.triangulation.prod Y.triangulation :=
  (rfl)

/-- The stratum map of the product of cells is the product of the stratum maps of the
factors. -/
theorem prod_stratum_eq :
    (X.prod Y).stratum = (Prod.map X.stratum Y.stratum : X.prod Y → (X.prod Y).Idx) :=
  (rfl)

/-- The stratification of the product of cells is the product of the stratifications of the
factors (`TauCeti.IsStratification.prodMap`). -/
theorem isStratification_prod :
    (X.prod Y).isStratification = X.isStratification.prodMap Y.isStratification :=
  (rfl)

/-- The stratum of a point of the product of cells is the pair of the strata of its
coordinates. -/
theorem prod_stratum (p : X.prod Y) :
    (X.prod Y).stratum p = ((X.stratum p.1, Y.stratum p.2) : X.Idx × Y.Idx) :=
  (rfl)

/-- A point of the product of cells lies in the closed stratum of `s` exactly when its first
coordinate lies in the closed stratum of `s.1` and its second in that of `s.2`. -/
@[simp]
theorem prod_stratum_le_iff {p : X.prod Y} {s : (X.prod Y).Idx} :
    (X.prod Y).stratum p ≤ s ↔
      X.stratum p.1 ≤ (s : X.Idx × Y.Idx).1 ∧ Y.stratum p.2 ≤ (s : X.Idx × Y.Idx).2 :=
  Iff.rfl

/-- The first coordinate of the stratum of a point of the product of cells is the stratum of the
point's first coordinate. -/
@[simp]
theorem fst_prod_stratum (p : X.prod Y) :
    ((X.prod Y).stratum p : X.Idx × Y.Idx).1 = X.stratum p.1 :=
  (rfl)

/-- The second coordinate of the stratum of a point of the product of cells is the stratum of the
point's second coordinate. -/
@[simp]
theorem snd_prod_stratum (p : X.prod Y) :
    ((X.prod Y).stratum p : X.Idx × Y.Idx).2 = Y.stratum p.2 :=
  (rfl)

/-- `prod_stratum_le_iff` for a stratum given as a pair `(s, t)`, whose type `X.Idx × Y.Idx` is
`(X.prod Y).Idx` only after unfolding `PLCell.prod`. -/
@[simp]
theorem prod_stratum_le_mk_iff {p : X.prod Y} {s : X.Idx} {t : Y.Idx} :
    (X.prod Y).stratum p ≤ ((s, t) : (X.prod Y).Idx) ↔ X.stratum p.1 ≤ s ∧ Y.stratum p.2 ≤ t :=
  Iff.rfl

/-- A point of the product of cells lies in the open stratum of `s` exactly when its first
coordinate lies in the open stratum of `s.1` and its second in that of `s.2`. -/
@[simp]
theorem prod_stratum_eq_iff {p : X.prod Y} {s : (X.prod Y).Idx} :
    (X.prod Y).stratum p = s ↔
      X.stratum p.1 = (s : X.Idx × Y.Idx).1 ∧ Y.stratum p.2 = (s : X.Idx × Y.Idx).2 :=
  Prod.ext_iff

/-- `prod_stratum_eq_iff` for a stratum given as a pair `(s, t)`, whose type `X.Idx × Y.Idx` is
`(X.prod Y).Idx` only after unfolding `PLCell.prod`. -/
@[simp]
theorem prod_stratum_eq_mk_iff {p : X.prod Y} {s : X.Idx} {t : Y.Idx} :
    (X.prod Y).stratum p = ((s, t) : (X.prod Y).Idx) ↔ X.stratum p.1 = s ∧ Y.stratum p.2 = t :=
  Prod.ext_iff

/-- The greatest stratum of the product of cells is the pair of the greatest strata. -/
theorem prod_top : (⊤ : (X.prod Y).Idx) = ((⊤, ⊤) : X.Idx × Y.Idx) :=
  (rfl)

/-- The greatest stratum of the product of cells lies over the greatest stratum of the first
factor. -/
@[simp]
theorem fst_top_prod : ((⊤ : (X.prod Y).Idx) : X.Idx × Y.Idx).1 = ⊤ :=
  (rfl)

/-- The greatest stratum of the product of cells lies over the greatest stratum of the second
factor. -/
@[simp]
theorem snd_top_prod : ((⊤ : (X.prod Y).Idx) : X.Idx × Y.Idx).2 = ⊤ :=
  (rfl)

/-- The subcomplex of the stratum `s` of the product of cells is the staircase product of the
subcomplexes of `s.1` in `X` and of `s.2` in `Y`. -/
theorem prod_subcomplex (s : (X.prod Y).Idx) :
    (X.prod Y).subcomplex s =
      (X.subcomplex (s : X.Idx × Y.Idx).1).orderedProdLex (Y.subcomplex (s : X.Idx × Y.Idx).2) :=
  (rfl)

/-- The stratum `s` of the product of cells has dimension `X.dim s.1 + Y.dim s.2`. -/
@[simp]
theorem prod_dim (s : (X.prod Y).Idx) :
    (X.prod Y).dim s = X.dim (s : X.Idx × Y.Idx).1 + Y.dim (s : X.Idx × Y.Idx).2 :=
  (rfl)

/-- `prod_subcomplex` for a stratum given as a pair `(s, t)`, whose type `X.Idx × Y.Idx` is
`(X.prod Y).Idx` only after unfolding `PLCell.prod`. -/
@[simp]
theorem prod_subcomplex_mk (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).subcomplex ((s, t) : (X.prod Y).Idx) =
      (X.subcomplex s).orderedProdLex (Y.subcomplex t) :=
  (rfl)

/-- `prod_dim` for a stratum given as a pair `(s, t)`, whose type `X.Idx × Y.Idx` is
`(X.prod Y).Idx` only after unfolding `PLCell.prod`. -/
@[simp]
theorem prod_dim_mk (s : X.Idx) (t : Y.Idx) :
    (X.prod Y).dim ((s, t) : (X.prod Y).Idx) = X.dim s + Y.dim t :=
  (rfl)

/-- The first projection from the product of cells is piecewise linear. -/
theorem isPLMap_prod_fst :
    (X.prod Y).triangulation.IsPLMap X.triangulation (Prod.fst : X.prod Y → X) :=
  -- `(X.prod Y).triangulation` is `X.triangulation.prod Y.triangulation` by definition
  -- (`prod_triangulation`), on the carrier `X × Y`, which a rewrite cannot reach.
  OrderedTriangulation.isPLMap_fst _ _

/-- The second projection from the product of cells is piecewise linear. -/
theorem isPLMap_prod_snd :
    (X.prod Y).triangulation.IsPLMap Y.triangulation (Prod.snd : X.prod Y → Y) :=
  -- As for `isPLMap_prod_fst`, the product triangulation is reached by definition.
  OrderedTriangulation.isPLMap_snd _ _

/-- The barycentric coordinates of the first coordinate of a point `p` of the product of cells
are the first marginal of the barycentric coordinates of `p`. -/
theorem prod_e_symm_fst_val (p : X.prod Y) :
    (X.triangulation.e.symm p.1).val =
      Finsupp.mapDomain (fun q => (ofLex q).1) ((X.prod Y).triangulation.e.symm p).val :=
  (congrArg (fun q : X.prod Y => (X.triangulation.e.symm q.1).val)
    ((X.prod Y).triangulation.e.apply_symm_apply p)).symm.trans
    (OrderedTriangulation.symm_prod_e_fst_val X.triangulation Y.triangulation _)

/-- The barycentric coordinates of the second coordinate of a point `p` of the product of cells
are the second marginal of the barycentric coordinates of `p`. -/
theorem prod_e_symm_snd_val (p : X.prod Y) :
    (Y.triangulation.e.symm p.2).val =
      Finsupp.mapDomain (fun q => (ofLex q).2) ((X.prod Y).triangulation.e.symm p).val :=
  (congrArg (fun q : X.prod Y => (Y.triangulation.e.symm q.2).val)
    ((X.prod Y).triangulation.e.apply_symm_apply p)).symm.trans
    (OrderedTriangulation.symm_prod_e_snd_val X.triangulation Y.triangulation _)

end Prod

/-! ### The symmetry and the associator of products of cells -/

section ProdIso

variable (Y Z : PLCell.{u})

/-- The **symmetry** of products of cells: `X × Y ≃ Y × X`, `(x, y) ↦ (y, x)`, as an isomorphism
of cells. It is the symmetry of products of triangulations (`OrderedTriangulation.prodComm`) on
the points, and the swap `OrderIso.prodComm` on the indices of the strata. -/
def prodComm : Iso (X.prod Y) (Y.prod X) where
  toPLHomeomorph := OrderedTriangulation.prodComm X.triangulation Y.triangulation
  idxIso := (OrderIso.prodComm : X.Idx × Y.Idx ≃o Y.Idx × X.Idx)
  -- The triangulations of the products of cells are the products of the triangulations only
  -- after unfolding `PLCell.prod` (`prod_triangulation`), so `OrderedTriangulation.coe_prodComm`
  -- cannot be rewritten with and is applied through `congrArg`; both sides are then the swapped
  -- pair of the strata of the coordinates (`prod_stratum`).
  stratum_apply' p := (congrArg (Y.prod X).stratum
    (congrFun (OrderedTriangulation.coe_prodComm X.triangulation Y.triangulation) p)).trans (rfl)

/-- The **associator** of products of cells: `(X × Y) × Z ≃ X × (Y × Z)`, as an isomorphism of
cells. It is the associator of products of triangulations (`OrderedTriangulation.prodAssoc`) on
the points, and `OrderIso.prodAssoc` on the indices of the strata. -/
def prodAssoc : Iso ((X.prod Y).prod Z) (X.prod (Y.prod Z)) where
  toPLHomeomorph := OrderedTriangulation.prodAssoc X.triangulation Y.triangulation Z.triangulation
  idxIso := OrderIso.prodAssoc X.Idx Y.Idx Z.Idx
  -- As for `prodComm`, `OrderedTriangulation.coe_prodAssoc` is applied through `congrArg`.
  stratum_apply' p := (congrArg (X.prod (Y.prod Z)).stratum
    (congrFun (OrderedTriangulation.coe_prodAssoc X.triangulation Y.triangulation
      Z.triangulation) p)).trans (rfl)

@[simp]
theorem prodComm_toPLHomeomorph :
    (prodComm X Y).toPLHomeomorph =
      OrderedTriangulation.prodComm X.triangulation Y.triangulation :=
  (rfl)

theorem prodComm_idxIso :
    (prodComm X Y).idxIso = (OrderIso.prodComm : X.Idx × Y.Idx ≃o Y.Idx × X.Idx) :=
  (rfl)

-- In the lemmas below, the triangulations of the products of cells are the products of the
-- triangulations only after unfolding `PLCell.prod` (`prod_triangulation`), so the lemmas of
-- `OrderedTriangulation.prodComm` and `OrderedTriangulation.prodAssoc` cannot be rewritten with
-- and are applied as terms.
--
-- `coe_prodComm`, `coe_prodAssoc`, `coe_prodAssoc_symm`, `prodComm_idxIso` and
-- `prodAssoc_idxIso` are not `@[simp]`: their right sides are maps of `X × Y` and of
-- `X.Idx × Y.Idx` taken at the types of `X.prod Y`, which are products only after unfolding
-- `PLCell.prod`, so Mathlib's simp lemmas on products do not apply after rewriting with them, and
-- rewriting the coercion first would keep `Iso.symm_apply_apply` from applying. The `@[simp]`
-- lemmas at the end of this section give the coordinates of the images instead.

theorem coe_prodComm : ⇑(prodComm X Y) = (Prod.swap : X × Y → Y × X) :=
  (Iso.coe_toPLHomeomorph _).symm.trans (OrderedTriangulation.coe_prodComm _ _)

/-- The inverse of the symmetry `prodComm X Y` is the symmetry `prodComm Y X`. -/
@[simp]
theorem prodComm_symm : (prodComm X Y).symm = prodComm Y X :=
  Iso.toPLHomeomorph_injective <|
    (Iso.symm_toPLHomeomorph _).trans (OrderedTriangulation.prodComm_symm _ _)

@[simp]
theorem prodAssoc_toPLHomeomorph :
    (prodAssoc X Y Z).toPLHomeomorph =
      OrderedTriangulation.prodAssoc X.triangulation Y.triangulation Z.triangulation :=
  (rfl)

theorem prodAssoc_idxIso : (prodAssoc X Y Z).idxIso = OrderIso.prodAssoc X.Idx Y.Idx Z.Idx :=
  (rfl)

theorem coe_prodAssoc : ⇑(prodAssoc X Y Z) = Equiv.prodAssoc X Y Z :=
  (Iso.coe_toPLHomeomorph _).symm.trans (OrderedTriangulation.coe_prodAssoc _ _ _)

theorem coe_prodAssoc_symm : ⇑(prodAssoc X Y Z).symm = (Equiv.prodAssoc X Y Z).symm :=
  (Iso.coe_toPLHomeomorph_symm _).symm.trans (OrderedTriangulation.coe_prodAssoc_symm _ _ _)

@[simp]
theorem fst_prodComm_apply (p : X.prod Y) : (prodComm X Y p).1 = p.2 := by
  rw [coe_prodComm]
  exact Prod.fst_swap

@[simp]
theorem snd_prodComm_apply (p : X.prod Y) : (prodComm X Y p).2 = p.1 := by
  rw [coe_prodComm]
  exact Prod.snd_swap

/-- The symmetry `prodComm Y X` undoes the symmetry `prodComm X Y`. -/
@[simp]
theorem prodComm_apply_prodComm_apply (p : X.prod Y) : prodComm Y X (prodComm X Y p) = p := by
  rw [← prodComm_symm]
  exact (prodComm X Y).symm_apply_apply p

@[simp]
theorem fst_prodAssoc_apply (p : (X.prod Y).prod Z) : (prodAssoc X Y Z p).1 = p.1.1 := by
  rw [coe_prodAssoc]
  exact congrArg Prod.fst (Equiv.prodAssoc_apply X Y Z p)

@[simp]
theorem snd_prodAssoc_apply (p : (X.prod Y).prod Z) :
    (prodAssoc X Y Z p).2 = ((p.1.2, p.2) : Y.prod Z) := by
  rw [coe_prodAssoc]
  exact congrArg Prod.snd (Equiv.prodAssoc_apply X Y Z p)

@[simp]
theorem fst_prodAssoc_symm_apply (p : X.prod (Y.prod Z)) :
    ((prodAssoc X Y Z).symm p).1 = ((p.1, p.2.1) : X.prod Y) := by
  rw [coe_prodAssoc_symm]
  exact congrArg Prod.fst (Equiv.prodAssoc_symm_apply X Y Z p)

@[simp]
theorem snd_prodAssoc_symm_apply (p : X.prod (Y.prod Z)) :
    ((prodAssoc X Y Z).symm p).2 = p.2.2 := by
  rw [coe_prodAssoc_symm]
  exact congrArg Prod.snd (Equiv.prodAssoc_symm_apply X Y Z p)

@[simp]
theorem fst_prodComm_idxIso_apply (s : (X.prod Y).Idx) :
    ((prodComm X Y).idxIso s : Y.Idx × X.Idx).1 = (s : X.Idx × Y.Idx).2 := by
  rw [prodComm_idxIso]
  exact Prod.fst_swap

@[simp]
theorem snd_prodComm_idxIso_apply (s : (X.prod Y).Idx) :
    ((prodComm X Y).idxIso s : Y.Idx × X.Idx).2 = (s : X.Idx × Y.Idx).1 := by
  rw [prodComm_idxIso]
  exact Prod.snd_swap

@[simp]
theorem fst_prodAssoc_idxIso_apply (s : ((X.prod Y).prod Z).Idx) :
    ((prodAssoc X Y Z).idxIso s : X.Idx × (Y.prod Z).Idx).1 =
      ((s : (X.prod Y).Idx × Z.Idx).1 : X.Idx × Y.Idx).1 := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.fst (OrderIso.prodAssoc_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem snd_prodAssoc_idxIso_apply (s : ((X.prod Y).prod Z).Idx) :
    ((prodAssoc X Y Z).idxIso s : X.Idx × (Y.prod Z).Idx).2 =
      ((((s : (X.prod Y).Idx × Z.Idx).1 : X.Idx × Y.Idx).2, (s : (X.prod Y).Idx × Z.Idx).2) :
        Y.Idx × Z.Idx) := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.snd (OrderIso.prodAssoc_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem fst_prodAssoc_idxIso_symm_apply (s : (X.prod (Y.prod Z)).Idx) :
    ((prodAssoc X Y Z).idxIso.symm s : (X.prod Y).Idx × Z.Idx).1 =
      (((s : X.Idx × (Y.prod Z).Idx).1, ((s : X.Idx × (Y.prod Z).Idx).2 : Y.Idx × Z.Idx).1) :
        X.Idx × Y.Idx) := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.fst (OrderIso.prodAssoc_symm_apply X.Idx Y.Idx Z.Idx s)

@[simp]
theorem snd_prodAssoc_idxIso_symm_apply (s : (X.prod (Y.prod Z)).Idx) :
    ((prodAssoc X Y Z).idxIso.symm s : (X.prod Y).Idx × Z.Idx).2 =
      ((s : X.Idx × (Y.prod Z).Idx).2 : Y.Idx × Z.Idx).2 := by
  rw [prodAssoc_idxIso]
  exact congrArg Prod.snd (OrderIso.prodAssoc_symm_apply X.Idx Y.Idx Z.Idx s)

end ProdIso

/-! ### Faces of products of cells -/

section FaceProd

variable (Y : PLCell.{u})

/-- A vertex of the face of `X.prod Y` at `(s, t)` is a pair of a vertex of the face of `X` at `s`
and one of the face of `Y` at `t`. -/
private def faceProdVertex (s : X.Idx) (t : Y.Idx)
    (v : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    ((X.face s).prod (Y.face t)).triangulation.ι :=
  have hv := PreAbstractSimplicialComplex.singleton_mem_orderedProdLex_iff.mp v.property
  toLex (⟨(ofLex v.val).1, hv.1⟩, ⟨(ofLex v.val).2, hv.2⟩)

/-- The first coordinates of the vertices of a set `σ` of vertices of the face of `X.prod Y` at
`(s, t)`, read in `X` through the face of `X` at `s`, are those read directly in `X`. -/
private theorem map_image_fst_faceProdVertex (s : X.Idx) (t : Y.Idx)
    (σ : Finset ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (((σ.image (faceProdVertex X Y s t)).image ofLex).image Prod.fst).map (X.faceVertexEmb s) =
      ((σ.map ((X.prod Y).faceVertexEmb _)).image ofLex).image Prod.fst := by
  -- `simp` does not see through the vertex types of the faces, so the sets are compared pointwise.
  ext a
  constructor
  · intro ha
    obtain ⟨_, hb, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨_, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hv))
  · intro ha
    obtain ⟨_, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hd
    exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)))

/-- The second coordinates of the vertices of a set `σ` of vertices of the face of `X.prod Y` at
`(s, t)`, read in `Y` through the face of `Y` at `t`, are those read directly in `Y`. -/
private theorem map_image_snd_faceProdVertex (s : X.Idx) (t : Y.Idx)
    (σ : Finset ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.ι) :
    (((σ.image (faceProdVertex X Y s t)).image ofLex).image Prod.snd).map (Y.faceVertexEmb t) =
      ((σ.map ((X.prod Y).faceVertexEmb _)).image ofLex).image Prod.snd := by
  -- As for `map_image_fst_faceProdVertex`, the sets are compared pointwise.
  ext a
  constructor
  · intro ha
    obtain ⟨_, hb, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨_, hc, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hv))
  · intro ha
    obtain ⟨_, hc, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hd
    exact Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv)))

/-- The splitting of the vertices of the face of `X.prod Y` at `(s, t)`, as a simplicial map to
the staircase product of the complexes of the faces of `X` at `s` and of `Y` at `t`. -/
private def faceProdSimplicialMap (s : X.Idx) (t : Y.Idx) :
    PreAbstractSimplicialComplex.SimplicialMap
      ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.K.toPreAbstractSimplicialComplex
      ((X.face s).prod (Y.face t)).triangulation.K.toPreAbstractSimplicialComplex where
  toFun := faceProdVertex X Y s t
  map_face' σ hσ := by
    have hσ' := PreAbstractSimplicialComplex.mem_orderedProd_iff.mp
      (PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mp
        ((mem_face_subcomplex_iff (X := X.prod Y) ⊤ σ).mp (by rwa [subcomplex_top])))
    have key : σ.image (faceProdVertex X Y s t) ∈
        (X.face s).triangulation.K.toPreAbstractSimplicialComplex.orderedProdLex
          (Y.face t).triangulation.K.toPreAbstractSimplicialComplex := by
      refine PreAbstractSimplicialComplex.mem_orderedProdLex_iff.mpr
        (PreAbstractSimplicialComplex.mem_orderedProd_iff.mpr ⟨?_, ?_, ?_⟩)
      · rw [← subcomplex_top]
        refine (mem_face_subcomplex_iff ⊤ _).mpr ?_
        exact cast (congrArg (· ∈ X.subcomplex s) (map_image_fst_faceProdVertex X Y s t σ).symm)
          hσ'.1
      · rw [← subcomplex_top]
        refine (mem_face_subcomplex_iff ⊤ _).mpr ?_
        exact cast (congrArg (· ∈ Y.subcomplex t) (map_image_snd_faceProdVertex X Y s t σ).symm)
          hσ'.2.1
      · -- Splitting a vertex reflects the order, so the chain condition carries over.
        intro p hp q hq _
        have hg : ∀ p ∈ ((σ.image (faceProdVertex X Y s t)).image ofLex),
            (p.1.val, p.2.val) ∈ (σ.map ((X.prod Y).faceVertexEmb _)).image ofLex := by
          intro p hp
          obtain ⟨_, hw, rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
          exact Finset.mem_image_of_mem _ (Finset.mem_map_of_mem _ hv)
        exact hσ'.2.2.total (hg p hp) (hg q hq)
    rw [← AbstractSimplicialComplex.orderedProdLex_toPreAbstractSimplicialComplex] at key
    exact key


/-- The face of the product of cells `X` and `Y` at `(s, t)` is isomorphic to the product of the
face of `X` at `s` and the face of `Y` at `t`: the closed stratum of `(s, t)` is the product of the
closed strata, the map of points sends `⟨(x, y), h⟩` to `(⟨x, _⟩, ⟨y, _⟩)`, and the map of indices
identifies `Set.Iic (s, t)` with `Set.Iic s × Set.Iic t`. -/
def faceProdIso (s : X.Idx) (t : Y.Idx) :
    Iso ((X.prod Y).face ((s, t) : (X.prod Y).Idx)) ((X.face s).prod (Y.face t)) where
  toPLHomeomorph :=
    { toHomeomorph := Homeomorph.Set.prod (X.stratum ⁻¹' Iic s) (Y.stratum ⁻¹' Iic t)
      isPLMap := by
        refine OrderedTriangulation.isPLMap_of_realizationMap (faceProdSimplicialMap X Y s t)
          fun y => ?_
        refine Prod.ext (Subtype.ext (X.triangulation.e.symm.injective (Subtype.ext ?_)))
          (Subtype.ext (Y.triangulation.e.symm.injective (Subtype.ext ?_)))
        · refine (prod_e_symm_fst_val (X := X) (Y := Y)
            (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e y).val).trans ?_
          refine (congrArg _ (symm_face_e_val (X := X.prod Y) y)).trans
            (Eq.trans ?_ (face_e_symm_val _))
          rw [prod_e_symm_fst_val (X := X.face s) (Y := Y.face t),
            Homeomorph.symm_apply_apply,
            PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          -- Both composites of vertex maps send a vertex to its first coordinate in `X`.
          rfl
        · refine (prod_e_symm_snd_val (X := X) (Y := Y)
            (((X.prod Y).face ((s, t) : (X.prod Y).Idx)).triangulation.e y).val).trans ?_
          refine (congrArg _ (symm_face_e_val (X := X.prod Y) y)).trans
            (Eq.trans ?_ (face_e_symm_val _))
          rw [prod_e_symm_snd_val (X := X.face s) (Y := Y.face t),
            Homeomorph.symm_apply_apply,
            PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
            ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
          -- Both composites of vertex maps send a vertex to its second coordinate in `Y`.
          rfl }
  idxIso :=
    { Equiv.Set.prod (Iic s) (Iic t) with map_rel_iff' := Iff.rfl }
  stratum_apply' _ := (rfl)

variable {X Y}

/-- The isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the faces maps a
point to a pair whose first coordinate is the first coordinate of the point. -/
@[simp]
theorem faceProdIso_apply_fst_coe {s : X.Idx} {t : Y.Idx}
    (p : (X.prod Y).face ((s, t) : (X.prod Y).Idx)) :
    (faceProdIso X Y s t p).1.val = p.val.1 :=
  (rfl)

/-- The isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the faces maps a
point to a pair whose second coordinate is the second coordinate of the point. -/
@[simp]
theorem faceProdIso_apply_snd_coe {s : X.Idx} {t : Y.Idx}
    (p : (X.prod Y).face ((s, t) : (X.prod Y).Idx)) :
    (faceProdIso X Y s t p).2.val = p.val.2 :=
  (rfl)

/-- The inverse of the isomorphism from the face of `X.prod Y` at `(s, t)` to the product of the
faces maps a pair of points to the pair of the points. -/
@[simp]
theorem faceProdIso_symm_apply_coe {s : X.Idx} {t : Y.Idx} (q : (X.face s).prod (Y.face t)) :
    ((faceProdIso X Y s t).symm q).val = (q.1.val, q.2.val) :=
  Prod.ext ((faceProdIso_apply_fst_coe _).symm.trans
      (congrArg (fun r : (X.face s).prod (Y.face t) => r.1.val)
        ((faceProdIso X Y s t).apply_symm_apply q)))
    ((faceProdIso_apply_snd_coe _).symm.trans
      (congrArg (fun r : (X.face s).prod (Y.face t) => r.2.val)
        ((faceProdIso X Y s t).apply_symm_apply q)))

/-- The order isomorphism of the indices of `faceProdIso X Y s t` maps an index to a pair whose
first coordinate is the first coordinate of the index. -/
@[simp]
theorem faceProdIso_idxIso_apply_fst_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).Idx) :
    ((faceProdIso X Y s t).idxIso u).1.val = (u.val : X.Idx × Y.Idx).1 :=
  (rfl)

/-- The order isomorphism of the indices of `faceProdIso X Y s t` maps an index to a pair whose
second coordinate is the second coordinate of the index. -/
@[simp]
theorem faceProdIso_idxIso_apply_snd_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.prod Y).face ((s, t) : (X.prod Y).Idx)).Idx) :
    ((faceProdIso X Y s t).idxIso u).2.val = (u.val : X.Idx × Y.Idx).2 :=
  (rfl)

/-- The inverse of the order isomorphism of the indices of `faceProdIso X Y s t` maps a pair of
indices to the pair of the indices. -/
@[simp]
theorem faceProdIso_idxIso_symm_apply_coe {s : X.Idx} {t : Y.Idx}
    (u : ((X.face s).prod (Y.face t)).Idx) :
    ((faceProdIso X Y s t).idxIso.symm u).val =
      (((u : (X.face s).Idx × (Y.face t).Idx).1.val,
        (u : (X.face s).Idx × (Y.face t).Idx).2.val) : X.Idx × Y.Idx) :=
  (rfl)

end FaceProd

end PLCell

end SymplecticGeometry

end
